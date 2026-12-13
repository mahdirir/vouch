module frontend

import vouch.kernel

pub enum SortKind {
	bool_sort
	bv_sort
	int_sort
	real_sort
	uf_sort
}

// Decl is one declared constant or function. width is the bit width for
// bv_sort, arity is the number of arguments for uf_sort.
pub struct Decl {
pub:
	name  string
	kind  SortKind
	width int
	arity int
}

struct Sort {
	kind  SortKind
	width int
}

// Script is the subset of an SMT-LIB2 script that Vouch understands today:
// boolean, bit-vector and integer declarations and assertions.
pub struct Script {
pub:
	decls      []Decl
	assertions []kernel.Term   // assertions of the final state
	queries    [][]kernel.Term // one entry per check-sat (or the final state)
}

// Macro is a define-fun: the body is parsed on each application, with the
// parameters bound in the environment.
struct Macro {
	params []string
	body   Sexp
}

// TermCtx carries the declarations, local let bindings and macros in scope.
struct TermCtx {
	decls  []Decl
	env    map[string]kernel.Term
	macros map[string]Macro
}

struct AtomVars {
mut:
	vars map[string]int
	next int
}

fn (mut a AtomVars) collect(t kernel.Term) ! {
	if t.kind == .int_le || t.kind == .int_lt || t.kind == .real_le || t.kind == .real_lt {
		key := kernel.arith_atom_key(t)!
		if key !in a.vars {
			a.vars[key] = a.next
			a.next++
		}
		return
	}
	if t.kind == .uf_eq {
		key := kernel.uf_eq_key(t)
		if key !in a.vars {
			a.vars[key] = a.next
			a.next++
		}
		return
	}
	for c in t.args {
		a.collect(c)!
	}
}

// atom_vars maps each boolean variable, each bit of each bit-vector variable
// (LSB first, as "name#i"), and each arithmetic atom to a propositional
// variable number.
pub fn (s Script) atom_vars() !map[string]int {
	mut a := AtomVars{
		vars: map[string]int{}
		next: 1
	}
	for d in s.decls {
		match d.kind {
			.bool_sort {
				a.vars[kernel.bool_atom_key(d.name)] = a.next
				a.next++
			}
			.bv_sort {
				for i in 0 .. d.width {
					a.vars['${d.name}#${i}'] = a.next
					a.next++
				}
			}
			.int_sort, .real_sort {
				// numbers have no atom of their own; their comparisons do
			}
		}
	}
	for q in s.queries {
		for t in q {
			a.collect(t)!
		}
	}
	return a.vars
}

fn atom_name(s Sexp) !string {
	if s.is_list {
		return error('expected a symbol, got a list')
	}
	return s.val
}

// parse_sort reads Bool, Int or (_ BitVec n).
fn parse_sort(s Sexp) !Sort {
	if !s.is_list {
		if s.val == 'Bool' {
			return Sort{
				kind:  .bool_sort
				width: 0
			}
		}
		if s.val == 'Int' {
			return Sort{
				kind:  .int_sort
				width: 0
			}
		}
		if s.val == 'Real' {
			return Sort{
				kind:  .real_sort
				width: 0
			}
		}
		// Any other sort name is an uninterpreted sort.
		return Sort{
			kind:  .uf_sort
			width: 0
		}
	}
	if s.items.len != 3 {
		return error('unsupported sort')
	}
	if atom_name(s.items[0])! == 'Array' {
		parse_sort(s.items[1])!
		parse_sort(s.items[2])!
		// arrays are uninterpreted as far as the term language is concerned
		return Sort{
			kind:  .uf_sort
			width: 0
		}
	}
	head := atom_name(s.items[0])!
	kind := atom_name(s.items[1])!
	if head != '_' || kind != 'BitVec' {
		return error('unsupported sort')
	}
	width := atom_name(s.items[2])!.int()
	if width <= 0 {
		return error('bit-vector width must be positive')
	}
	return Sort{
		kind:  .bv_sort
		width: width
	}
}

pub fn parse_script(text string) !Script {
	roots := parse_all(text)!
	mut decls := []Decl{}
	mut seen := map[string]bool{}
	mut macros := map[string]Macro{}
	mut stack := []kernel.Term{}
	mut scopes := []int{}
	mut queries := [][]kernel.Term{}
	for s in roots {
		if !s.is_list {
			return error('expected a command, got `${s.val}`')
		}
		if s.items.len == 0 {
			continue
		}
		cmd := atom_name(s.items[0])!
		args := s.items[1..]
		match cmd {
			'declare-const' {
				if args.len != 2 {
					return error('declare-const expects 2 arguments')
				}
				name := atom_name(args[0])!
				sort := parse_sort(args[1])!
				if name in seen {
					return error('duplicate declaration `${name}`')
				}
				seen[name] = true
				decls << Decl{
					name:  name
					kind:  sort.kind
					width: sort.width
					arity: 0
				}
			}
			'declare-fun' {
				if args.len != 3 {
					return error('declare-fun expects 3 arguments')
				}
				name := atom_name(args[0])!
				if !args[1].is_list {
					return error('declare-fun expects an argument sort list')
				}
				arity := args[1].items.len
				for a in args[1].items {
					parse_sort(a)!
				}
				sort := parse_sort(args[2])!
				if name in seen {
					return error('duplicate declaration `${name}`')
				}
				seen[name] = true
				decls << Decl{
					name:  name
					kind:  sort.kind
					width: sort.width
					arity: arity
				}
			}
			'define-fun' {
				if args.len != 4 {
					return error('define-fun expects 4 arguments')
				}
				name := atom_name(args[0])!
				if !args[1].is_list {
					return error('define-fun expects a parameter list')
				}
				mut params := []string{}
				for p in args[1].items {
					if !p.is_list || p.items.len != 2 {
						return error('malformed define-fun parameter')
					}
					params << atom_name(p.items[0])!
				}
				macros[name] = Macro{
					params: params
					body:   args[3]
				}
			}
			'assert' {
				if args.len != 1 {
					return error('assert expects 1 argument')
				}
				ctx := TermCtx{
					decls:  decls
					env:    map[string]kernel.Term{}
					macros: macros
				}
				stack << term_of(args[0], ctx)!
			}
			'check-sat' {
				queries << stack.clone()
			}
			'push' {
				n := if args.len == 0 { 1 } else { atom_name(args[0])!.int() }
				for _ in 0 .. n {
					scopes << stack.len
				}
			}
			'pop' {
				n := if args.len == 0 { 1 } else { atom_name(args[0])!.int() }
				for _ in 0 .. n {
					if scopes.len == 0 {
						return error('pop without push')
					}
					target := scopes.pop()
					stack = stack[..target]
				}
			}
			'set-logic', 'set-option', 'set-info', 'exit', 'get-model', 'get-value',
			'get-unsat-core', 'get-proof', 'get-info', 'get-option', 'echo', 'declare-sort' {
				// accepted, no effect
			}
			else {
				return error('unsupported command `${cmd}`')
			}
		}
	}
	if queries.len == 0 {
		queries << stack.clone()
	}
	return Script{
		decls:      decls
		assertions: stack.clone()
		queries:    queries
	}
}

fn is_numeral(text string) bool {
	if text == '' {
		return false
	}
	for ch in text {
		if ch < `0` || ch > `9` {
			return false
		}
	}
	return true
}

struct Decimal {
	num int
	den int
}

// parse_decimal reads exact decimal literals like 3.5 or -0.25.
fn parse_decimal(text string) ?Decimal {
	if !text.contains('.') {
		return none
	}
	neg := text.starts_with('-')
	body := if neg { text[1..] } else { text }
	parts := body.split('.')
	if parts.len != 2 || !is_numeral(parts[0]) || !is_numeral(parts[1]) || parts[1].len == 0 {
		return none
	}
	mut den := 1
	for _ in 0 .. parts[1].len {
		den *= 10
	}
	num := parts[0].int() * den + parts[1].int()
	return if neg {
		Decimal{
			num: -num
			den: den
		}
	} else {
		Decimal{
			num: num
			den: den
		}
	}
}

fn bv_binary(text string) !kernel.Term {
	mut bits := []int{cap: text.len - 2}
	for k in 0 .. text.len - 2 {
		c := text[text.len - 1 - k..text.len - k]
		if c == '1' {
			bits << 1
		} else if c == '0' {
			bits << 0
		} else {
			return error('invalid binary literal `${text}`')
		}
	}
	return kernel.bv_const_bits(bits)
}

fn bv_hex(text string) !kernel.Term {
	mut bits := []int{cap: (text.len - 2) * 4}
	for k in 0 .. text.len - 2 {
		c := text[text.len - 1 - k..text.len - k]
		digit := match c {
			'0', '1', '2', '3', '4', '5', '6', '7', '8', '9' { c.int() }
			'a', 'A' { 10 }
			'b', 'B' { 11 }
			'c', 'C' { 12 }
			'd', 'D' { 13 }
			'e', 'E' { 14 }
			'f', 'F' { 15 }
			else {
				return error('invalid hex literal `${text}`')
			}
		}
		for b in 0 .. 4 {
			bits << ((digit >> b) & 1)
		}
	}
	return kernel.bv_const_bits(bits)
}

fn contains_real(t kernel.Term, decls []Decl) bool {
	if t.kind == .rat_const {
		return true
	}
	if t.kind == .int_var {
		for d in decls {
			if d.name == t.name && d.kind == .real_sort {
				return true
			}
		}
	}
	for a in t.args {
		if contains_real(a, decls) {
			return true
		}
	}
	return false
}

// eq_term builds the equality of two terms according to their sort.
fn eq_term(a kernel.Term, b kernel.Term, decls []Decl) kernel.Term {
	if kernel.is_bool(a) && kernel.is_bool(b) {
		return kernel.iff(a, b)
	}
	if kernel.is_uf(a) || kernel.is_uf(b) {
		return kernel.uf_eq(a, b)
	}
	if kernel.is_int(a) || kernel.is_int(b) {
		if contains_real(a, decls) || contains_real(b, decls) {
			return kernel.conj([kernel.real_le(a, b), kernel.real_le(b, a)])
		}
		return kernel.conj([kernel.int_le(a, b), kernel.int_le(b, a)])
	}
	return kernel.bv_eq(a, b)
}

fn term_of(s Sexp, ctx TermCtx) !kernel.Term {
	if !s.is_list {
		if s.val == 'true' {
			return kernel.ttrue()
		}
		if s.val == 'false' {
			return kernel.tfalse()
		}
		if s.val.starts_with('#b') {
			return bv_binary(s.val)!
		}
		if s.val.starts_with('#x') {
			return bv_hex(s.val)!
		}
		if is_numeral(s.val) {
			return kernel.int_const(s.val.int())
		}
		if s.val.starts_with('-') && is_numeral(s.val[1..]) {
			return kernel.int_const(s.val.int())
		}
		if d := parse_decimal(s.val) {
			return kernel.rat_const(d.num, d.den)
		}
		if s.val in ctx.env {
			return ctx.env[s.val]
		}
		for d in ctx.decls {
			if d.name == s.val {
				match d.kind {
					.bool_sort { return kernel.atom(s.val) }
					.bv_sort { return kernel.bv_var(s.val, d.width) }
					.int_sort, .real_sort { return kernel.int_var(s.val) }
					.uf_sort { return kernel.uf_app(s.val, []Term{}) }
				}
			}
		}
		return kernel.atom(s.val)
	}
	if s.items.len == 0 {
		return error('empty term')
	}
	if s.items.len == 3 && !s.items[0].is_list && !s.items[1].is_list {
		h0 := atom_name(s.items[0])!
		if h0 == '_' && s.items[1].val.starts_with('bv') {
			value := s.items[1].val[2..].int()
			width := atom_name(s.items[2])!.int()
			return kernel.bv_const(value, width)
		}
	}
	if s.items[0].is_list {
		head := s.items[0]
		if head.items.len == 4 {
			op0 := atom_name(head.items[0])!
			op1 := atom_name(head.items[1])!
			if op0 == '_' && op1 == 'extract' {
				if s.items.len != 2 {
					return error('extract expects "((_ extract hi lo) term)"')
				}
				hi := atom_name(head.items[2])!.int()
				lo := atom_name(head.items[3])!.int()
				arg := term_of(s.items[1], ctx)!
				return kernel.bv_extract(arg, hi, lo)
			}
		}
		if head.items.len == 3 && s.items.len == 2 {
			op0 := atom_name(head.items[0])!
			op1 := atom_name(head.items[1])!
			if op0 == '_'
				&& op1 in ['zero_extend', 'sign_extend', 'repeat', 'rotate_left', 'rotate_right'] {
				n := atom_name(head.items[2])!.int()
				arg := term_of(s.items[1], ctx)!
				match op1 {
					'zero_extend' { return kernel.bv_zero_extend(arg, n) }
					'sign_extend' { return kernel.bv_sign_extend(arg, n) }
					'repeat' { return kernel.bv_repeat(arg, n) }
					'rotate_left' { return kernel.bv_rotate_left(arg, n) }
					else { return kernel.bv_rotate_right(arg, n) }
				}
			}
		}
		return error('unsupported term head')
	}
	op := atom_name(s.items[0])!
	if op == 'let' {
		if s.items.len != 3 {
			return error('let expects bindings and a body')
		}
		bindings := s.items[1]
		if !bindings.is_list {
			return error('let expects a binding list')
		}
		mut new_env := map[string]kernel.Term{}
		for k, v in ctx.env {
			new_env[k] = v
		}
		for b in bindings.items {
			if !b.is_list || b.items.len != 2 {
				return error('malformed let binding')
			}
			name := atom_name(b.items[0])!
			// let bindings are parallel: values see the outer scope
			new_env[name] = term_of(b.items[1], ctx)!
		}
		body_ctx := TermCtx{
			decls:  ctx.decls
			env:    new_env
			macros: ctx.macros
		}
		return term_of(s.items[2], body_ctx)!
	}
	if op == '!' {
		// (! term :named x ...) - annotations carry no semantics for us
		if s.items.len < 2 {
			return error('! expects a term')
		}
		return term_of(s.items[1], ctx)!
	}
	mut args := []kernel.Term{}
	for a in s.items[1..] {
		args << term_of(a, ctx)!
	}
	if op in ctx.macros {
		m := ctx.macros[op]
		if args.len != m.params.len {
			return error('${op} expects ${m.params.len} arguments')
		}
		mut call_env := map[string]kernel.Term{}
		for k, v in ctx.env {
			call_env[k] = v
		}
		for i, p in m.params {
			call_env[p] = args[i]
		}
		call_ctx := TermCtx{
			decls:  ctx.decls
			env:    call_env
			macros: ctx.macros
		}
		return term_of(m.body, call_ctx)!
	}
	for d in ctx.decls {
		// any function with arguments is an uninterpreted application
		if d.name == op && d.arity > 0 {
			if d.arity != args.len {
				return error('${op} expects ${d.arity} arguments')
			}
			return kernel.uf_app(op, args)
		}
	}
	match op {
		'not' {
			if args.len != 1 {
				return error('not expects 1 argument')
			}
			return kernel.neg(args[0])
		}
		'and' {
			return kernel.conj(args)
		}
		'or' {
			return kernel.disj(args)
		}
		'xor' {
			if args.len < 2 {
				return error('xor expects at least 2 arguments')
			}
			mut acc := args[0]
			for i in 1 .. args.len {
				acc = kernel.neg(kernel.iff(acc, args[i]))
			}
			return acc
		}
		'=>' {
			if args.len < 2 {
				return error('=> expects at least 2 arguments')
			}
			mut acc := args[args.len - 1]
			for k in 0 .. args.len - 1 {
				i := args.len - 2 - k
				acc = kernel.impl(args[i], acc)
			}
			return acc
		}
		'=' {
			if args.len < 2 {
				return error('= expects at least 2 arguments')
			}
			mut parts := []kernel.Term{}
			for i in 0 .. args.len - 1 {
				parts << eq_term(args[i], args[i + 1], ctx.decls)
			}
			if parts.len == 1 {
				return expand_atom(parts[0], 0)!
			}
			return expand_atom(kernel.conj(parts), 0)!
		}
		'distinct' {
			if args.len < 2 {
				return error('distinct expects at least 2 arguments')
			}
			mut parts := []kernel.Term{}
			for i in 0 .. args.len {
				for j in i + 1 .. args.len {
					parts << kernel.neg(eq_term(args[i], args[j], ctx.decls))
				}
			}
			return expand_atom(kernel.conj(parts), 0)!
		}
		'ite' {
			if args.len != 3 {
				return error('ite expects 3 arguments')
			}
			if kernel.is_int(args[1]) || kernel.is_int(args[2])
				|| contains_real(args[1], ctx.decls) || contains_real(args[2], ctx.decls) {
				return kernel.int_ite(args[0], args[1], args[2])
			}
			if kernel.is_bool(args[1]) {
				return kernel.ite(args[0], args[1], args[2])
			}
			return kernel.bv_ite(args[0], args[1], args[2])
		}
		'+' {
			return kernel.int_add(args)
		}
		'-' {
			if args.len == 1 {
				return kernel.int_neg(args[0])
			}
			if args.len == 2 {
				return kernel.int_add([args[0], kernel.int_neg(args[1])])
			}
			return error('- expects 1 or 2 arguments')
		}
		'*' {
			return kernel.int_mul(args)
		}
		'<' {
			if args.len != 2 {
				return error('< expects 2 arguments')
			}
			if contains_real(args[0], ctx.decls) || contains_real(args[1], ctx.decls) {
				return expand_atom(kernel.real_lt(args[0], args[1]), 0)!
			}
			return expand_atom(kernel.int_lt(args[0], args[1]), 0)!
		}
		'<=' {
			if args.len != 2 {
				return error('<= expects 2 arguments')
			}
			if contains_real(args[0], ctx.decls) || contains_real(args[1], ctx.decls) {
				return expand_atom(kernel.real_le(args[0], args[1]), 0)!
			}
			return expand_atom(kernel.int_le(args[0], args[1]), 0)!
		}
		'>' {
			if args.len != 2 {
				return error('> expects 2 arguments')
			}
			if contains_real(args[0], ctx.decls) || contains_real(args[1], ctx.decls) {
				return expand_atom(kernel.real_lt(args[1], args[0]), 0)!
			}
			return expand_atom(kernel.int_lt(args[1], args[0]), 0)!
		}
		'>=' {
			if args.len != 2 {
				return error('>= expects 2 arguments')
			}
			if contains_real(args[0], ctx.decls) || contains_real(args[1], ctx.decls) {
				return expand_atom(kernel.real_le(args[1], args[0]), 0)!
			}
			return expand_atom(kernel.int_le(args[1], args[0]), 0)!
		}
		'bvnot' {
			if args.len != 1 {
				return error('bvnot expects 1 argument')
			}
			return kernel.bv_not(args[0])
		}
		'bvneg' {
			if args.len != 1 {
				return error('bvneg expects 1 argument')
			}
			return kernel.bv_neg(args[0])
		}
		'select' {
			if args.len != 2 {
				return error('select expects 2 arguments')
			}
			return kernel.uf_app('select', args)
		}
		'store' {
			if args.len != 3 {
				return error('store expects 3 arguments')
			}
			return kernel.uf_app('store', args)
		}
		'bvand', 'bvor', 'bvxor', 'bvadd', 'bvsub', 'bvmul', 'bvudiv', 'bvurem', 'bvsdiv',
		'bvsrem', 'bvsmod', 'bvshl', 'bvlshr', 'bvashr', 'bvrotl', 'bvrotr', 'bvslt', 'bvsle',
		'bvsgt', 'bvsge', 'concat', 'bvult', 'bvule', 'bvugt', 'bvuge' {
			if args.len != 2 {
				return error('${op} expects 2 arguments')
			}
			match op {
				'bvand' { return kernel.bv_and(args[0], args[1]) }
				'bvor' { return kernel.bv_or(args[0], args[1]) }
				'bvxor' { return kernel.bv_xor(args[0], args[1]) }
				'bvadd' { return kernel.bv_add(args[0], args[1]) }
				'bvsub' { return kernel.bv_sub(args[0], args[1]) }
				'bvmul' { return kernel.bv_mul(args[0], args[1]) }
				'bvudiv' { return kernel.bv_udiv(args[0], args[1]) }
				'bvurem' { return kernel.bv_urem(args[0], args[1]) }
				'bvsdiv' { return kernel.bv_sdiv(args[0], args[1]) }
				'bvsrem' { return kernel.bv_srem(args[0], args[1]) }
				'bvsmod' { return kernel.bv_smod(args[0], args[1]) }
				'bvshl' { return kernel.bv_shl(args[0], args[1]) }
				'bvlshr' { return kernel.bv_lshr(args[0], args[1]) }
				'bvashr' { return kernel.bv_ashr(args[0], args[1]) }
				'bvrotl' { return kernel.bv_rol(args[0], args[1]) }
				'bvrotr' { return kernel.bv_ror(args[0], args[1]) }
				'bvslt' { return kernel.bv_slt(args[0], args[1]) }
				'bvsle' { return kernel.bv_sle(args[0], args[1]) }
				'bvsgt' { return kernel.bv_slt(args[1], args[0]) }
				'bvsge' { return kernel.bv_sle(args[1], args[0]) }
				'concat' { return kernel.bv_concat(args[0], args[1]) }
				'bvult' { return kernel.bv_ult(args[0], args[1]) }
				'bvule' { return kernel.bv_ule(args[0], args[1]) }
				'bvugt' { return kernel.bv_ult(args[1], args[0]) }
				else { return kernel.bv_ule(args[1], args[0]) }
			}
		}
		else {
			return error('unsupported operator `${op}`')
		}
	}
}

// --- Expanding integer ite -------------------------------------------------
//
// The linear language has no ite, so a comparison containing one is expanded:
//   A[ite(c, a, b)]  becomes  (c -> A[a]) and (not c -> A[b])
// The expansion is bounded to keep pathological inputs from exploding.

struct IteSplit {
	cond   kernel.Term
	then_t kernel.Term
	else_t kernel.Term
}

fn rebuild(t kernel.Term, args []kernel.Term) kernel.Term {
	return kernel.Term{
		kind:  t.kind
		name:  t.name
		args:  args
		width: t.width
		value: t.value
		hi:    t.hi
		lo:    t.lo
		bits:  t.bits
	}
}

fn split_first_ite(t kernel.Term) ?IteSplit {
	if t.kind == .int_ite {
		return IteSplit{
			cond:   t.args[0]
			then_t: t.args[1]
			else_t: t.args[2]
		}
	}
	for i, a in t.args {
		if split := split_first_ite(a) {
			mut then_args := t.args.clone()
			then_args[i] = split.then_t
			mut else_args := t.args.clone()
			else_args[i] = split.else_t
			return IteSplit{
				cond:   split.cond
				then_t: rebuild(t, then_args)
				else_t: rebuild(t, else_args)
			}
		}
	}
	return none
}

fn expand_atom(t kernel.Term, depth int) !kernel.Term {
	if depth > 32 {
		return error('too many ite expansions')
	}
	if split := split_first_ite(t) {
		return kernel.conj([
			kernel.disj([kernel.neg(split.cond), expand_atom(split.then_t, depth + 1)!]),
			kernel.disj([split.cond, expand_atom(split.else_t, depth + 1)!]),
		])
	}
	return t
}
