module frontend

import vouch.kernel

pub enum SortKind {
	bool_sort
	bv_sort
	int_sort
}

// Decl is one declared constant. width is the bit width for bv_sort.
pub struct Decl {
pub:
	name  string
	kind  SortKind
	width int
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
	assertions []kernel.Term
}

struct AtomVars {
mut:
	vars map[string]int
	next int
}

fn (mut a AtomVars) collect(t kernel.Term) ! {
	if t.kind == .int_le || t.kind == .int_lt {
		key := kernel.arith_atom_key(t)!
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
			.int_sort {
				// integers have no atom of their own; their comparisons do
			}
		}
	}
	for t in s.assertions {
		a.collect(t)!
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
		return error('unsupported sort `${s.val}`')
	}
	if s.items.len != 3 {
		return error('unsupported sort')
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
	mut assertions := []kernel.Term{}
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
				}
			}
			'declare-fun' {
				if args.len != 3 {
					return error('declare-fun expects 3 arguments')
				}
				name := atom_name(args[0])!
				if !args[1].is_list || args[1].items.len != 0 {
					return error('declare-fun with arguments is not supported yet')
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
				}
			}
			'assert' {
				if args.len != 1 {
					return error('assert expects 1 argument')
				}
				assertions << term_of(args[0], decls)!
			}
			'set-logic', 'set-option', 'set-info', 'check-sat', 'exit' {
				// accepted, no effect
			}
			else {
				return error('unsupported command `${cmd}`')
			}
		}
	}
	return Script{
		decls:      decls
		assertions: assertions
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

fn bv_binary(text string) !kernel.Term {
	mut value := 0
	for i in 2 .. text.len {
		c := text[i..i + 1]
		value = value << 1
		if c == '1' {
			value++
		} else if c != '0' {
			return error('invalid binary literal `${text}`')
		}
	}
	return kernel.bv_const(value, text.len - 2)
}

fn bv_hex(text string) !kernel.Term {
	mut value := 0
	for i in 2 .. text.len {
		c := text[i..i + 1]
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
		value = (value << 4) | digit
	}
	return kernel.bv_const(value, (text.len - 2) * 4)
}

fn term_of(s Sexp, decls []Decl) !kernel.Term {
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
		for d in decls {
			if d.name == s.val {
				match d.kind {
					.bool_sort { return kernel.atom(s.val) }
					.bv_sort { return kernel.bv_var(s.val, d.width) }
					.int_sort { return kernel.int_var(s.val) }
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
				arg := term_of(s.items[1], decls)!
				return kernel.bv_extract(arg, hi, lo)
			}
		}
		return error('unsupported term head')
	}
	op := atom_name(s.items[0])!
	mut args := []kernel.Term{}
	for a in s.items[1..] {
		args << term_of(a, decls)!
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
		'=>' {
			if args.len != 2 {
				return error('=> expects 2 arguments')
			}
			return kernel.impl(args[0], args[1])
		}
		'=' {
			if args.len != 2 {
				return error('= expects 2 arguments')
			}
			if kernel.is_bool(args[0]) && kernel.is_bool(args[1]) {
				return kernel.iff(args[0], args[1])
			}
			if kernel.is_int(args[0]) || kernel.is_int(args[1]) {
				return kernel.conj([kernel.int_le(args[0], args[1]), kernel.int_le(args[1], args[0])])
			}
			return kernel.bv_eq(args[0], args[1])
		}
		'ite' {
			if args.len != 3 {
				return error('ite expects 3 arguments')
			}
			if kernel.is_int(args[1]) || kernel.is_int(args[2]) {
				return error('ite over Int is not supported yet')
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
			return kernel.int_lt(args[0], args[1])
		}
		'<=' {
			if args.len != 2 {
				return error('<= expects 2 arguments')
			}
			return kernel.int_le(args[0], args[1])
		}
		'>' {
			if args.len != 2 {
				return error('> expects 2 arguments')
			}
			return kernel.int_lt(args[1], args[0])
		}
		'>=' {
			if args.len != 2 {
				return error('>= expects 2 arguments')
			}
			return kernel.int_le(args[1], args[0])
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
		'bvand', 'bvor', 'bvxor', 'bvadd', 'bvsub', 'concat', 'bvult', 'bvule', 'bvugt', 'bvuge' {
			if args.len != 2 {
				return error('${op} expects 2 arguments')
			}
			match op {
				'bvand' { return kernel.bv_and(args[0], args[1]) }
				'bvor' { return kernel.bv_or(args[0], args[1]) }
				'bvxor' { return kernel.bv_xor(args[0], args[1]) }
				'bvadd' { return kernel.bv_add(args[0], args[1]) }
				'bvsub' { return kernel.bv_sub(args[0], args[1]) }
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
