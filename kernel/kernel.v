module kernel

// The trusted core of Vouch: a checker for resolution refutations.
//
// This module stays small and dependency-free. It never imports the solver,
// and no certificate is trusted just because the solver produced it.

// ProofStep is one resolution step: `lits` is derived by resolving the
// clauses `left` and `right` on the variable `pivot`.
pub struct ProofStep {
pub:
	id    int
	lits  []int
	left  int
	right int
	pivot int
}

pub fn (s ProofStep) str() string {
	mut lits := ''
	for i, lit in s.lits {
		if i > 0 {
			lits += ' '
		}
		lits += lit.str()
	}
	return 'derive ${s.id} ${lits} 0 from ${s.left} ${s.right} on ${s.pivot}'
}

pub fn format_steps(steps []ProofStep) string {
	mut out := ''
	for s in steps {
		out += '${s}\n'
	}
	return out
}

// parse_proof reads the line-oriented certificate format:
//   derive <id> <lits...> 0 from <left> <right> on <pivot>
// Lines starting with `#` or `c` are comments.
pub fn parse_proof(text string) ![]ProofStep {
	mut steps := []ProofStep{}
	for line_nr, raw in text.split_into_lines() {
		line := raw.trim_space()
		if line == '' || line.starts_with('#') || line == 'c' || line.starts_with('c ') {
			continue
		}
		toks := line.split(' ').filter(it != '')
		if toks.len < 6 || toks[0] != 'derive' {
			return error('line ${line_nr + 1}: expected "derive <id> <lits...> 0 from <left> <right> on <pivot>"')
		}
		id := toks[1].int()
		mut i := 2
		mut lits := []int{}
		for i < toks.len && toks[i] != '0' {
			lits << toks[i].int()
			i++
		}
		if i >= toks.len {
			return error('line ${line_nr + 1}: missing 0 terminator after literals')
		}
		i++
		if i + 4 >= toks.len || toks[i] != 'from' || toks[i + 3] != 'on' {
			return error('line ${line_nr + 1}: expected "from <left> <right> on <pivot>"')
		}
		steps << ProofStep{
			id:    id
			lits:  lits
			left:  toks[i + 1].int()
			right: toks[i + 2].int()
			pivot: toks[i + 4].int()
		}
	}
	return steps
}

fn normalize(lits []int) []int {
	mut seen := map[int]bool{}
	mut out := []int{cap: lits.len}
	for lit in lits {
		if lit == 0 || lit in seen {
			continue
		}
		seen[lit] = true
		out << lit
	}
	return out
}

fn same_set(a []int, b []int) bool {
	if a.len != b.len {
		return false
	}
	mut seen := map[int]bool{}
	for x in a {
		seen[x] = true
	}
	for x in b {
		if x !in seen {
			return false
		}
	}
	return true
}

fn var_of(lit int) int {
	return if lit < 0 { -lit } else { lit }
}

// check verifies that `steps` is a resolution refutation of `cnf`: every step
// must be the exact resolvent of two earlier clauses, and the empty clause
// must be derived (or present in the input).
pub fn check(cnf [][]int, steps []ProofStep) !bool {
	mut clauses := map[int][]int{}
	for i, c in cnf {
		clauses[i + 1] = normalize(c)
		if c.len == 0 {
			return true
		}
	}
	for step in steps {
		if step.id <= 0 {
			return error('invalid clause id ${step.id}')
		}
		if step.id in clauses {
			return error('clause id ${step.id} already exists')
		}
		if step.left !in clauses {
			return error('step ${step.id}: unknown parent ${step.left}')
		}
		if step.right !in clauses {
			return error('step ${step.id}: unknown parent ${step.right}')
		}
		left := clauses[step.left]
		right := clauses[step.right]
		pivot := step.pivot
		if pivot == 0 || var_of(pivot) != pivot {
			return error('step ${step.id}: pivot ${pivot} is not a variable')
		}
		left_has_pivot := pivot in left
		right_has_pivot := pivot in right
		if !((left_has_pivot && -pivot in right) || (right_has_pivot && -pivot in left)) {
			return error('step ${step.id}: pivot ${pivot} does not occur with opposite signs in the parents')
		}
		mut resolvent := []int{cap: left.len + right.len}
		for lit in left {
			if (left_has_pivot && lit == pivot) || (!left_has_pivot && lit == -pivot) {
				continue
			}
			resolvent << lit
		}
		for lit in right {
			if (right_has_pivot && lit == pivot) || (!right_has_pivot && lit == -pivot) {
				continue
			}
			resolvent << lit
		}
		resolvent = normalize(resolvent)
		claimed := normalize(step.lits)
		if !same_set(resolvent, claimed) {
			return error('step ${step.id}: claimed clause is not the resolvent')
		}
		clauses[step.id] = claimed
		if claimed.len == 0 {
			return true
		}
	}
	return error('proof does not derive the empty clause')
}

// --- Boolean terms and checked CNF encoding -------------------------------

// The frontend translates SMT-LIB into these terms. The kernel alone turns
// them into CNF (Tseitin), so the engine cannot smuggle in a different formula.

pub enum TermKind {
	atom
	const_true
	const_false
	neg
	conj
	disj
	implies
	iff
	ite
	bv_const
	bv_var
	bv_not
	bv_neg
	bv_and
	bv_or
	bv_xor
	bv_add
	bv_sub
	bv_concat
	bv_extract
	bv_eq
	bv_ult
	bv_ule
	bv_ite
}

pub struct Term {
pub:
	kind  TermKind
	name  string
	args  []Term
	width int
	value int
	hi    int
	lo    int
}

pub fn atom(name string) Term {
	return Term{
		kind: .atom
		name: name
		args: []Term{}
	}
}

pub fn ttrue() Term {
	return Term{
		kind: .const_true
		name: ''
		args: []Term{}
	}
}

pub fn tfalse() Term {
	return Term{
		kind: .const_false
		name: ''
		args: []Term{}
	}
}

pub fn neg(t Term) Term {
	return Term{
		kind: .neg
		name: ''
		args: [t]
	}
}

pub fn conj(args []Term) Term {
	return Term{
		kind: .conj
		name: ''
		args: args
	}
}

pub fn disj(args []Term) Term {
	return Term{
		kind: .disj
		name: ''
		args: args
	}
}

pub fn impl(a Term, b Term) Term {
	return Term{
		kind: .implies
		name: ''
		args: [a, b]
	}
}

pub fn iff(a Term, b Term) Term {
	return Term{
		kind: .iff
		name: ''
		args: [a, b]
	}
}

pub fn ite(c Term, a Term, b Term) Term {
	return Term{
		kind: .ite
		name: ''
		args: [c, a, b]
	}
}

pub fn bv_var(name string, width int) Term {
	return Term{
		kind:  .bv_var
		name:  name
		args:  []Term{}
		width: width
	}
}

pub fn bv_const(value int, width int) Term {
	return Term{
		kind:  .bv_const
		name:  ''
		args:  []Term{}
		width: width
		value: value
	}
}

pub fn bv_not(a Term) Term {
	return Term{
		kind:  .bv_not
		name:  ''
		args:  [a]
		width: a.width
	}
}

pub fn bv_neg(a Term) Term {
	return Term{
		kind:  .bv_neg
		name:  ''
		args:  [a]
		width: a.width
	}
}

pub fn bv_and(a Term, b Term) Term {
	return Term{
		kind:  .bv_and
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_or(a Term, b Term) Term {
	return Term{
		kind:  .bv_or
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_xor(a Term, b Term) Term {
	return Term{
		kind:  .bv_xor
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_add(a Term, b Term) Term {
	return Term{
		kind:  .bv_add
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_sub(a Term, b Term) Term {
	return Term{
		kind:  .bv_sub
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

// bv_concat puts `a` in the high bits and `b` in the low bits.
pub fn bv_concat(a Term, b Term) Term {
	return Term{
		kind:  .bv_concat
		name:  ''
		args:  [a, b]
		width: a.width + b.width
	}
}

pub fn bv_extract(a Term, hi int, lo int) Term {
	return Term{
		kind:  .bv_extract
		name:  ''
		args:  [a]
		width: hi - lo + 1
		hi:    hi
		lo:    lo
	}
}

pub fn bv_eq(a Term, b Term) Term {
	return Term{
		kind: .bv_eq
		name: ''
		args: [a, b]
	}
}

pub fn bv_ult(a Term, b Term) Term {
	return Term{
		kind: .bv_ult
		name: ''
		args: [a, b]
	}
}

pub fn bv_ule(a Term, b Term) Term {
	return Term{
		kind: .bv_ule
		name: ''
		args: [a, b]
	}
}

pub fn bv_ite(c Term, a Term, b Term) Term {
	return Term{
		kind:  .bv_ite
		name:  ''
		args:  [c, a, b]
		width: a.width
	}
}

// is_bool reports whether `t` denotes a boolean (as opposed to a bit-vector).
pub fn is_bool(t Term) bool {
	match t.kind {
		.atom, .const_true, .const_false, .neg, .conj, .disj, .implies, .iff, .ite, .bv_eq,
		.bv_ult, .bv_ule {
			return true
		}
		else {
			return false
		}
	}
}

struct Encoder {
mut:
	next_var int
	clauses  [][]int
	true_lit int
}

fn (mut e Encoder) fresh() int {
	v := e.next_var
	e.next_var++
	return v
}

// true_bit returns a literal that is forced true, for constant bits.
fn (mut e Encoder) true_bit() int {
	if e.true_lit == 0 {
		v := e.fresh()
		e.clauses << [v]
		e.true_lit = v
	}
	return e.true_lit
}

fn (mut e Encoder) enc(t Term, atom_vars map[string]int) !int {
	match t.kind {
		.atom {
			if t.name !in atom_vars {
				return error('atom `${t.name}` is not declared')
			}
			return atom_vars[t.name]
		}
		.const_true {
			v := e.fresh()
			e.clauses << [v]
			return v
		}
		.const_false {
			v := e.fresh()
			e.clauses << [-v]
			return v
		}
		.neg {
			l := e.enc(t.args[0], atom_vars)!
			v := e.fresh()
			e.clauses << [-v, -l]
			e.clauses << [v, l]
			return v
		}
		.conj {
			mut lits := []int{}
			for a in t.args {
				lits << e.enc(a, atom_vars)!
			}
			v := e.fresh()
			if lits.len == 0 {
				e.clauses << [v]
				return v
			}
			for l in lits {
				e.clauses << [-v, l]
			}
			mut big := [v]
			for l in lits {
				big << -l
			}
			e.clauses << big
			return v
		}
		.disj {
			mut lits := []int{}
			for a in t.args {
				lits << e.enc(a, atom_vars)!
			}
			v := e.fresh()
			if lits.len == 0 {
				e.clauses << [-v]
				return v
			}
			for l in lits {
				e.clauses << [v, -l]
			}
			mut big := [-v]
			for l in lits {
				big << l
			}
			e.clauses << big
			return v
		}
		.implies {
			return e.enc(disj([neg(t.args[0]), t.args[1]]), atom_vars)!
		}
		.iff {
			a := e.enc(t.args[0], atom_vars)!
			b := e.enc(t.args[1], atom_vars)!
			v := e.fresh()
			e.clauses << [-v, -a, b]
			e.clauses << [-v, a, -b]
			e.clauses << [v, a, b]
			e.clauses << [v, -a, -b]
			return v
		}
		.ite {
			c := e.enc(t.args[0], atom_vars)!
			a := e.enc(t.args[1], atom_vars)!
			b := e.enc(t.args[2], atom_vars)!
			v := e.fresh()
			e.clauses << [-c, -a, v]
			e.clauses << [-c, a, -v]
			e.clauses << [c, -b, v]
			e.clauses << [c, b, -v]
			return v
		}
		.bv_eq {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in =')
			}
			return e.eq_bits(a, b)
		}
		.bv_ult {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in bvult')
			}
			return e.ult_bits(a, b)
		}
		.bv_ule {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in bvule')
			}
			return -e.ult_bits(b, a)
		}
		else {
			return error('expected a boolean term, got a bit-vector term')
		}
	}
}

// encode returns the Tseitin CNF of `assertions` over `atom_vars`.
pub fn encode(assertions []Term, atom_vars map[string]int) ![][]int {
	mut next := 1
	for _, v in atom_vars {
		if v >= next {
			next = v + 1
		}
	}
	mut e := Encoder{
		next_var: next
		clauses:  [][]int{}
		true_lit: 0
	}
	for a in assertions {
		root := e.enc(a, atom_vars)!
		e.clauses << [root]
	}
	return e.clauses
}

fn clause_key(c []int) string {
	mut norm := normalize(c)
	norm.sort()
	mut out := ''
	for i, lit in norm {
		if i > 0 {
			out += ' '
		}
		out += lit.str()
	}
	return out
}

// check_encoding verifies that `cnf` is exactly the encoding the kernel would
// produce for `assertions`, so the engine cannot substitute a different formula.
pub fn check_encoding(assertions []Term, atom_vars map[string]int, cnf [][]int) !bool {
	expected := encode(assertions, atom_vars)!
	mut want := []string{}
	for c in expected {
		want << clause_key(c)
	}
	mut got := []string{}
	for c in cnf {
		got << clause_key(c)
	}
	want.sort()
	got.sort()
	if want != got {
		return error('CNF is not the Tseitin encoding of the assertions')
	}
	return true
}

// --- Bit-blasting ----------------------------------------------------------

fn (mut e Encoder) and2(a int, b int) int {
	v := e.fresh()
	e.clauses << [-v, a]
	e.clauses << [-v, b]
	e.clauses << [v, -a, -b]
	return v
}

fn (mut e Encoder) or2(a int, b int) int {
	v := e.fresh()
	e.clauses << [v, -a]
	e.clauses << [v, -b]
	e.clauses << [-v, a, b]
	return v
}

fn (mut e Encoder) xor2(a int, b int) int {
	v := e.fresh()
	e.clauses << [-v, a, b]
	e.clauses << [-v, -a, -b]
	e.clauses << [v, -a, b]
	e.clauses << [v, a, -b]
	return v
}

// mux returns "if c then a else b" for literals.
fn (mut e Encoder) mux(c int, a int, b int) int {
	v := e.fresh()
	e.clauses << [-c, -a, v]
	e.clauses << [-c, a, -v]
	e.clauses << [c, -b, v]
	e.clauses << [c, b, -v]
	return v
}

fn (mut e Encoder) add_bits(a []int, b []int, carry_in int) ([]int, int) {
	mut out := []int{cap: a.len}
	mut carry := carry_in
	for i in 0 .. a.len {
		s1 := e.xor2(a[i], b[i])
		out << e.xor2(s1, carry)
		c1 := e.and2(a[i], b[i])
		c2 := e.and2(s1, carry)
		carry = e.or2(c1, c2)
	}
	return out, carry
}

fn (mut e Encoder) neg_bits(a []int) []int {
	mut out := []int{cap: a.len}
	mut carry := e.true_bit()
	for i in 0 .. a.len {
		inv := -a[i]
		out << e.xor2(inv, carry)
		carry = e.and2(inv, carry)
	}
	return out
}

fn (mut e Encoder) eq_bits(a []int, b []int) int {
	mut acc := -e.true_bit()
	for i in 0 .. a.len {
		acc = e.or2(acc, e.xor2(a[i], b[i]))
	}
	return -acc
}

// ult_bits is unsigned a < b: a - b borrows iff a + ~b + 1 has no carry out.
fn (mut e Encoder) ult_bits(a []int, b []int) int {
	mut nb := []int{cap: b.len}
	for x in b {
		nb << -x
	}
	_, carry := e.add_bits(a, nb, e.true_bit())
	return -carry
}

fn (mut e Encoder) blast(t Term, atom_vars map[string]int) ![]int {
	match t.kind {
		.bv_var {
			if t.width <= 0 {
				return error('bit-vector `${t.name}` has non-positive width')
			}
			mut bits := []int{cap: t.width}
			for i in 0 .. t.width {
				key := '${t.name}#${i}'
				if key !in atom_vars {
					return error('bit `${key}` is not declared')
				}
				bits << atom_vars[key]
			}
			return bits
		}
		.bv_const {
			if t.width <= 0 {
				return error('bit-vector constant has non-positive width')
			}
			if t.width > 63 {
				return error('bit-vector constants wider than 63 bits are not supported yet')
			}
			one := e.true_bit()
			mut bits := []int{cap: t.width}
			for i in 0 .. t.width {
				bits << if ((t.value >> i) & 1) == 1 { one } else { -one }
			}
			return bits
		}
		.bv_not {
			a := e.blast(t.args[0], atom_vars)!
			mut out := []int{cap: a.len}
			for x in a {
				out << -x
			}
			return out
		}
		.bv_neg {
			a := e.blast(t.args[0], atom_vars)!
			return e.neg_bits(a)
		}
		.bv_and, .bv_or, .bv_xor, .bv_add, .bv_sub {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch')
			}
			match t.kind {
				.bv_and {
					mut out := []int{cap: a.len}
					for i in 0 .. a.len {
						out << e.and2(a[i], b[i])
					}
					return out
				}
				.bv_or {
					mut out := []int{cap: a.len}
					for i in 0 .. a.len {
						out << e.or2(a[i], b[i])
					}
					return out
				}
				.bv_xor {
					mut out := []int{cap: a.len}
					for i in 0 .. a.len {
						out << e.xor2(a[i], b[i])
					}
					return out
				}
				.bv_add {
					false_lit := -e.true_bit()
					out, _ := e.add_bits(a, b, false_lit)
					return out
				}
				else {
					// bv_sub: a + ~b + 1
					mut nb := []int{cap: b.len}
					for x in b {
						nb << -x
					}
					out, _ := e.add_bits(a, nb, e.true_bit())
					return out
				}
			}
		}
		.bv_concat {
			hi := e.blast(t.args[0], atom_vars)!
			lo := e.blast(t.args[1], atom_vars)!
			mut out := []int{cap: hi.len + lo.len}
			for x in lo {
				out << x
			}
			for x in hi {
				out << x
			}
			return out
		}
		.bv_extract {
			a := e.blast(t.args[0], atom_vars)!
			if t.lo < 0 || t.hi < t.lo || t.hi >= a.len {
				return error('invalid extract range [${t.hi}:${t.lo}] of a ${a.len}-bit vector')
			}
			mut out := []int{cap: t.hi - t.lo + 1}
			for i in t.lo .. (t.hi + 1) {
				out << a[i]
			}
			return out
		}
		.bv_ite {
			c := e.enc(t.args[0], atom_vars)!
			a := e.blast(t.args[1], atom_vars)!
			b := e.blast(t.args[2], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in ite')
			}
			mut out := []int{cap: a.len}
			for i in 0 .. a.len {
				out << e.mux(c, a[i], b[i])
			}
			return out
		}
		else {
			return error('expected a bit-vector term')
		}
	}
}

// --- RUP certificates ------------------------------------------------------
//
// A RupStep claims that `lits` follows from the clauses named by `hints` by
// unit propagation: assume the negation of `lits`, then each hinted clause
// must be unit (assign it) or conflicting, and the last hint must conflict.
// This is the LRAT core; every clause a CDCL solver learns is RUP.

pub struct RupStep {
pub:
	id    int
	lits  []int
	hints []int
}

pub fn (s RupStep) str() string {
	mut lits := ''
	for i, lit in s.lits {
		if i > 0 {
			lits += ' '
		}
		lits += lit.str()
	}
	mut hints := ''
	for i, h in s.hints {
		if i > 0 {
			hints += ' '
		}
		hints += h.str()
	}
	return '${s.id} ${lits} 0 ${hints} 0'
}

pub fn format_rup_steps(steps []RupStep) string {
	mut out := ''
	for s in steps {
		out += '${s}\n'
	}
	return out
}

// parse_rup_proof reads lines of the form:
//   <id> <lits...> 0 <hint ids...> 0
// Lines starting with `#` or `c` are comments.
pub fn parse_rup_proof(text string) ![]RupStep {
	mut steps := []RupStep{}
	for line_nr, raw in text.split_into_lines() {
		line := raw.trim_space()
		if line == '' || line.starts_with('#') || line == 'c' || line.starts_with('c ') {
			continue
		}
		toks := line.split(' ').filter(it != '')
		if toks.len < 3 {
			return error('line ${line_nr + 1}: expected "<id> <lits...> 0 <hints...> 0"')
		}
		id := toks[0].int()
		mut i := 1
		mut lits := []int{}
		for i < toks.len && toks[i] != '0' {
			lits << toks[i].int()
			i++
		}
		if i >= toks.len {
			return error('line ${line_nr + 1}: missing 0 after literals')
		}
		i++
		mut hints := []int{}
		for i < toks.len && toks[i] != '0' {
			hints << toks[i].int()
			i++
		}
		if i >= toks.len {
			return error('line ${line_nr + 1}: missing final 0')
		}
		steps << RupStep{
			id:    id
			lits:  lits
			hints: hints
		}
	}
	return steps
}

// check_rup verifies a sequence of RUP steps against `cnf`. Each step is
// checked against the input clauses plus the steps accepted before it.
pub fn check_rup(cnf [][]int, steps []RupStep) !bool {
	mut clauses := map[int][]int{}
	for i, c in cnf {
		clauses[i + 1] = normalize(c)
	}
	for step in steps {
		if step.id <= 0 {
			return error('invalid clause id ${step.id}')
		}
		if step.id in clauses {
			return error('clause id ${step.id} already exists')
		}
		mut assign := map[int]int{} // variable -> 1 (true) or -1 (false)
		mut inconsistent := false
		for lit in step.lits {
			v := var_of(lit)
			want := if lit > 0 { -1 } else { 1 }
			if v in assign && assign[v] != want {
				inconsistent = true
				break
			}
			assign[v] = want
		}
		mut conflict := false
		if !inconsistent {
			for h in step.hints {
				if h !in clauses {
					return error('step ${step.id}: unknown hint ${h}')
				}
				c := clauses[h]
				mut unassigned := 0
				mut unit := 0
				mut satisfied := false
				for lit in c {
					val := assign[var_of(lit)] or { 0 }
					if val == 0 {
						unassigned++
						unit = lit
					} else if (lit > 0 && val == 1) || (lit < 0 && val == -1) {
						satisfied = true
						break
					}
				}
				if satisfied {
					return error('step ${step.id}: hint ${h} is satisfied, expected unit or conflict')
				}
				if unassigned == 0 {
					conflict = true
					break
				}
				if unassigned > 1 {
					return error('step ${step.id}: hint ${h} is not unit')
				}
				assign[var_of(unit)] = if unit > 0 { 1 } else { -1 }
			}
		}
		if !conflict && !inconsistent {
			return error('step ${step.id}: hints do not lead to a conflict')
		}
		clauses[step.id] = normalize(step.lits)
		if step.lits.len == 0 {
			return true
		}
	}
	return error('proof does not derive the empty clause')
}
