module kernel

// The trusted core of Vouch: the certificate checker, the boolean and
// bit-vector term language, and the CNF encoding the engine must match.
//
// This module stays small and dependency-free. It never imports the solver,
// and no certificate is trusted just because the solver produced it.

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

fn var_of(lit int) int {
	return if lit < 0 { -lit } else { lit }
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
	bv_mul
	bv_concat
	bv_extract
	bv_eq
	bv_ult
	bv_ule
	bv_ite
	int_const
	int_var
	int_add
	int_mul
	int_neg
	int_le
	int_lt
	bv_shl
	bv_lshr
	bv_ashr
	bv_slt
	bv_sle
	bv_zext
	bv_sext
	bv_repeat
	bv_rotl
	bv_rotr
	bv_udiv
	bv_urem
	bv_sdiv
	bv_srem
	bv_smod
	bv_rol
	bv_ror
	uf_app
	uf_eq
	real_le
	real_lt
	rat_const
	int_ite
	forall
	exists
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
	bits  []int = [] // explicit bits (LSB first) for wide bit-vector constants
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

pub fn bv_const_bits(bits []int) Term {
	return Term{
		kind:  .bv_const
		name:  ''
		args:  []Term{}
		width: bits.len
		bits:  bits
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

pub fn bv_mul(a Term, b Term) Term {
	return Term{
		kind:  .bv_mul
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

pub fn bv_shl(a Term, b Term) Term {
	return Term{
		kind:  .bv_shl
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_lshr(a Term, b Term) Term {
	return Term{
		kind:  .bv_lshr
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_ashr(a Term, b Term) Term {
	return Term{
		kind:  .bv_ashr
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_slt(a Term, b Term) Term {
	return Term{
		kind: .bv_slt
		name: ''
		args: [a, b]
	}
}

pub fn bv_sle(a Term, b Term) Term {
	return Term{
		kind: .bv_sle
		name: ''
		args: [a, b]
	}
}

pub fn bv_zero_extend(a Term, n int) Term {
	return Term{
		kind:  .bv_zext
		name:  ''
		args:  [a]
		width: a.width + n
		value: n
	}
}

pub fn bv_sign_extend(a Term, n int) Term {
	return Term{
		kind:  .bv_sext
		name:  ''
		args:  [a]
		width: a.width + n
		value: n
	}
}

pub fn bv_repeat(a Term, n int) Term {
	return Term{
		kind:  .bv_repeat
		name:  ''
		args:  [a]
		width: a.width * n
		value: n
	}
}

pub fn bv_rotate_left(a Term, n int) Term {
	return Term{
		kind:  .bv_rotl
		name:  ''
		args:  [a]
		width: a.width
		value: n
	}
}

pub fn bv_rotate_right(a Term, n int) Term {
	return Term{
		kind:  .bv_rotr
		name:  ''
		args:  [a]
		width: a.width
		value: n
	}
}

pub fn bv_udiv(a Term, b Term) Term {
	return Term{
		kind:  .bv_udiv
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_urem(a Term, b Term) Term {
	return Term{
		kind:  .bv_urem
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_sdiv(a Term, b Term) Term {
	return Term{
		kind:  .bv_sdiv
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_srem(a Term, b Term) Term {
	return Term{
		kind:  .bv_srem
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_smod(a Term, b Term) Term {
	return Term{
		kind:  .bv_smod
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn uf_app(name string, args []Term) Term {
	return Term{
		kind: .uf_app
		name: name
		args: args
	}
}

pub fn uf_eq(a Term, b Term) Term {
	return Term{
		kind: .uf_eq
		name: ''
		args: [a, b]
	}
}

// is_uf reports whether `t` is an uninterpreted-function application.
pub fn is_uf(t Term) bool {
	return t.kind == .uf_app
}

// uf_key is the canonical structure key of an uninterpreted term.
pub fn uf_key(t Term) string {
	// The full structural key: distinct terms must never share a key, since
	// congruence closure unions terms by it.
	return term_key(t)
}

// uf_eq_key is order-independent, since equality is symmetric.
pub fn uf_eq_key(t Term) string {
	k1 := uf_key(t.args[0])
	k2 := uf_key(t.args[1])
	if k1 <= k2 {
		return 'u;${k1};${k2}'
	}
	return 'u;${k2};${k1}'
}

pub fn bv_rol(a Term, b Term) Term {
	return Term{
		kind:  .bv_rol
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn bv_ror(a Term, b Term) Term {
	return Term{
		kind:  .bv_ror
		name:  ''
		args:  [a, b]
		width: a.width
	}
}

pub fn real_le(a Term, b Term) Term {
	return Term{
		kind: .real_le
		name: ''
		args: [a, b]
	}
}

pub fn real_lt(a Term, b Term) Term {
	return Term{
		kind: .real_lt
		name: ''
		args: [a, b]
	}
}

// int_ite is the integer-valued conditional `if c then a else b`. It is not
// part of the linear language: a frontend must expand it before encoding.
pub fn int_ite(c Term, a Term, b Term) Term {
	return Term{
		kind: .int_ite
		name: ''
		args: [c, a, b]
	}
}

// rat_const is the exact rational num/den (den > 0).
pub fn rat_const(num int, den int) Term {
	return Term{
		kind:  .rat_const
		name:  ''
		args:  []Term{}
		value: num
		hi:    den
	}
}

// is_bool reports whether `t` denotes a boolean (as opposed to a bit-vector).
pub fn is_bool(t Term) bool {
	match t.kind {
		.atom, .const_true, .const_false, .neg, .conj, .disj, .implies, .iff, .ite, .bv_eq,
		.bv_ult, .bv_ule, .bv_slt, .bv_sle, .int_le, .int_lt, .real_le, .real_lt, .forall,
		.exists {
			return true
		}
		else {
			return false
		}
	}
}

// is_int reports whether `t` denotes an integer-valued term.
pub fn is_int(t Term) bool {
	match t.kind {
		.int_const, .int_var, .int_add, .int_mul, .int_neg, .int_ite {
			return true
		}
		else {
			return false
		}
	}
}

struct Encoder {
mut:
	next_var    int
	clauses     [][]int
	true_lit    int
	cache       map[string]int   // term key -> boolean literal (hash-consing)
	blast_cache map[string][]int // term key -> bit literals (hash-consing)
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

// enc returns a literal equivalent to `t`, reusing the literal of an already
// encoded equal term (hash-consing).
fn (mut e Encoder) enc(t Term, atom_vars map[string]int) !int {
	key := term_key(t)
	if key in e.cache {
		return e.cache[key]
	}
	v := e.enc_uncached(t, atom_vars)!
	e.cache[key] = v
	return v
}

fn (mut e Encoder) enc_uncached(t Term, atom_vars map[string]int) !int {
	match t.kind {
		.atom {
			key := bool_atom_key(t.name)
			if key !in atom_vars {
				return error('atom `${t.name}` is not declared')
			}
			return atom_vars[key]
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
		.int_le, .int_lt, .real_le, .real_lt {
			key := arith_atom_key(t)!
			if key !in atom_vars {
				return error('atom `${key}` is not declared')
			}
			return atom_vars[key]
		}
		.uf_eq {
			key := uf_eq_key(t)
			if key !in atom_vars {
				return error('atom `${key}` is not declared')
			}
			return atom_vars[key]
		}
		.bv_slt {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in bvslt')
			}
			return e.slt_bits(a, b)
		}
		.bv_sle {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in bvsle')
			}
			return -e.slt_bits(b, a)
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
		next_var:    next
		clauses:     [][]int{}
		true_lit:    0
		cache:       map[string]int{}
		blast_cache: map[string][]int{}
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

// mul_bits is shift-add multiplication, truncated to the width of the inputs.
fn (mut e Encoder) mul_bits(a []int, b []int) []int {
	false_lit := -e.true_bit()
	mut acc := []int{len: a.len}
	for i in 0 .. acc.len {
		acc[i] = false_lit
	}
	for i in 0 .. b.len {
		mut partial := []int{len: a.len}
		for j in 0 .. a.len {
			if j < i {
				partial[j] = false_lit
			} else {
				partial[j] = e.and2(a[j - i], b[i])
			}
		}
		sum, _ := e.add_bits(acc, partial, false_lit)
		acc = sum.clone()
	}
	return acc
}

// shift_bits is a barrel shifter: one mux stage per bit of the shift amount.
fn (mut e Encoder) shift_bits(a []int, amt []int, kind TermKind) []int {
	n := a.len
	sign := a[n - 1]
	mut cur := a.clone()
	for i in 0 .. amt.len {
		step := 1 << i
		mut next := []int{len: n}
		for j in 0 .. n {
			mut shifted := 0
			match kind {
				.bv_shl {
					shifted = if j >= step { cur[j - step] } else { -e.true_bit() }
				}
				.bv_lshr {
					shifted = if j + step < n { cur[j + step] } else { -e.true_bit() }
				}
				else {
					shifted = if j + step < n { cur[j + step] } else { sign }
				}
			}
			next[j] = e.mux(amt[i], shifted, cur[j])
		}
		cur = next.clone()
	}
	return cur
}

// slt_bits is signed a < b: flip the sign bits, then compare unsigned.
fn (mut e Encoder) slt_bits(a []int, b []int) int {
	n := a.len
	one := e.true_bit()
	mut ca := a.clone()
	mut cb := b.clone()
	ca[n - 1] = e.xor2(a[n - 1], one)
	cb[n - 1] = e.xor2(b[n - 1], one)
	return e.ult_bits(ca, cb)
}

fn invert_bits(a []int) []int {
	mut out := []int{cap: a.len}
	for x in a {
		out << -x
	}
	return out
}

// udiv_bits is restoring division over bit lists (LSB first). Division by zero
// follows SMT-LIB: the quotient is all ones and the remainder is the dividend.
fn (mut e Encoder) udiv_bits(a []int, b []int) ([]int, []int) {
	n := a.len
	false_lit := -e.true_bit()
	mut rem := []int{len: n + 1}
	for i in 0 .. n + 1 {
		rem[i] = false_lit
	}
	mut quot := []int{len: n}
	for k in 0 .. n {
		i := n - 1 - k
		mut shifted := []int{len: n + 1}
		shifted[0] = a[i]
		for j in 1 .. n + 1 {
			shifted[j] = rem[j - 1]
		}
		mut ext_b := b.clone()
		ext_b << false_lit
		ge := -e.ult_bits(shifted, ext_b)
		diff, _ := e.add_bits(shifted, invert_bits(ext_b), e.true_bit())
		mut next := []int{len: n + 1}
		for j in 0 .. n + 1 {
			next[j] = e.mux(ge, diff[j], shifted[j])
		}
		rem = next.clone()
		quot[i] = ge
	}
	return quot, rem[..n]
}

// cond_neg returns -a when `sign` is true, and a otherwise.
fn (mut e Encoder) cond_neg(a []int, sign int) []int {
	negated := e.neg_bits(a)
	mut out := []int{cap: a.len}
	for i in 0 .. a.len {
		out << e.mux(sign, negated[i], a[i])
	}
	return out
}

// rotate_bits is a barrel rotator: rotate by 2^i (mod n) per bit of the amount.
fn (mut e Encoder) rotate_bits(a []int, amt []int, left bool) []int {
	n := a.len
	mut cur := a.clone()
	for i in 0 .. amt.len {
		step := (1 << i) % n
		mut next := []int{len: n}
		for j in 0 .. n {
			idx := if left { (j - step + n) % n } else { (j + step) % n }
			next[j] = e.mux(amt[i], cur[idx], cur[j])
		}
		cur = next.clone()
	}
	return cur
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

// blast returns bit literals for `t`, reusing the circuit of an already
// blasted equal term (hash-consing).
fn (mut e Encoder) blast(t Term, atom_vars map[string]int) ![]int {
	key := term_key(t)
	if key in e.blast_cache {
		return e.blast_cache[key].clone()
	}
	v := e.blast_uncached(t, atom_vars)!
	e.blast_cache[key] = v.clone()
	return v
}

fn (mut e Encoder) blast_uncached(t Term, atom_vars map[string]int) ![]int {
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
			one := e.true_bit()
			if t.bits.len > 0 {
				if t.bits.len != t.width {
					return error('bit-vector constant has the wrong number of bits')
				}
				mut out := []int{cap: t.width}
				for bit in t.bits {
					out << if bit == 1 { one } else { -one }
				}
				return out
			}
			if t.width > 63 {
				return error('bit-vector constants wider than 63 bits need an explicit bit list')
			}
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
		.bv_mul {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in multiplication')
			}
			return e.mul_bits(a, b)
		}
		.bv_shl, .bv_lshr, .bv_ashr {
			a := e.blast(t.args[0], atom_vars)!
			amt := e.blast(t.args[1], atom_vars)!
			if a.len != amt.len {
				return error('bit-vector width mismatch in shift')
			}
			return e.shift_bits(a, amt, t.kind)
		}
		.bv_zext {
			a := e.blast(t.args[0], atom_vars)!
			if t.value < 0 {
				return error('negative zero_extend')
			}
			false_lit := -e.true_bit()
			mut out := a.clone()
			for _ in 0 .. t.value {
				out << false_lit
			}
			return out
		}
		.bv_sext {
			a := e.blast(t.args[0], atom_vars)!
			if t.value < 0 {
				return error('negative sign_extend')
			}
			sign := a[a.len - 1]
			mut out := a.clone()
			for _ in 0 .. t.value {
				out << sign
			}
			return out
		}
		.bv_repeat {
			a := e.blast(t.args[0], atom_vars)!
			if t.value <= 0 {
				return error('repeat count must be positive')
			}
			mut out := []int{cap: a.len * t.value}
			for _ in 0 .. t.value {
				for x in a {
					out << x
				}
			}
			return out
		}
		.bv_rotl, .bv_rotr {
			a := e.blast(t.args[0], atom_vars)!
			n := a.len
			k := t.value % n
			mut out := []int{cap: n}
			for j in 0 .. n {
				idx := if t.kind == .bv_rotl { (j - k + n) % n } else { (j + k) % n }
				out << a[idx]
			}
			return out
		}
		.bv_udiv, .bv_urem {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in division')
			}
			q, r := e.udiv_bits(a, b)
			return if t.kind == .bv_udiv { q } else { r }
		}
		.bv_sdiv, .bv_srem, .bv_smod {
			a := e.blast(t.args[0], atom_vars)!
			b := e.blast(t.args[1], atom_vars)!
			if a.len != b.len {
				return error('bit-vector width mismatch in signed division')
			}
			sign_a := a[a.len - 1]
			sign_b := b[b.len - 1]
			aa := e.cond_neg(a, sign_a)
			bb := e.cond_neg(b, sign_b)
			q, r := e.udiv_bits(aa, bb)
			nq := e.neg_bits(q)
			nr := e.neg_bits(r)
			qsign := e.xor2(sign_a, sign_b)
			mut qs := []int{cap: q.len}
			mut rs := []int{cap: r.len}
			for i in 0 .. q.len {
				qs << e.mux(qsign, nq[i], q[i])
				rs << e.mux(sign_a, nr[i], r[i])
			}
			if t.kind == .bv_sdiv {
				return qs
			}
			if t.kind == .bv_srem {
				return rs
			}
			// bvsmod, exactly as the SMT-LIB definition:
			// if signs are equal then srem
			// else if s < 0 then srem + t
			// else srem + t as well (only the sign of srem differs)
			false_lit := -e.true_bit()
			same := -e.xor2(sign_a, sign_b)
			mut base := []int{cap: a.len}
			mut addend := []int{cap: a.len}
			for i in 0 .. a.len {
				base << e.mux(sign_a, nr[i], r[i])
				addend << e.mux(same, false_lit, b[i])
			}
			sum, _ := e.add_bits(base, addend, false_lit)
			return sum
		}
		.bv_rol, .bv_ror {
			a := e.blast(t.args[0], atom_vars)!
			amt := e.blast(t.args[1], atom_vars)!
			if a.len != amt.len {
				return error('bit-vector width mismatch in rotate')
			}
			return e.rotate_bits(a, amt, t.kind == .bv_rol)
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
	mut converted := []ProofStep{cap: steps.len}
	for s in steps {
		converted << ProofStep(s)
	}
	return check_proof(cnf, []TheoryAtom{}, converted)
}

// --- Arithmetic ------------------------------------------------------------
//
// Linear integer terms. Every arithmetic atom is normalized to
// `sum(c_i * x_i) + k <= 0`, so the engine and the certificate checker agree
// on one canonical form.

pub struct LinearExpr {
pub mut:
	coeffs   map[string]int
	constant int
}

fn lin_add(mut e LinearExpr, f LinearExpr) {
	e.constant += f.constant
	for name, c in f.coeffs {
		e.coeffs[name] += c
	}
}

fn lin_neg(f LinearExpr) LinearExpr {
	mut out := LinearExpr{
		coeffs:   map[string]int{}
		constant: -f.constant
	}
	for name, c in f.coeffs {
		out.coeffs[name] = -c
	}
	return out
}

// normalize_linear drops zero coefficients so equal expressions share a form.
fn normalize_linear(e LinearExpr) LinearExpr {
	mut out := LinearExpr{
		coeffs:   map[string]int{}
		constant: e.constant
	}
	for name, c in e.coeffs {
		if c != 0 {
			out.coeffs[name] = c
		}
	}
	return out
}

pub fn int_const(value int) Term {
	return Term{
		kind:  .int_const
		name:  ''
		args:  []Term{}
		value: value
	}
}

pub fn int_var(name string) Term {
	return Term{
		kind: .int_var
		name: name
		args: []Term{}
	}
}

pub fn int_add(args []Term) Term {
	return Term{
		kind: .int_add
		name: ''
		args: args
	}
}

pub fn int_mul(args []Term) Term {
	return Term{
		kind: .int_mul
		name: ''
		args: args
	}
}

pub fn int_neg(a Term) Term {
	return Term{
		kind: .int_neg
		name: ''
		args: [a]
	}
}

pub fn int_le(a Term, b Term) Term {
	return Term{
		kind: .int_le
		name: ''
		args: [a, b]
	}
}

pub fn int_lt(a Term, b Term) Term {
	return Term{
		kind: .int_lt
		name: ''
		args: [a, b]
	}
}

pub fn linearize(t Term) !LinearExpr {
	match t.kind {
		.int_const {
			return LinearExpr{
				coeffs:   map[string]int{}
				constant: t.value
			}
		}
		.int_var {
			mut m := map[string]int{}
			m[t.name] = 1
			return LinearExpr{
				coeffs:   m
				constant: 0
			}
		}
		.int_add {
			mut e := LinearExpr{
				coeffs:   map[string]int{}
				constant: 0
			}
			for a in t.args {
				lin_add(mut e, linearize(a)!)
			}
			return e
		}
		.int_neg {
			return lin_neg(linearize(t.args[0])!)
		}
		.int_mul {
			mut scale := 1
			mut other := LinearExpr{
				coeffs:   map[string]int{}
				constant: 0
			}
			mut have := false
			for a in t.args {
				if a.kind == .int_const {
					scale *= a.value
					continue
				}
				if have {
					return error('nonlinear multiplication is not supported')
				}
				other = linearize(a)!
				have = true
			}
			if !have {
				return LinearExpr{
					coeffs:   map[string]int{}
					constant: scale
				}
			}
			mut out := LinearExpr{
				coeffs:   map[string]int{}
				constant: other.constant * scale
			}
			for name, c in other.coeffs {
				out.coeffs[name] = c * scale
			}
			return out
		}
		else {
			return error('expected a linear integer term')
		}
	}
}

fn gcd(a int, b int) int {
	mut x := a
	mut y := b
	for y != 0 {
		tmp := x % y
		x = y
		y = tmp
	}
	return if x < 0 { -x } else { x }
}

fn lcm(a int, b int) int {
	if a == 0 || b == 0 {
		return 1
	}
	return a / gcd(a, b) * b
}

// decimal_scale is the least common multiple of the rational denominators in t.
fn decimal_scale(t Term) int {
	mut s := 1
	if t.kind == .rat_const && t.hi > 0 {
		s = lcm(s, t.hi)
	}
	for a in t.args {
		s = lcm(s, decimal_scale(a))
	}
	return s
}

// lin_scaled is linearize multiplied by `k`, where k is a multiple of every
// rational denominator, so rational constants stay exact integers.
fn lin_scaled(t Term, k int) !LinearExpr {
	match t.kind {
		.int_const {
			return LinearExpr{
				coeffs:   map[string]int{}
				constant: t.value * k
			}
		}
		.rat_const {
			if t.hi <= 0 || k % t.hi != 0 {
				return error('invalid rational constant')
			}
			return LinearExpr{
				coeffs:   map[string]int{}
				constant: t.value * (k / t.hi)
			}
		}
		.int_var {
			mut m := map[string]int{}
			m[t.name] = k
			return LinearExpr{
				coeffs:   m
				constant: 0
			}
		}
		.int_add {
			mut e := LinearExpr{
				coeffs:   map[string]int{}
				constant: 0
			}
			for a in t.args {
				lin_add(mut e, lin_scaled(a, k)!)
			}
			return e
		}
		.int_neg {
			return lin_neg(lin_scaled(t.args[0], k)!)
		}
		.int_mul {
			mut factor := 1
			mut rest := Term{}
			mut have := false
			for a in t.args {
				if a.kind == .int_const {
					factor *= a.value
				} else if have {
					return error('nonlinear multiplication is not supported')
				} else {
					rest = a
					have = true
				}
			}
			if !have {
				return LinearExpr{
					coeffs:   map[string]int{}
					constant: factor * k
				}
			}
			return lin_scaled(rest, k * factor)
		}
		else {
			return error('expected a linear integer term')
		}
	}
}

// atom_ineq returns `e <= 0` for an arithmetic atom, scaled to clear decimal
// denominators. For integers, `a < b` is `a - b + 1 <= 0`.
pub fn atom_ineq(t Term) !LinearExpr {
	mut e := LinearExpr{
		coeffs:   map[string]int{}
		constant: 0
	}
	match t.kind {
		.int_le, .int_lt, .real_le, .real_lt {
			scale := lcm(decimal_scale(t.args[0]), decimal_scale(t.args[1]))
			lin_add(mut e, lin_scaled(t.args[0], scale)!)
			lin_add(mut e, lin_neg(lin_scaled(t.args[1], scale)!))
			if t.kind == .int_lt {
				e.constant += scale
			}
			return normalize_linear(e)
		}
		else {
			return error('expected an arithmetic atom')
		}
	}
}

pub fn bool_atom_key(name string) string {
	return 'b;${name}'
}

// arith_atom_key is the canonical name of an arithmetic atom, shared by the
// frontend (to declare variables) and the kernel (to look them up).
pub fn is_real_atom(t Term) bool {
	return t.kind == .real_le || t.kind == .real_lt
}

pub fn is_strict_atom(t Term) bool {
	return t.kind == .real_lt
}

pub fn arith_atom_key(t Term) !string {
	e := atom_ineq(t)!
	mut names := e.coeffs.keys()
	names.sort()
	// the tag separates integer from real atoms, and strict from non-strict
	mut out := if is_real_atom(t) { 'r;' } else { 'i;' }
	for n in names {
		out += '${e.coeffs[n]};${n};'
	}
	out += '${e.constant}'
	if is_strict_atom(t) {
		out += ';s'
	}
	return out
}

// TheoryAtom is an arithmetic atom as the engine sees it:
// `sum(coeffs[x] * x) + constant <= 0` is true when literal `var_id` is true.
pub struct TheoryAtom {
pub:
	var_id   int
	coeffs   map[string]int
	constant int
	strict   bool // the inequality is `< 0`, not `<= 0`
	real     bool // the atom came from the Real sort
}

struct AtomCollector {
mut:
	atoms []TheoryAtom
	seen  map[int]bool
}

fn (mut c AtomCollector) collect(t Term, atom_vars map[string]int) ! {
	if t.kind == .int_le || t.kind == .int_lt || t.kind == .real_le || t.kind == .real_lt {
		key := arith_atom_key(t)!
		if key !in atom_vars {
			return error('arithmetic atom `${key}` is not declared')
		}
		id := atom_vars[key]
		if id !in c.seen {
			c.seen[id] = true
			e := atom_ineq(t)!
			c.atoms << TheoryAtom{
				var_id:   id
				coeffs:   e.coeffs
				constant: e.constant
				strict:   is_strict_atom(t)
				real:     is_real_atom(t)
			}
		}
		return
	}
	for a in t.args {
		c.collect(a, atom_vars)!
	}
}

pub fn theory_atoms(assertions []Term, atom_vars map[string]int) ![]TheoryAtom {
	mut c := AtomCollector{
		seen: map[int]bool{}
	}
	for a in assertions {
		c.collect(a, atom_vars)!
	}
	return c.atoms
}

// FarkasStep is a theory lemma: the clause `lits` is valid because assuming
// all of its literals false turns the atoms' inequalities into a nonnegative
// combination that collapses to `0 <= negative`.
pub struct FarkasStep {
pub:
	id     int
	lits   []int
	coeffs []int
}

pub fn (s FarkasStep) str() string {
	mut pairs := ''
	for i, lit in s.lits {
		if i > 0 {
			pairs += ' '
		}
		pairs += '${s.coeffs[i]}:${lit}'
	}
	return 't ${s.id} ${pairs} 0'
}

pub fn check_farkas(atoms []TheoryAtom, step FarkasStep) !bool {
	if step.lits.len != step.coeffs.len {
		return error('step ${step.id}: literals and coefficients differ in length')
	}
	mut table := map[int]TheoryAtom{}
	for a in atoms {
		table[a.var_id] = a
	}
	mut total := map[string]int{}
	mut constant := 0
	mut strict := false
	mut used := map[int]bool{}
	for i, lit in step.lits {
		coef := step.coeffs[i]
		if coef <= 0 {
			return error('step ${step.id}: coefficients must be positive')
		}
		v := var_of(lit)
		if v in used {
			return error('step ${step.id}: atom ${v} appears twice')
		}
		used[v] = true
		if v !in table {
			return error('step ${step.id}: ${lit} is not an arithmetic atom')
		}
		entry := table[v]
		if lit > 0 {
			if entry.real {
				// atom false: e >= 0, that is -e <= 0, strict if the atom was <=
				for name, c in entry.coeffs {
					total[name] += -c * coef
				}
				constant += -entry.constant * coef
				if !entry.strict {
					strict = true
				}
			} else {
				// atom false over integers: e > 0, that is 1 - e <= 0
				for name, c in entry.coeffs {
					total[name] += -c * coef
				}
				constant += (1 - entry.constant) * coef
			}
		} else {
			// atom true: e <= 0, or e < 0 when strict
			for name, c in entry.coeffs {
				total[name] += c * coef
			}
			constant += entry.constant * coef
			if entry.strict {
				strict = true
			}
		}
	}
	for name, c in total {
		if c != 0 {
			return error('step ${step.id}: variable `${name}` does not cancel')
		}
	}
	if constant > 0 || (constant == 0 && strict) {
		return true
	}
	return error('step ${step.id}: combination is not contradictory')
}

// ProofStep is a unit-propagation step, a theory lemma, or a definition.
pub type ProofStep = ArrayStep
	| CongruenceStep
	| DefinitionStep
	| FarkasStep
	| RupStep
	| SharingStep
	| TermStep

pub fn format_proof(steps []ProofStep) string {
	mut out := ''
	for s in steps {
		out += match s {
			RupStep { s.str() }
			FarkasStep { s.str() }
			CongruenceStep { s.str() }
			DefinitionStep { s.str() }
			TermStep { s.str() }
			ArrayStep { s.str() }
			SharingStep { s.str() }
		}
		out += '\n'
	}
	return out
}

pub fn parse_proof(text string) ![]ProofStep {
	mut steps := []ProofStep{}
	for _, raw in text.split_into_lines() {
		line := raw.trim_space()
		if line == '' || line.starts_with('#') || line == 'c' || line.starts_with('c ') {
			continue
		}
		toks := line.split(' ').filter(it != '')
		if toks[0] == 't' {
			if toks.len < 3 {
				return error('expected "t <id> <coef>:<lit> ... 0"')
			}
			mut lits := []int{}
			mut coeffs := []int{}
			mut i := 2
			for i < toks.len && toks[i] != '0' {
				parts := toks[i].split(':')
				if parts.len != 2 {
					return error('expected <coef>:<lit>, got `${toks[i]}`')
				}
				coeffs << parts[0].int()
				lits << parts[1].int()
				i++
			}
			steps << ProofStep(FarkasStep{
				id:     toks[1].int()
				lits:   lits
				coeffs: coeffs
			})
			continue
		}
		if toks[0] == 'g' {
			if toks.len < 3 {
				return error('expected "g <id> <lits...> 0"')
			}
			mut lits := []int{}
			mut i := 2
			for i < toks.len && toks[i] != '0' {
				lits << toks[i].int()
				i++
			}
			steps << ProofStep(CongruenceStep{
				id:   toks[1].int()
				lits: lits
			})
			continue
		}
		if toks[0] == 'r' {
			if toks.len < 3 {
				return error('expected "r <id> <lits...> 0"')
			}
			mut lits := []int{}
			mut i := 2
			for i < toks.len && toks[i] != '0' {
				lits << toks[i].int()
				i++
			}
			steps << ProofStep(ArrayStep{
				id:   toks[1].int()
				lits: lits
			})
			continue
		}
		if toks[0] == 's' {
			if toks.len < 3 {
				return error('expected "s <id> <lits...> 0"')
			}
			mut lits := []int{}
			mut i := 2
			for i < toks.len && toks[i] != '0' {
				lits << toks[i].int()
				i++
			}
			steps << ProofStep(SharingStep{
				id:   toks[1].int()
				lits: lits
			})
			continue
		}
		if toks[0] == 'd' {
			if toks.len != 5 || toks[4] != '0' {
				return error('expected "d <atom-id> <left-index> <right-index> 0"')
			}
			steps << ProofStep(DefinitionStep{
				id:    toks[1].int()
				left:  toks[2].int()
				right: toks[3].int()
			})
			continue
		}
		if toks[0] == 'e' {
			if toks.len < 4 {
				return error('expected "e <term-index> <function> <arg indexes...> 0"')
			}
			mut arg_ids := []int{}
			mut i := 3
			for i < toks.len && toks[i] != '0' {
				arg_ids << toks[i].int()
				i++
			}
			steps << ProofStep(TermStep{
				id:   toks[1].int()
				name: toks[2]
				args: arg_ids
			})
			continue
		}
		rup := parse_rup_proof(line)!
		if rup.len != 1 {
			return error('expected one RUP step per line')
		}
		steps << ProofStep(rup[0])
	}
	return steps
}

fn check_rup_step(mut clauses map[int][]int, step RupStep) !bool {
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
	return conflict || inconsistent
}

// check_proof verifies a certificate without uninterpreted-function lemmas.
pub fn check_proof(cnf [][]int, atoms []TheoryAtom, steps []ProofStep) !bool {
	return check_proof_with_eqs(cnf, atoms, []TheoryEq{}, steps)
}

// check_proof_with_eqs verifies a mixed certificate: RUP steps are checked
// against the clause database, Farkas steps against the arithmetic atoms,
// congruence steps against the equality atoms, definitions extend the atom
// table and term universe, and every lemma adds its clause to the database.
pub fn check_proof_with_eqs(cnf [][]int, atoms []TheoryAtom, eqs []TheoryEq, steps []ProofStep) !bool {
	mut clauses := map[int][]int{}
	for i, c in cnf {
		clauses[i + 1] = normalize(c)
	}
	mut table := eqs.clone()
	mut roots := []Term{}
	for q in eqs {
		roots << q.left
		roots << q.right
	}
	mut universe := term_universe(roots)
	for step in steps {
		match step {
			RupStep {
				check_rup_step(mut clauses, step)!
				if step.lits.len == 0 {
					return true
				}
			}
			FarkasStep {
				if step.id <= 0 {
					return error('invalid clause id ${step.id}')
				}
				if step.id in clauses {
					return error('clause id ${step.id} already exists')
				}
				check_farkas(atoms, step)!
				clauses[step.id] = normalize(step.lits)
			}
			CongruenceStep {
				if step.id <= 0 {
					return error('invalid clause id ${step.id}')
				}
				if step.id in clauses {
					return error('clause id ${step.id} already exists')
				}
				check_congruence(table, step)!
				clauses[step.id] = normalize(step.lits)
			}
			ArrayStep {
				if step.id <= 0 {
					return error('invalid clause id ${step.id}')
				}
				if step.id in clauses {
					return error('clause id ${step.id} already exists')
				}
				check_array_axiom(table, step)!
				clauses[step.id] = normalize(step.lits)
			}
			SharingStep {
				if step.id <= 0 {
					return error('invalid clause id ${step.id}')
				}
				if step.id in clauses {
					return error('clause id ${step.id} already exists')
				}
				check_sharing(table, atoms, step)!
				clauses[step.id] = normalize(step.lits)
			}
			DefinitionStep {
				if step.id <= 0 {
					return error('invalid atom id ${step.id}')
				}
				for q in table {
					if q.var_id == step.id {
						return error('atom ${step.id} is already defined')
					}
				}
				if var_in_cnf(cnf, step.id) {
					return error('atom ${step.id} collides with an existing variable')
				}
				if step.left < 0 || step.left >= universe.len || step.right < 0
					|| step.right >= universe.len {
					return error('definition references a term outside the universe')
				}
				table << TheoryEq{
					var_id: step.id
					left:   universe[step.left]
					right:  universe[step.right]
				}
			}
			TermStep {
				if step.id != universe.len {
					return error('term steps must append to the universe in order')
				}
				mut targs := []Term{}
				for a in step.args {
					if a < 0 || a >= universe.len {
						return error('term step references a term outside the universe')
					}
					targs << universe[a]
				}
				universe << uf_app(step.name, targs)
			}
		}
	}
	return error('proof does not derive the empty clause')
}

// --- Quantifiers -----------------------------------------------------------
//
// Quantified assertions are not encoded into CNF. The engine instantiates them
// with ground terms, and every instance is a checked proof step. Sorts are not
// tracked: a bound variable is just a name.

pub fn forall(bound string, body Term) Term {
	return Term{
		kind: .forall
		name: bound
		args: [body]
	}
}

pub fn exists(bound string, body Term) Term {
	return Term{
		kind: .exists
		name: bound
		args: [body]
	}
}

fn is_var_leaf(t Term) bool {
	return t.kind == .atom || t.kind == .int_var || t.kind == .bv_var
}

fn var_occurs(t Term, name string) bool {
	if is_var_leaf(t) && t.name == name {
		return true
	}
	for a in t.args {
		if var_occurs(a, name) {
			return true
		}
	}
	return false
}

fn rebuild_term(t Term, args []Term) Term {
	return Term{
		kind:  t.kind
		name:  t.name
		args:  args
		width: t.width
		value: t.value
		hi:    t.hi
		lo:    t.lo
		bits:  t.bits.clone()
	}
}

struct Subster {
mut:
	counter int
}

fn (mut s Subster) subst(t Term, name string, replacement Term) Term {
	match t.kind {
		.forall, .exists {
			if t.name == name {
				// shadowed
				return t
			}
			if var_occurs(replacement, t.name) {
				// alpha-rename the binder to a fresh name first
				mut fresh := '${t.name}!${s.counter}'
				s.counter++
				for var_occurs(replacement, fresh) || fresh == name {
					fresh = '${t.name}!${s.counter}'
					s.counter++
				}
				renamed := s.subst(t.args[0], t.name, int_var(fresh))
				return Term{
					kind:  t.kind
					name:  fresh
					args:  [s.subst(renamed, name, replacement)]
					width: 0
					value: 0
					hi:    0
					lo:    0
				}
			}
			return rebuild_term(t, [s.subst(t.args[0], name, replacement)])
		}
		else {
			if is_var_leaf(t) && t.name == name {
				return replacement
			}
			mut args := []Term{cap: t.args.len}
			for a in t.args {
				args << s.subst(a, name, replacement)
			}
			return rebuild_term(t, args)
		}
	}
}

// subst replaces free occurrences of `name`, avoiding capture.
pub fn subst(t Term, name string, replacement Term) Term {
	mut s := Subster{}
	return s.subst(t, name, replacement)
}

// --- Arrays ----------------------------------------------------------------
//
// Arrays are the uninterpreted functions `select` and `store` constrained by
// the standard axioms. An ArrayStep is a lemma that must be an instance of one:
//   select(store(a, i, v), i) = v
//   i != j  ->  select(store(a, i, v), j) = select(a, j)
//   store(store(a, i, v), i, w) = store(a, i, w)
// Each lemma literal is an equality atom named by var_id, and is assumed false
// when checking.

pub struct ArrayStep {
pub:
	id   int
	lits []int
}

pub fn (s ArrayStep) str() string {
	mut lits := ''
	for i, lit in s.lits {
		if i > 0 {
			lits += ' '
		}
		lits += lit.str()
	}
	return 'r ${s.id} ${lits} 0'
}

fn term_eq(a Term, b Term) bool {
	if a.kind != b.kind || a.name != b.name || a.width != b.width || a.value != b.value
		|| a.hi != b.hi || a.lo != b.lo || a.args.len != b.args.len {
		return false
	}
	for i in 0 .. a.args.len {
		if !term_eq(a.args[i], b.args[i]) {
			return false
		}
	}
	return true
}

fn is_app(t Term, name string, arity int) bool {
	return t.kind == .uf_app && t.name == name && t.args.len == arity
}

fn rw_same_pair(x Term, y Term) bool {
	if !is_app(x, 'select', 2) || !is_app(x.args[0], 'store', 3) {
		return false
	}
	st := x.args[0]
	return term_eq(x.args[1], st.args[1]) && term_eq(y, st.args[2])
}

fn rw_same(q TheoryEq) bool {
	return rw_same_pair(q.left, q.right) || rw_same_pair(q.right, q.left)
}

fn rw_diff_check(idx_eq TheoryEq, x Term, y Term) bool {
	if !is_app(x, 'select', 2) || !is_app(x.args[0], 'store', 3) || !is_app(y, 'select', 2) {
		return false
	}
	st := x.args[0]
	i := st.args[1]
	j := x.args[1]
	if !term_eq(y.args[0], st.args[0]) || !term_eq(y.args[1], j) {
		return false
	}
	return (term_eq(idx_eq.left, i) && term_eq(idx_eq.right, j))
		|| (term_eq(idx_eq.left, j) && term_eq(idx_eq.right, i))
}

fn rw_diff_index(idx_eq TheoryEq, sel_eq TheoryEq) bool {
	return rw_diff_check(idx_eq, sel_eq.left, sel_eq.right)
		|| rw_diff_check(idx_eq, sel_eq.right, sel_eq.left)
}

fn ss_same_pair(x Term, y Term) bool {
	if !is_app(x, 'store', 3) || !is_app(x.args[0], 'store', 3) || !is_app(y, 'store', 3) {
		return false
	}
	inner := x.args[0]
	return term_eq(x.args[1], inner.args[1]) && term_eq(y.args[0], inner.args[0])
		&& term_eq(y.args[1], inner.args[1]) && term_eq(y.args[2], x.args[2])
}

fn ss_same(q TheoryEq) bool {
	return ss_same_pair(q.left, q.right) || ss_same_pair(q.right, q.left)
}

// check_array_axiom accepts a lemma only if it is an instance of one of the
// array axioms above. Extra literals are allowed: they only weaken the lemma.
pub fn check_array_axiom(eqs []TheoryEq, step ArrayStep) !bool {
	mut table := map[int]TheoryEq{}
	for q in eqs {
		table[q.var_id] = q
	}
	mut positives := []TheoryEq{}
	for lit in step.lits {
		v := var_of(lit)
		if v !in table {
			return error('step ${step.id}: ${v} is not an equality atom')
		}
		if lit > 0 {
			positives << table[v]
		}
	}
	for q in positives {
		if rw_same(q) || ss_same(q) {
			return true
		}
	}
	for p1 in positives {
		for p2 in positives {
			if p1.var_id == p2.var_id {
				continue
			}
			if rw_diff_index(p1, p2) {
				return true
			}
		}
	}
	return error('step ${step.id}: not an array axiom instance')
}

// --- Extending the certificate's world --------------------------------------
//
// Theory lemmas sometimes need terms and atoms that the input never mentions
// (read-over-write with a new index, for example). The certificate may extend
// its own term universe and atom table:
//   e <term index> <function> <arg indexes...> 0
//   d <atom id> <left term index> <right term index> 0
// Both are definitional: the engine cannot assert anything, only name things.
// The atom id must be a fresh variable and the terms must already exist.

pub struct TermStep {
pub:
	id   int // must equal the current universe length
	name string
	args []int
}

pub fn (s TermStep) str() string {
	mut args := ''
	for a in s.args {
		args += ' ${a}'
	}
	return 'e ${s.id} ${s.name}${args} 0'
}

pub struct DefinitionStep {
pub:
	id    int
	left  int
	right int
}

pub fn (s DefinitionStep) str() string {
	return 'd ${s.id} ${s.left} ${s.right} 0'
}

// term_key is a full structural key, used to deduplicate the term universe.
pub fn term_key(t Term) string {
	mut args := ''
	for a in t.args {
		args += ';' + term_key(a)
	}
	mut bits := ''
	for b in t.bits {
		bits += '${b},'
	}
	return '${int(t.kind)}:${t.name}:${t.width}:${t.value}:${t.hi}:${t.lo}:${bits}${args}'
}

fn collect_term(t Term, mut out []Term, mut seen map[string]bool) {
	key := term_key(t)
	if key in seen {
		return
	}
	seen[key] = true
	out << t
	for a in t.args {
		collect_term(a, mut out, mut seen)
	}
}

// term_universe indexes every subterm of `roots` in deterministic pre-order.
// The engine and the certificate checker build the same list.
pub fn term_universe(roots []Term) []Term {
	mut out := []Term{}
	mut seen := map[string]bool{}
	for r in roots {
		collect_term(r, mut out, mut seen)
	}
	return out
}

fn var_in_cnf(cnf [][]int, v int) bool {
	for c in cnf {
		for lit in c {
			if var_of(lit) == v {
				return true
			}
		}
	}
	return false
}

// --- Sharing equality between theories -------------------------------------
//
// An equality atom and the arithmetic atoms for its difference must agree:
//   (not A or B)            when A is (l = r) and B is (+-(l - r) <= 0)
//   (not B1 or not B2 or A)  when B1 is (l - r <= 0), B2 is (r - l <= 0)
// This is the kernel-checked core of Nelson-Oppen equality sharing.

pub struct SharingStep {
pub:
	id   int
	lits []int
}

pub fn (s SharingStep) str() string {
	mut lits := ''
	for i, lit in s.lits {
		if i > 0 {
			lits += ' '
		}
		lits += lit.str()
	}
	return 's ${s.id} ${lits} 0'
}

fn atom_linear(a TheoryAtom) LinearExpr {
	mut m := map[string]int{}
	for k, v in a.coeffs {
		m[k] = v
	}
	return LinearExpr{
		coeffs:   m
		constant: a.constant
	}
}

fn linear_eq(a LinearExpr, b LinearExpr) bool {
	na := normalize_linear(a)
	nb := normalize_linear(b)
	if na.constant != nb.constant || na.coeffs.len != nb.coeffs.len {
		return false
	}
	for k, v in na.coeffs {
		if (nb.coeffs[k] or { 0 }) != v {
			return false
		}
	}
	return true
}

fn eq_diff(q TheoryEq) !LinearExpr {
	mut e := linearize(q.left)!
	lin_add(mut e, lin_neg(linearize(q.right)!))
	return normalize_linear(e)
}

fn check_sharing(eqs []TheoryEq, atoms []TheoryAtom, step SharingStep) !bool {
	mut eq_table := map[int]TheoryEq{}
	for q in eqs {
		eq_table[q.var_id] = q
	}
	mut ar_table := map[int]TheoryAtom{}
	for a in atoms {
		ar_table[a.var_id] = a
	}
	mut eq_lits := []int{}
	mut ar_lits := []int{}
	for lit in step.lits {
		v := var_of(lit)
		if v in eq_table {
			eq_lits << lit
		} else if v in ar_table {
			ar_lits << lit
		} else {
			return error('step ${step.id}: ${v} is neither an equality nor an arithmetic atom')
		}
	}
	if eq_lits.len != 1 {
		return error('step ${step.id}: expected exactly one equality literal')
	}
	eq_lit := eq_lits[0]
	diff := eq_diff(eq_table[var_of(eq_lit)])!
	if eq_lit < 0 {
		// The equality holds; an arithmetic difference atom is false.
		if ar_lits.len != 1 || ar_lits[0] < 0 {
			return error('step ${step.id}: expected one false arithmetic literal')
		}
		ar := atom_linear(ar_table[var_of(ar_lits[0])])
		if !linear_eq(ar, diff) && !linear_eq(ar, lin_neg(diff)) {
			return error('step ${step.id}: arithmetic atom is not the difference of the equality')
		}
		return true
	}
	// The equality is false; both difference atoms hold.
	if ar_lits.len != 2 || ar_lits[0] > 0 || ar_lits[1] > 0 {
		return error('step ${step.id}: expected two true arithmetic literals')
	}
	l1 := atom_linear(ar_table[var_of(ar_lits[0])])
	l2 := atom_linear(ar_table[var_of(ar_lits[1])])
	neg_diff := lin_neg(diff)
	if (linear_eq(l1, diff) && linear_eq(l2, neg_diff))
		|| (linear_eq(l2, diff) && linear_eq(l1, neg_diff)) {
		return true
	}
	return error('step ${step.id}: arithmetic atoms are not opposite differences of the equality')
}

// --- Uninterpreted functions -----------------------------------------------

// TheoryEq is an equality atom as the engine sees it: `left = right` holds
// when literal `var_id` is true.
pub struct TheoryEq {
pub:
	var_id int
	left   Term
	right  Term
}

struct EqCollector {
mut:
	eqs  []TheoryEq
	seen map[int]bool
}

fn (mut c EqCollector) collect(t Term, atom_vars map[string]int) ! {
	if t.kind == .uf_eq {
		key := uf_eq_key(t)
		if key !in atom_vars {
			return error('equality atom `${key}` is not declared')
		}
		id := atom_vars[key]
		if id !in c.seen {
			c.seen[id] = true
			c.eqs << TheoryEq{
				var_id: id
				left:   t.args[0]
				right:  t.args[1]
			}
		}
		return
	}
	for a in t.args {
		c.collect(a, atom_vars)!
	}
}

pub fn theory_eqs(assertions []Term, atom_vars map[string]int) ![]TheoryEq {
	mut c := EqCollector{
		seen: map[int]bool{}
	}
	for a in assertions {
		c.collect(a, atom_vars)!
	}
	return c.eqs
}

// CongruenceStep is a theory lemma over equality atoms: assuming every literal
// false must make congruence closure contradict an assumed disequality.
pub struct CongruenceStep {
pub:
	id   int
	lits []int
}

pub fn (s CongruenceStep) str() string {
	mut lits := ''
	for i, lit in s.lits {
		if i > 0 {
			lits += ' '
		}
		lits += lit.str()
	}
	return 'g ${s.id} ${lits} 0'
}

struct UfChecker {
mut:
	terms  []Term
	ids    map[string]int
	parent []int
}

fn (mut c UfChecker) add(t Term) int {
	key := uf_key(t)
	if key in c.ids {
		return c.ids[key]
	}
	id := c.terms.len
	c.terms << t
	c.ids[key] = id
	c.parent << id
	for a in t.args {
		c.add(a)
	}
	return id
}

fn (mut c UfChecker) find(x int) int {
	mut root := x
	for c.parent[root] != root {
		root = c.parent[root]
	}
	mut y := x
	for c.parent[y] != y {
		next := c.parent[y]
		c.parent[y] = root
		y = next
	}
	return root
}

fn (mut c UfChecker) union(a int, b int) bool {
	ra := c.find(a)
	rb := c.find(b)
	if ra == rb {
		return false
	}
	c.parent[rb] = ra
	return true
}

// check_congruence verifies a congruence lemma: every literal must name an
// equality atom, assumed equalities are merged, congruence closure is run, and
// some assumed disequality must end up between congruent terms.
pub fn check_congruence(eqs []TheoryEq, step CongruenceStep) !bool {
	mut table := map[int]TheoryEq{}
	for q in eqs {
		table[q.var_id] = q
	}
	mut c := UfChecker{
		ids: map[string]int{}
	}
	mut diseqs := []int{}
	for lit in step.lits {
		v := var_of(lit)
		if v !in table {
			return error('step ${step.id}: ${v} is not an equality atom')
		}
		q := table[v]
		li := c.add(q.left)
		ri := c.add(q.right)
		if lit > 0 {
			diseqs << v
		} else {
			c.union(li, ri)
		}
	}
	for {
		mut changed := false
		mut sigs := map[string]int{}
		snapshot := c.terms.clone()
		for i, t in snapshot {
			if t.kind != .uf_app {
				continue
			}
			mut sig := t.name + '('
			for a in t.args {
				sig += '${c.find(c.ids[uf_key(a)])},'
			}
			sig += ')'
			if sig in sigs {
				if c.union(c.find(sigs[sig]), c.find(i)) {
					changed = true
				}
			} else {
				sigs[sig] = i
			}
		}
		if !changed {
			break
		}
	}
	for v in diseqs {
		q := table[v]
		if c.find(c.ids[uf_key(q.left)]) == c.find(c.ids[uf_key(q.right)]) {
			return true
		}
	}
	return error('step ${step.id}: no assumed disequality is violated')
}
