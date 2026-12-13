module frontend

import vouch.kernel
import vouch.sat

fn test_parse_propositional_script() {
	text := '(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (and p (not q)))
(check-sat)
'
	script := parse_script(text) or { panic('${err}') }
	assert script.decls.len == 2
	assert script.decls[0].name == 'p'
	assert script.decls[1].name == 'q'
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .conj
}

fn test_parse_uf_script() {
	script := parse_script('(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(assert (= (f a) a))
') or {
		panic('${err}')
	}
	assert script.decls.len == 2
	assert script.decls[0].kind == .uf_sort
	assert script.decls[0].arity == 1
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .uf_eq
	vars := script.atom_vars() or { panic('${err}') }
	mut eq_atoms := 0
	for key in vars.keys() {
		if key.starts_with('u;') {
			eq_atoms++
		}
	}
	assert eq_atoms == 1
}

fn test_parse_int_script() {
	script := parse_script('(declare-const x Int)
(declare-const y Int)
(assert (<= (+ x 2) y))
(assert (= x y))
') or {
		panic('${err}')
	}
	assert script.decls.len == 2
	assert script.decls[0].kind == .int_sort
	assert script.assertions.len == 2
	assert script.assertions[0].kind == .int_le
	assert script.assertions[1].kind == .conj
	vars := script.atom_vars() or { panic('${err}') }
	mut arith := 0
	for key in vars.keys() {
		if key.starts_with('i;') {
			arith++
		}
	}
	// (<= (+ x 2) y) is one atom; (= x y) is two inequalities, one shared.
	assert arith == 3
}

fn test_encoding_is_checked() {
	script := parse_script('(declare-const p Bool)\n(assert (and p (not p)))\n') or {
		panic('${err}')
	}
	vars := script.atom_vars() or { panic('${err}') }
	cnf := kernel.encode(script.assertions, vars) or { panic('${err}') }
	ok := kernel.check_encoding(script.assertions, vars, cnf) or { panic('${err}') }
	assert ok
	mut tampered := cnf.clone()
	tampered[0] = [1, 2, 3]
	assert (kernel.check_encoding(script.assertions, vars, tampered) or { false }) == false
}

fn test_unsat_smt_roundtrip() {
	script := parse_script('(declare-const p Bool)\n(assert (and p (not p)))\n') or {
		panic('${err}')
	}
	vars := script.atom_vars() or { panic('${err}') }
	cnf := kernel.encode(script.assertions, vars) or { panic('${err}') }
	res := sat.solve(sat.Cnf{
		num_vars: sat.max_var(cnf)
		clauses:  cnf
	})
	assert res.status == .unsat
	ok := kernel.check_rup(cnf, res.proof) or { panic('${err}') }
	assert ok
}

fn test_sat_smt() {
	script := parse_script('(declare-const p Bool)\n(declare-const q Bool)\n(assert (or p q))\n') or {
		panic('${err}')
	}
	vars := script.atom_vars() or { panic('${err}') }
	cnf := kernel.encode(script.assertions, vars) or { panic('${err}') }
	res := sat.solve(sat.Cnf{
		num_vars: sat.max_var(cnf)
		clauses:  cnf
	})
	assert res.status == .sat
}

fn solve_and_check(text string) sat.SolveResult {
	script := parse_script(text) or { panic('${text}\n${err}') }
	vars := script.atom_vars() or { panic('${err}') }
	cnf := kernel.encode(script.assertions, vars) or { panic('${text}\n${err}') }
	res := sat.solve(sat.Cnf{
		num_vars: sat.max_var(cnf)
		clauses:  cnf
	})
	if res.status == .unsat {
		ok := kernel.check_rup(cnf, res.proof) or { panic('unsat proof rejected: ${err}') }
		assert ok
	}
	return res
}

fn test_bv_constants() {
	assert solve_and_check('(assert (= (bvadd #b0001 #b0010) #b0011))').status == .sat
	assert solve_and_check('(assert (not (= (bvadd #b0001 #b0010) #b0011)))').status == .unsat
	assert solve_and_check('(assert (= #xf #b1111))').status == .sat
	assert solve_and_check('(assert (not (= #xf #b1111)))').status == .unsat
	assert solve_and_check('(assert (= (bvadd (_ bv1 4) (_ bv2 4)) (_ bv3 4)))').status == .sat
	assert solve_and_check('(assert (= (bvsub #b0100 #b0001) #b0011))').status == .sat
	assert solve_and_check('(assert (= (bvneg #b0011) #b1101))').status == .sat
}

fn test_bv_symbolic_identities() {
	assert solve_and_check('(declare-const x (_ BitVec 3))
(declare-const y (_ BitVec 3))
(assert (not (= (bvadd x y) (bvadd y x))))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvadd x #b000) x)))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 4))
(assert (not (= (concat ((_ extract 3 2) x) ((_ extract 1 0) x)) x)))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (bvule x x)))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (bvult x #b000))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvsub x x) #b000)))
').status == .unsat
}

fn test_bv_ite() {
	assert solve_and_check('(assert (= (ite true #b01 #b10) #b01))').status == .sat
	assert solve_and_check('(assert (not (= (ite true #b01 #b10) #b10)))').status == .sat
	assert solve_and_check('(assert (not (= (ite true #b01 #b10) #b01)))').status == .unsat
}

fn test_bv_mul() {
	assert solve_and_check('(assert (= (bvmul #b0011 #b0010) #b0110))').status == .sat
	assert solve_and_check('(assert (not (= (bvmul #b0011 #b0010) #b0110)))').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvmul x #b001) x)))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvmul x #b000) #b000)))
').status == .unsat
}

fn test_int_ite_expands() {
	// the integer ite is expanded into a case split before encoding
	script := parse_script('(declare-const p Bool)
(assert (= (ite p 1 2) 2))
') or {
		panic('${err}')
	}
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .conj
	vars := script.atom_vars() or { panic('${err}') }
	_ := kernel.encode(script.assertions, vars) or { panic('${err}') }
}

fn test_bv_shifts() {
	assert solve_and_check('(assert (= (bvshl #b0011 #b0001) #b0110))').status == .sat
	assert solve_and_check('(assert (not (= (bvshl #b0011 #b0001) #b0110)))').status == .unsat
	assert solve_and_check('(assert (= (bvlshr #b1000 #b0001) #b0100))').status == .sat
	assert solve_and_check('(assert (= (bvashr #b1000 #b0001) #b1100))').status == .sat
	assert solve_and_check('(assert (= (bvashr #b0100 #b0001) #b0010))').status == .sat
	assert solve_and_check('(assert (not (= (bvashr #b1000 #b0001) #b1100)))').status == .unsat
}

fn test_bv_variable_rotate() {
	assert solve_and_check('(assert (= (bvrotl #b1001 #b0001) #b0011))').status == .sat
	assert solve_and_check('(assert (= (bvrotr #b1001 #b0001) #b1100))').status == .sat
	assert solve_and_check('(assert (not (= (bvrotl #b1001 #b0001) #b0011)))').status == .unsat
	// rotating by the width is the identity
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvrotl x #b011) x)))
').status == .unsat
}

fn test_wide_bv_constants() {
	// 68-bit constants go through the explicit bit list.
	assert solve_and_check('(assert (= ((_ zero_extend 64) #x1) #x00000000000000001))').status == .sat
	assert solve_and_check('(assert (not (= ((_ zero_extend 64) #x1) #x00000000000000001)))').status == .unsat
	// zero extension keeps the low digits and moves the high ones
	assert solve_and_check('(assert (= ((_ zero_extend 4) #xF) #x0F))').status == .sat
	assert solve_and_check('(assert (= ((_ zero_extend 4) #xF) #xF0))').status == .unsat
	assert solve_and_check('(assert (= (bvadd #x00000000000000001 #x00000000000000001) #x00000000000000002))').status == .sat
	assert solve_and_check('(assert (not (= #xfffffffffffffffff #xFFFFFFFFFFFFFFFFF)))').status == .unsat
}

fn test_bv_signed_compare() {
	assert solve_and_check('(assert (bvslt #b1000 #b0000))').status == .sat
	assert solve_and_check('(assert (not (bvslt #b1000 #b0000)))').status == .unsat
	assert solve_and_check('(assert (bvsle #b0000 #b0000))').status == .sat
	assert solve_and_check('(assert (not (bvsle #b0000 #b0000)))').status == .unsat
}

fn test_bv_indexed_ops() {
	assert solve_and_check('(assert (= ((_ zero_extend 2) #b10) #b0010))').status == .sat
	assert solve_and_check('(assert (= ((_ sign_extend 2) #b10) #b1110))').status == .sat
	assert solve_and_check('(assert (= ((_ repeat 2) #b10) #b1010))').status == .sat
	assert solve_and_check('(assert (= ((_ rotate_left 1) #b1001) #b0011))').status == .sat
	assert solve_and_check('(assert (= ((_ rotate_right 1) #b1001) #b1100))').status == .sat
	assert solve_and_check('(assert (not (= ((_ rotate_left 1) #b1001) #b0011)))').status == .unsat
}

fn test_bv_udiv_urem() {
	assert solve_and_check('(assert (= (bvudiv #b0110 #b0010) #b0011))').status == .sat
	assert solve_and_check('(assert (not (= (bvudiv #b0110 #b0010) #b0011)))').status == .unsat
	assert solve_and_check('(assert (= (bvurem #b0111 #b0010) #b0001))').status == .sat
	assert solve_and_check('(assert (not (= (bvurem #b0111 #b0010) #b0001)))').status == .unsat
	// SMT-LIB division by zero: quotient all ones, remainder the dividend.
	assert solve_and_check('(assert (= (bvudiv #b0101 #b0000) #b1111))').status == .sat
	assert solve_and_check('(assert (= (bvurem #b0101 #b0000) #b0101))').status == .sat
}

fn test_bv_udiv_symbolic() {
	// x / x is all ones at x = 0 (division-by-zero rule) and one otherwise;
	// x % x is zero.
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvudiv x x) (ite (= x #b000) #b111 #b001))))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvurem x x) #b000)))
').status == .unsat
}

fn test_bv_signed_div() {
	assert solve_and_check('(assert (= (bvsdiv #b1010 #b0010) #b1101))').status == .sat
	assert solve_and_check('(assert (not (= (bvsdiv #b1010 #b0010) #b1101)))').status == .unsat
	assert solve_and_check('(assert (= (bvsrem #b1001 #b0010) #b1111))').status == .sat
	assert solve_and_check('(assert (= (bvsmod #b1001 #b0010) #b0001))').status == .sat
	// Edge cases from the SMT-LIB definitions.
	assert solve_and_check('(assert (= (bvsdiv #b1001 #b0000) #b0001))').status == .sat
	assert solve_and_check('(assert (= (bvsrem #b1001 #b0000) #b1001))').status == .sat
	assert solve_and_check('(assert (= (bvsmod #b1001 #b0000) #b1001))').status == .sat
}

fn test_bv_signed_div_symbolic() {
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvsdiv x #b001) x)))
').status == .unsat
	assert solve_and_check('(declare-const x (_ BitVec 3))
(assert (not (= (bvsrem x #b001) #b000)))
').status == .unsat
}

fn test_parse_let_and_define_fun() {
	script := parse_script('(declare-const p Bool)
(define-fun both ((a Bool) (b Bool)) Bool (and a b))
(assert (let ((x p)) (both x (not p))))
') or {
		panic('${err}')
	}
	assert script.assertions.len == 1
	// (both p (not p)) unfolds to (and p (not p))
	assert script.assertions[0].kind == .conj
	assert script.assertions[0].args.len == 2
}

fn test_parse_distinct_and_xor() {
	script := parse_script('(declare-const p Bool)
(declare-const q Bool)
(assert (distinct p q))
(assert (xor p q))
') or {
		panic('${err}')
	}
	assert script.assertions.len == 2
	// distinct over booleans is a conjunction of negated equalities
	assert script.assertions[0].kind == .conj
	// xor p q is (not (= p q))
	assert script.assertions[1].kind == .neg
}

fn test_parse_nary_implies() {
	script := parse_script('(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (=> p q r))
') or {
		panic('${err}')
	}
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .implies
}

fn test_solve_with_let_is_unsat() {
	res := solve_and_check('(declare-const p Bool)
(assert (let ((x p)) (and x (not x))))
')
	assert res.status == .unsat
}

fn test_nary_equality() {
	script := parse_script('(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (= p q r))
') or {
		panic('${err}')
	}
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .conj
	assert script.assertions[0].args.len == 2
}

fn test_annotations_are_ignored() {
	script := parse_script('(declare-const p Bool)
(assert (! p :named a1))
(check-sat)
(get-model)
') or {
		panic('${err}')
	}
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .atom
}

fn test_quoted_symbols() {
	script := parse_script('(declare-const |p q| Bool)
(assert |p q|)
') or {
		panic('${err}')
	}
	assert script.decls.len == 1
	assert script.decls[0].name == 'p q'
	assert script.assertions[0].name == 'p q'
}

fn test_push_pop_queries() {
	script := parse_script('(declare-const p Bool)
(assert p)
(check-sat)
(push 1)
(assert (not p))
(check-sat)
(pop 1)
(check-sat)
') or {
		panic('${err}')
	}
	assert script.queries.len == 3
	assert script.queries[0].len == 1
	assert script.queries[1].len == 2
	assert script.queries[2].len == 1
}
