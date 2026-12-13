module smt

import vouch.kernel

fn check_unsat(text string) {
	out := solve(text) or { panic('${text}\n${err}') }
	if out.status != .unsat {
		panic('expected unsat, got ${out.status} for:\n${text}')
	}
	ok := check_proof(text, kernel.format_proof(out.proof)) or { panic('${err}') }
	assert ok
}

fn test_arith_unsat_bounds() {
	check_unsat('(declare-const x Int)
(assert (<= x 3))
(assert (>= x 4))
')
}

fn test_arith_unsat_constant() {
	check_unsat('(assert (< 5 3))
')
}

fn test_arith_unsat_difference() {
	check_unsat('(declare-const x Int)
(declare-const y Int)
(assert (<= (- x y) 3))
(assert (<= (- y x) -5))
')
}

fn test_arith_sat_model() {
	out := solve('(declare-const x Int)
(assert (<= x 3))
(assert (>= x 1))
') or {
		panic('${err}')
	}
	assert out.status == .sat
	assert out.ints['x'] >= 1 && out.ints['x'] <= 3
}

fn test_arith_sat_equality() {
	out := solve('(declare-const x Int)
(assert (= x 5))
') or {
		panic('${err}')
	}
	assert out.status == .sat
	assert out.ints['x'] == 5
}

fn test_arith_nonlinear_is_rejected() {
	// Multiplication of two unknowns is outside the supported theory slice.
	solve('(declare-const x Int)
(declare-const y Int)
(assert (<= (* x y) 10))
') or {
		assert '${err}'.len > 0
		return
	}
	assert false
}

fn test_uf_unsat_transitivity() {
	check_unsat('(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(assert (= a b))
(assert (= b c))
(assert (distinct a c))
')
}

fn test_uf_congruence_unsat() {
	check_unsat('(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(declare-const b U)
(assert (= a b))
(assert (distinct (f a) (f b)))
')
}

fn test_uf_sat() {
	out := solve('(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(assert (= a b))
') or {
		panic('${err}')
	}
	assert out.status == .sat
}

fn test_general_lia_unsat() {
	check_unsat('(declare-const x Int)
(assert (<= (* 2 x) 3))
(assert (>= x 2))
')
}

fn test_general_lia_two_vars_unsat() {
	check_unsat('(declare-const x Int)
(declare-const y Int)
(assert (<= (+ x y) 2))
(assert (>= x 1))
(assert (>= y 2))
')
}

fn test_general_lia_sat_model() {
	out := solve('(declare-const x Int)
(assert (<= (* 2 x) 10))
(assert (>= x 3))
') or {
		panic('${err}')
	}
	assert out.status == .sat
	assert out.ints['x'] >= 3 && out.ints['x'] <= 5
}

fn test_multiple_queries() {
	outs := solve_all('(declare-const p Bool)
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
	assert outs.len == 3
	assert outs[0].status == .sat
	assert outs[1].status == .unsat
	assert outs[2].status == .sat
}

fn test_arrays_read_over_write() {
	check_unsat('(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const v Int)
(assert (not (= (select (store a i v) i) v)))
')
	// Int indices: sharing links the array's (i = j) atom to arithmetic.
	check_unsat('(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(declare-const v Int)
(assert (not (= i j)))
(assert (not (= (select (store a i v) j) (select a j))))
')
	check_unsat('(declare-sort U 0)
(declare-const a (Array U Int))
(declare-const i U)
(declare-const j U)
(declare-const v Int)
(assert (not (= i j)))
(assert (not (= (select (store a i v) j) (select a j))))
')
}

fn test_arrays_sat() {
	out := solve('(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const v Int)
(assert (= (select (store a i v) i) v))
') or {
		panic('${err}')
	}
	assert out.status == .sat
}

fn test_int_ite_solve() {
	out := solve('(declare-const p Bool)
(assert (= (ite p 1 2) 2))
') or {
		panic('${err}')
	}
	assert out.status == .sat
	check_unsat('(declare-const p Bool)
(assert (= (ite p 1 2) 3))
')
	check_unsat('(declare-const p Bool)
(assert (> (+ 1 (ite p 3 5)) 6))
')
}

fn test_arith_incomplete_is_unknown() {
	// 2x = 1 has no integer solution; Fourier-Motzkin only sees the rationals,
	// so the honest answer is unknown, not sat or unsat.
	out := solve('(declare-const x Int)
(assert (= (* 2 x) 1))
') or {
		panic('${err}')
	}
	assert out.status == .unknown
}

fn test_real_strict_unsat() {
	check_unsat('(declare-const x Real)
(assert (< x 3))
(assert (>= x 3))
')
}

fn test_real_nonstrict_sat() {
	out := solve('(declare-const x Real)
(assert (<= x 3))
(assert (>= x 3))
') or {
		panic('${err}')
	}
	assert out.status == .sat
}

fn test_real_strict_sat() {
	out := solve('(declare-const x Real)
(assert (< x 3))
(assert (> x 0))
') or {
		panic('${err}')
	}
	assert out.status == .sat
}

fn test_real_decimal_unsat() {
	check_unsat('(declare-const x Real)
(assert (< x 3.5))
(assert (>= x 4))
')
}

fn test_real_decimal_sat() {
	out := solve('(declare-const x Real)
(assert (< x 3.5))
(assert (> x 0))
') or {
		panic('${err}')
	}
	assert out.status == .sat
}

fn test_real_rational_model() {
	// 2x = 1 has no integer solution; the witness is x = 1/2.
	out := solve('(declare-const x Real)
(assert (= (* 2 x) 1))
') or {
		panic('${err}')
	}
	assert out.status == .sat
	assert out.scale == 2
	assert out.ints['x'] == 1
	assert out.model_str() == '(x 1/2)'
}

fn test_arrays_new_terms_are_created() {
	// select(a, j) never appears in the input; the engine must create it to
	// derive the contradiction.
	check_unsat('(declare-sort U 0)
(declare-sort W 0)
(declare-const a (Array U W))
(declare-const i U)
(declare-const j U)
(declare-const v1 W)
(declare-const v2 W)
(assert (not (= i j)))
(assert (= (select (store a i v1) j) v1))
(assert (= (select (store a i v2) j) v2))
(assert (not (= v1 v2)))
')
}
