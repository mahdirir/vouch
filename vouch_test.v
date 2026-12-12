module vouch

import vouch.kernel

fn test_solve_smt_unsat() {
	out := solve_smt('(declare-const p Bool)\n(assert (and p (not p)))\n') or {
		panic('${err}')
	}
	assert out.status == .unsat
	assert out.proof.len > 0
}

fn test_solve_smt_sat_model() {
	out := solve_smt('(declare-const p Bool)\n(assert p)\n') or { panic('${err}') }
	assert out.status == .sat
	assert out.model_str() == '(p true)'
}

fn test_solve_smt_bv_model() {
	out := solve_smt('(declare-const x (_ BitVec 2))\n(assert (= x #b01))\n') or {
		panic('${err}')
	}
	assert out.status == .sat
	assert out.model_str() == '(x #b01)'
}

fn test_check_smt_proof_roundtrip() {
	text := '(declare-const p Bool)\n(assert (and p (not p)))\n'
	out := solve_smt(text) or { panic('${err}') }
	proof := kernel.format_rup_steps(out.proof)
	ok := check_smt_proof(text, proof) or { panic('${err}') }
	assert ok
}

fn test_check_smt_proof_rejects_truncation() {
	text := '(declare-const p Bool)\n(assert (and p (not p)))\n'
	out := solve_smt(text) or { panic('${err}') }
	last := out.proof.len - 1
	proof := kernel.format_rup_steps(out.proof[..last])
	ok := check_smt_proof(text, proof) or { false }
	assert !ok
}

fn test_check_cnf_proof() {
	text := 'p cnf 1 2\n1 0\n-1 0\n'
	res := solve_cnf(text) or { panic('${err}') }
	assert res.status == .unsat
	proof := kernel.format_rup_steps(res.proof)
	ok := check_cnf_proof(text, proof) or { panic('${err}') }
	assert ok
}
