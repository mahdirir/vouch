module sat

import vouch.kernel

const four_clauses = 'p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n'

fn parse_or_panic(text string) Cnf {
	return parse_dimacs(text) or { panic('${err}') }
}

fn test_sat_returns_model() {
	cnf := parse_or_panic('p cnf 2 2\n1 -2 0\n2 0\n')
	res := solve(cnf)
	assert res.status == .sat
	assert res.model[1] == 1
	assert res.model[2] == 1
}

fn test_unsat_proof_passes_kernel() {
	cnf := parse_or_panic(four_clauses)
	res := solve(cnf)
	assert res.status == .unsat
	assert res.proof.len > 0
	ok := kernel.check(cnf.clauses, res.proof) or { panic('kernel rejected solver proof: ${err}') }
	assert ok
}

fn test_truncated_proof_is_rejected() {
	cnf := parse_or_panic(four_clauses)
	res := solve(cnf)
	assert res.proof.len > 0
	last := res.proof.len - 1
	truncated := res.proof[..last]
	assert (kernel.check(cnf.clauses, truncated) or { false }) == false
}

fn test_tampered_step_is_rejected() {
	cnf := parse_or_panic(four_clauses)
	res := solve(cnf)
	assert res.proof.len > 0
	first := res.proof[0]
	tampered := kernel.ProofStep{
		id:    first.id
		lits:  first.lits
		left:  first.left
		right: first.right
		pivot: 1000
	}
	mut bad := res.proof.clone()
	bad[0] = tampered
	assert (kernel.check(cnf.clauses, bad) or { false }) == false
}

fn test_proof_round_trip() {
	steps := kernel.parse_proof('derive 3 1 -2 0 from 1 2 on 1\n') or { panic('${err}') }
	assert steps.len == 1
	assert steps[0].id == 3
	assert steps[0].lits == [1, -2]
	again := kernel.parse_proof(kernel.format_steps(steps)) or { panic('${err}') }
	assert again.len == 1
	assert again[0].pivot == 1
}
