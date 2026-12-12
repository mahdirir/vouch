module sat

import vouch.kernel

fn test_sat_returns_model() {
	cnf := parse_dimacs('p cnf 2 2\n1 -2 0\n2 0\n') or { panic('${err}') }
	res := solve(cnf)
	assert res.status == .sat
	assert res.model[1] == 1
	assert res.model[2] == 1
}

fn test_unsat_proof_passes_kernel() {
	cnf := parse_dimacs('p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n') or { panic('${err}') }
	res := solve(cnf)
	assert res.status == .unsat
	assert res.proof.len > 0
	ok := kernel.check_rup(cnf.clauses, res.proof) or {
		panic('kernel rejected solver proof: ${err}')
	}
	assert ok
}

fn test_unsat_needs_learning() {
	// Pigeonhole: 3 pigeons, 2 holes. No unit clauses, so a conflict-driven
	// search is required.
	cnf := parse_dimacs('p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
') or { panic('${err}') }
	res := solve(cnf)
	assert res.status == .unsat
	ok := kernel.check_rup(cnf.clauses, res.proof) or {
		panic('kernel rejected solver proof: ${err}')
	}
	assert ok
}

fn test_truncated_proof_is_rejected() {
	cnf := parse_dimacs('p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n') or { panic('${err}') }
	res := solve(cnf)
	assert res.proof.len > 0
	last := res.proof.len - 1
	truncated := res.proof[..last]
	assert (kernel.check_rup(cnf.clauses, truncated) or { false }) == false
}

fn test_rup_round_trip() {
	step := kernel.RupStep{
		id:    5
		lits:  [1, -2]
		hints: [1, 2, 3]
	}
	parsed := kernel.parse_rup_proof(kernel.format_rup_steps([step])) or { panic('${err}') }
	assert parsed.len == 1
	assert parsed[0].id == 5
	assert parsed[0].lits == [1, -2]
	assert parsed[0].hints == [1, 2, 3]
}
