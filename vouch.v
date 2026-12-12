module vouch

import vouch.kernel
import vouch.sat
import vouch.smt

// solve_smt parses an SMT-LIB2 script, encodes it through the kernel and solves it.
pub fn solve_smt(text string) !smt.SmtOutcome {
	return smt.solve(text)
}

// solve_smt_all solves every query in the script, one per check-sat.
pub fn solve_smt_all(text string) ![]smt.SmtOutcome {
	return smt.solve_all(text)
}

// check_smt_proof re-encodes the script and checks a mixed RUP + Farkas proof.
pub fn check_smt_proof(text string, proof_text string) !bool {
	return smt.check_proof(text, proof_text)
}

// solve_cnf solves a DIMACS CNF file.
pub fn solve_cnf(text string) !sat.SolveResult {
	cnf := sat.parse_dimacs(text)!
	return sat.solve(cnf)
}

// check_cnf_proof checks a RUP proof against a DIMACS CNF file.
pub fn check_cnf_proof(cnf_text string, proof_text string) !bool {
	cnf := sat.parse_dimacs(cnf_text)!
	steps := kernel.parse_rup_proof(proof_text)!
	return kernel.check_rup(cnf.clauses, steps)
}
