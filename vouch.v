module vouch

import vouch.frontend
import vouch.kernel
import vouch.sat

// SmtOutcome is the result of solving an SMT-LIB2 script.
pub struct SmtOutcome {
pub:
	status sat.Status
	model  []int
	proof  []kernel.RupStep
	decls  []frontend.Decl
	vars   map[string]int
}

// model_str renders a satisfying assignment in SMT-LIB style.
pub fn (o SmtOutcome) model_str() string {
	mut out := ''
	for d in o.decls {
		if d.width == 0 {
			val := if o.model[o.vars[d.name]] == 1 { 'true' } else { 'false' }
			out += '(${d.name} ${val}) '
		} else {
			mut bits := ''
			for k in 0 .. d.width {
				i := d.width - 1 - k
				bits += if o.model[o.vars['${d.name}#${i}']] == 1 { '1' } else { '0' }
			}
			out += '(${d.name} #b${bits}) '
		}
	}
	return out.trim_space()
}

// solve_smt parses an SMT-LIB2 script, encodes it through the kernel and solves it.
pub fn solve_smt(text string) !SmtOutcome {
	script := frontend.parse_script(text)!
	vars := script.atom_vars()
	clauses := kernel.encode(script.assertions, vars)!
	res := sat.solve(sat.Cnf{
		num_vars: sat.max_var(clauses)
		clauses:  clauses
	})
	return SmtOutcome{
		status: res.status
		model:  res.model
		proof:  res.proof
		decls:  script.decls
		vars:   vars
	}
}

// check_smt_proof re-encodes the script and checks a RUP proof against it.
pub fn check_smt_proof(text string, proof_text string) !bool {
	script := frontend.parse_script(text)!
	vars := script.atom_vars()
	clauses := kernel.encode(script.assertions, vars)!
	steps := kernel.parse_rup_proof(proof_text)!
	return kernel.check_rup(clauses, steps)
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
