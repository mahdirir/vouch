module smt

import vouch.frontend
import vouch.kernel
import vouch.sat

// SmtOutcome is the result of solving an SMT-LIB2 script.
pub struct SmtOutcome {
pub:
	status sat.Status
	model  []int
	proof  []kernel.ProofStep
	decls  []frontend.Decl
	vars   map[string]int
	ints   map[string]int
}

// model_str renders a satisfying assignment in SMT-LIB style.
pub fn (o SmtOutcome) model_str() string {
	mut out := ''
	for d in o.decls {
		match d.kind {
			.bool_sort {
				val := if o.model[o.vars[kernel.bool_atom_key(d.name)]] == 1 {
					'true'
				} else {
					'false'
				}
				out += '(${d.name} ${val}) '
			}
			.bv_sort {
				mut bits := ''
				for k in 0 .. d.width {
					i := d.width - 1 - k
					bits += if o.model[o.vars['${d.name}#${i}']] == 1 { '1' } else { '0' }
				}
				out += '(${d.name} #b${bits}) '
			}
			.int_sort {
				if d.name in o.ints {
					out += '(${d.name} ${o.ints[d.name]}) '
				}
			}
			.uf_sort {
				// uninterpreted values have no printable model yet
			}
		}
	}
	return out.trim_space()
}

fn unknown_outcome(decls []frontend.Decl, vars map[string]int) SmtOutcome {
	return SmtOutcome{
		status: .unknown
		model:  []int{}
		proof:  []kernel.ProofStep{}
		decls:  decls
		vars:   vars
		ints:   map[string]int{}
	}
}

// solve parses an SMT-LIB2 script, encodes it through the kernel and solves
// it. Boolean models that are inconsistent with the arithmetic theory get a
// Farkas lemma that the kernel checks; an undecidable theory check yields
// unknown.
pub fn solve(text string) !SmtOutcome {
	script := frontend.parse_script(text)!
	vars := script.atom_vars()!
	clauses := kernel.encode(script.assertions, vars)!
	atoms := kernel.theory_atoms(script.assertions, vars)!
	eqs := kernel.theory_eqs(script.assertions, vars)!
	mut cnf := clauses.clone()
	mut steps := []kernel.ProofStep{}
	for {
		res := sat.solve(sat.Cnf{
			num_vars: sat.max_var(cnf)
			clauses:  cnf
		})
		match res.status {
			.unsat {
				for s in res.proof {
					steps << kernel.ProofStep(s)
				}
				return SmtOutcome{
					status: .unsat
					model:  []int{}
					proof:  steps
					decls:  script.decls
					vars:   vars
					ints:   map[string]int{}
				}
			}
			.sat {
				tres := check_theory(atoms, eqs, res.model)
				match tres.status {
					.conflict {
						id := cnf.len + 1
						cnf << tres.lits
						if tres.coeffs.len == 0 {
							// congruence conflict
							steps << kernel.ProofStep(kernel.CongruenceStep{
								id:   id
								lits: tres.lits
							})
						} else {
							steps << kernel.ProofStep(kernel.FarkasStep{
								id:     id
								lits:   tres.lits
								coeffs: tres.coeffs
							})
						}
					}
					.ok {
						return SmtOutcome{
							status: .sat
							model:  res.model
							proof:  []kernel.ProofStep{}
							decls:  script.decls
							vars:   vars
							ints:   tres.ints
						}
					}
					.undecided {
						return unknown_outcome(script.decls, vars)
					}
				}
			}
			.unknown {
				return unknown_outcome(script.decls, vars)
			}
		}
	}
	return unknown_outcome(script.decls, vars)
}

// check_proof re-encodes the script and checks a mixed RUP + Farkas proof.
pub fn check_proof(text string, proof_text string) !bool {
	script := frontend.parse_script(text)!
	vars := script.atom_vars()!
	clauses := kernel.encode(script.assertions, vars)!
	atoms := kernel.theory_atoms(script.assertions, vars)!
	eqs := kernel.theory_eqs(script.assertions, vars)!
	steps := kernel.parse_proof(proof_text)!
	return kernel.check_proof_with_eqs(clauses, atoms, eqs, steps)
}
