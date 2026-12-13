module smt

import vouch.frontend
import vouch.kernel
import vouch.sat

// SmtOutcome is the result of solving one query.
pub struct SmtOutcome {
pub:
	status sat.Status
	model  []int
	proof  []kernel.ProofStep
	decls  []frontend.Decl
	vars   map[string]int
	ints   map[string]int
	scale  int = 1 // integer model values are ints[name] / scale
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
			.int_sort, .real_sort {
				if d.name in o.ints {
					val := o.ints[d.name]
					if o.scale == 1 {
						out += '(${d.name} ${val}) '
					} else {
						g := gcd_abs(val, o.scale)
						out += '(${d.name} ${val / g}/${o.scale / g}) '
					}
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

// solve_query encodes one assertion set through the kernel and solves it.
// Boolean models that are inconsistent with the theories get lemmas the
// kernel checks; array axioms are instantiated until a fixpoint; an
// undecidable or incomplete state yields unknown, never a wrong sat.
fn solve_query(assertions []kernel.Term, vars map[string]int, decls []frontend.Decl) !SmtOutcome {
	clauses := kernel.encode(assertions, vars)!
	atoms := kernel.theory_atoms(assertions, vars)!
	eqs := kernel.theory_eqs(assertions, vars)!
	mut astate := new_array_state(eqs, clauses, sat.max_var(clauses) + 1)
	for {
		res := sat.solve(sat.Cnf{
			num_vars: sat.max_var(astate.clauses)
			clauses:  astate.clauses.clone()
		})
		match res.status {
			.unsat {
				for s in res.proof {
					astate.steps << kernel.ProofStep(s)
				}
				return SmtOutcome{
					status: .unsat
					model:  []int{}
					proof:  astate.steps.clone()
					decls:  decls
					vars:   vars
					ints:   map[string]int{}
				}
			}
			.sat {
				tres := check_theory(atoms, astate.table, res.model)
				match tres.status {
					.conflict {
						id := astate.clauses.len + 1
						astate.clauses << tres.lits.clone()
						if tres.coeffs.len == 0 {
							// congruence conflict
							astate.steps << kernel.ProofStep(kernel.CongruenceStep{
								id:   id
								lits: tres.lits
							})
						} else {
							astate.steps << kernel.ProofStep(kernel.FarkasStep{
								id:     id
								lits:   tres.lits
								coeffs: tres.coeffs
							})
						}
					}
					.ok {
						progress := instantiate_arrays(mut astate, atoms)!
						if progress {
							continue
						}
						if instantiate_sharing(mut astate, atoms) {
							continue
						}
						if !complete_arrays(astate) {
							return unknown_outcome(decls, vars)
						}
						return SmtOutcome{
							status: .sat
							model:  res.model
							proof:  []kernel.ProofStep{}
							decls:  decls
							vars:   vars
							ints:   tres.ints
							scale:  tres.scale
						}
					}
					.undecided {
						return unknown_outcome(decls, vars)
					}
				}
			}
			.unknown {
				return unknown_outcome(decls, vars)
			}
		}
	}
	return unknown_outcome(decls, vars)
}

// solve solves the first query of the script.
pub fn solve(text string) !SmtOutcome {
	all := solve_all(text)!
	return all[0]
}

// solve_all solves every query of the script, one per check-sat.
pub fn solve_all(text string) ![]SmtOutcome {
	script := frontend.parse_script(text)!
	vars := script.atom_vars()!
	mut outcomes := []SmtOutcome{cap: script.queries.len}
	for assertions in script.queries {
		outcomes << solve_query(assertions, vars, script.decls)!
	}
	return outcomes
}

// check_proof re-encodes the script and checks a mixed RUP + theory proof.
// It requires exactly one query, since one proof belongs to one encoding.
pub fn check_proof(text string, proof_text string) !bool {
	script := frontend.parse_script(text)!
	if script.queries.len != 1 {
		return error('proof checking needs exactly one check-sat')
	}
	vars := script.atom_vars()!
	assertions := script.queries[0]
	clauses := kernel.encode(assertions, vars)!
	atoms := kernel.theory_atoms(assertions, vars)!
	eqs := kernel.theory_eqs(assertions, vars)!
	steps := kernel.parse_proof(proof_text)!
	return kernel.check_proof_with_eqs(clauses, atoms, eqs, steps)
}

fn gcd_abs(a int, b int) int {
	mut x := if a < 0 { -a } else { a }
	mut y := if b < 0 { -b } else { b }
	for y != 0 {
		t := x % y
		x = y
		y = t
	}
	return if x == 0 { 1 } else { x }
}
