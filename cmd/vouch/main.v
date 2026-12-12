module main

import os
import vouch.kernel
import vouch.sat
import vouch.smt

const usage = 'usage:\n  vouch solve <file.cnf|file.smt2>\n  vouch check <file.cnf|file.smt2> <file.proof>\n  vouch version'

fn main() {
	args := os.args
	if args.len < 2 {
		eprintln(usage)
		exit(1)
	}
	match args[1] {
		'solve' { solve(args) }
		'check' { check(args) }
		'version' { println('vouch 0.0.1') }
		else {
			eprintln(usage)
			exit(1)
		}
	}
}

fn is_smt2(path string) bool {
	return path.ends_with('.smt2') || path.ends_with('.smt')
}

fn solve(args []string) {
	if args.len != 3 {
		eprintln(usage)
		exit(1)
	}
	text := os.read_file(args[2]) or {
		eprintln('error: cannot read ${args[2]}: ${err}')
		exit(1)
	}
	if is_smt2(args[2]) {
		outcomes := smt.solve_all(text) or {
			eprintln('error: ${err}')
			exit(1)
		}
		for out in outcomes {
			match out.status {
				.sat {
					println('sat')
					println('(model ${out.model_str()})')
				}
				.unsat {
					println('unsat')
					eprint(kernel.format_proof(out.proof))
				}
				.unknown {
					println('unknown')
					exit(2)
				}
			}
		}
		return
	}
	cnf := sat.parse_dimacs(text) or {
		eprintln('error: ${err}')
		exit(1)
	}
	res := sat.solve(cnf)
	match res.status {
		.sat {
			println('sat')
			println('(model ${cnf_model_str(res.model)})')
		}
		.unsat {
			println('unsat')
			eprint(kernel.format_rup_steps(res.proof))
		}
		.unknown {
			println('unknown')
			exit(2)
		}
	}
}

fn check(args []string) {
	if args.len != 4 {
		eprintln(usage)
		exit(1)
	}
	input_text := os.read_file(args[2]) or {
		eprintln('error: cannot read ${args[2]}: ${err}')
		exit(1)
	}
	proof_text := os.read_file(args[3]) or {
		eprintln('error: cannot read ${args[3]}: ${err}')
		exit(1)
	}
	if is_smt2(args[2]) {
		smt.check_proof(input_text, proof_text) or {
			eprintln('invalid: ${err}')
			exit(1)
		}
	} else {
		cnf := sat.parse_dimacs(input_text) or {
			eprintln('error: ${err}')
			exit(1)
		}
		steps := kernel.parse_rup_proof(proof_text) or {
			eprintln('error: ${err}')
			exit(1)
		}
		kernel.check_rup(cnf.clauses, steps) or {
			eprintln('invalid: ${err}')
			exit(1)
		}
	}
	println('valid')
}

fn cnf_model_str(model []int) string {
	mut out := ''
	for v in 1 .. model.len {
		if v > 1 {
			out += ' '
		}
		out += if model[v] == 1 { v.str() } else { (-v).str() }
	}
	return out
}
