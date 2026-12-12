module main

import os
import vouch.kernel
import vouch.sat

const usage = 'usage:\n  vouch solve <file.cnf>\n  vouch check <file.cnf> <file.proof>\n  vouch version'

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

fn solve(args []string) {
	if args.len != 3 {
		eprintln(usage)
		exit(1)
	}
	text := os.read_file(args[2]) or {
		eprintln('error: cannot read ${args[2]}: ${err}')
		exit(1)
	}
	cnf := sat.parse_dimacs(text) or {
		eprintln('error: ${err}')
		exit(1)
	}
	res := sat.solve(cnf)
	match res.status {
		.sat {
			println('sat')
			println('(model ${model_str(res.model, cnf.num_vars)})')
		}
		.unsat {
			println('unsat')
			eprint(kernel.format_steps(res.proof))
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
	cnf_text := os.read_file(args[2]) or {
		eprintln('error: cannot read ${args[2]}: ${err}')
		exit(1)
	}
	proof_text := os.read_file(args[3]) or {
		eprintln('error: cannot read ${args[3]}: ${err}')
		exit(1)
	}
	cnf := sat.parse_dimacs(cnf_text) or {
		eprintln('error: ${err}')
		exit(1)
	}
	steps := kernel.parse_proof(proof_text) or {
		eprintln('error: ${err}')
		exit(1)
	}
	kernel.check(cnf.clauses, steps) or {
		eprintln('invalid: ${err}')
		exit(1)
	}
	println('valid')
}

fn model_str(model []int, num_vars int) string {
	mut out := ''
	for v in 1 .. (num_vars + 1) {
		if v > 1 {
			out += ' '
		}
		out += if model[v] == 1 { v.str() } else { (-v).str() }
	}
	return out
}
