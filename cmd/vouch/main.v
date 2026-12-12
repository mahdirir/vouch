module main

import os
import vouch.frontend
import vouch.kernel
import vouch.sat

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
		solve_smt(text)
		return
	}
	solve_cnf(text)
}

fn solve_cnf(text string) {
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
			eprint(kernel.format_rup_steps(res.proof))
		}
		.unknown {
			println('unknown')
			exit(2)
		}
	}
}

fn solve_smt(text string) {
	script := frontend.parse_script(text) or {
		eprintln('error: ${err}')
		exit(1)
	}
	vars := script.atom_vars()
	clauses := kernel.encode(script.assertions, vars) or {
		eprintln('error: ${err}')
		exit(1)
	}
	num_vars := sat.max_var(clauses)
	res := sat.solve(sat.Cnf{
		num_vars: num_vars
		clauses:  clauses
	})
	match res.status {
		.sat {
			println('sat')
			println('(model ${smt_model_str(res.model, script, vars)})')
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
	mut clauses := [][]int{}
	if is_smt2(args[2]) {
		script := frontend.parse_script(input_text) or {
			eprintln('error: ${err}')
			exit(1)
		}
		vars := script.atom_vars()
		clauses = kernel.encode(script.assertions, vars) or {
			eprintln('error: ${err}')
			exit(1)
		}
	} else {
		cnf := sat.parse_dimacs(input_text) or {
			eprintln('error: ${err}')
			exit(1)
		}
		clauses = cnf.clauses
	}
	steps := kernel.parse_rup_proof(proof_text) or {
		eprintln('error: ${err}')
		exit(1)
	}
	kernel.check_rup(clauses, steps) or {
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

fn smt_model_str(model []int, script frontend.Script, vars map[string]int) string {
	mut out := ''
	for d in script.decls {
		if d.width == 0 {
			val := if model[vars[d.name]] == 1 { 'true' } else { 'false' }
			out += '(${d.name} ${val})'
		} else {
			mut bits := ''
			for k in 0 .. d.width {
				i := d.width - 1 - k
				bits += if model[vars['${d.name}#${i}']] == 1 { '1' } else { '0' }
			}
			out += '(${d.name} #b${bits})'
		}
		out += ' '
	}
	return out.trim_space()
}
