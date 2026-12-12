module main

import os
import json2
import vouch.smt

// vcheck verifies `assert` statements in straight-line V code. It reads the
// AST that the V compiler prints as JSON, symbolically executes assignments,
// and discharges each assertion with Vouch.

struct AstNode {
pub:
	kind     string
	value    string
	op       string
	children []AstNode
}

struct AstDoc {
pub:
	files []AstNode
}

struct Summary {
mut:
	checks int
	proved int
}

fn main() {
	args := os.args
	if args.len != 2 {
		eprintln('usage: vcheck <file.v>')
		exit(1)
	}
	s := check_file(args[1]) or {
		eprintln('error: ${err}')
		exit(1)
	}
	println('${s.proved}/${s.checks} assertions verified')
	if s.proved != s.checks {
		exit(1)
	}
}

fn check_file(path string) !Summary {
	res := os.exec([@VEXE, 'ast', '-p', path])
	if res.exit_code != 0 {
		return error('v ast failed for ${path} (exit ${res.exit_code}): ${res.output}')
	}
	doc := json2.decode[AstDoc](res.output, json2.DecoderOptions{}) or {
		return error('cannot parse the AST: ${err}')
	}
	mut total := Summary{}
	for f in doc.files {
		for node in f.children {
			if node.kind != 'fn_decl' {
				continue
			}
			s := check_fn(node)
			total.checks += s.checks
			total.proved += s.proved
		}
	}
	return total
}

fn check_fn(f AstNode) Summary {
	mut assumptions := []string{}
	mut decls := map[string]bool{}
	mut s := Summary{}
	for stmt in f.children {
		match stmt.kind {
			'decl_assign', 'assign_stmt' {
				if stmt.children.len != 2 {
					continue
				}
				lhs := expr_smt(stmt.children[0], mut decls) or { continue }
				rhs := expr_smt(stmt.children[1], mut decls) or { continue }
				assumptions << '(= ${lhs} ${rhs})'
			}
			'assert_stmt' {
				if stmt.children.len != 1 {
					continue
				}
				s.checks++
				goal := expr_smt(stmt.children[0], mut decls) or {
					eprintln('unsupported assertion: ${err}')
					continue
				}
				mut script := '(set-logic QF_LIA)\n'
				mut names := decls.keys()
				names.sort()
				for name in names {
					script += '(declare-const ${name} Int)\n'
				}
				for a in assumptions {
					script += '(assert ${a})\n'
				}
				script += '(assert (not ${goal}))\n(check-sat)\n'
				out := smt.solve(script) or {
					eprintln('solver error: ${err}')
					continue
				}
				match out.status {
					.sat {
						eprintln('assertion may fail: ${goal} (model: ${out.model_str()})')
					}
					.unsat {
						s.proved++
					}
					.unknown {
						eprintln('could not decide: ${goal}')
					}
				}
			}
			else {}
		}
	}
	return s
}

fn expr_smt(n AstNode, mut decls map[string]bool) !string {
	match n.kind {
		'ident' {
			decls[n.value] = true
			return n.value
		}
		'integer_literal' {
			return n.value
		}
		'par_expr' {
			if n.children.len != 1 {
				return error('malformed parenthesized expression')
			}
			return expr_smt(n.children[0], mut decls)
		}
		'infix' {
			if n.children.len != 2 {
				return error('malformed infix expression')
			}
			l := expr_smt(n.children[0], mut decls)!
			r := expr_smt(n.children[1], mut decls)!
			return match n.op {
				'plus' { '(+ ${l} ${r})' }
				'minus' { '(- ${l} ${r})' }
				'mul' { '(* ${l} ${r})' }
				'eq' { '(= ${l} ${r})' }
				'ne' { '(not (= ${l} ${r}))' }
				'lt' { '(< ${l} ${r})' }
				'le' { '(<= ${l} ${r})' }
				'gt' { '(> ${l} ${r})' }
				'ge' { '(>= ${l} ${r})' }
				else { return error('unsupported operator `${n.op}`') }
			}
		}
		else {
			return error('unsupported expression kind `${n.kind}`')
		}
	}
}
