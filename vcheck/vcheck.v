module main

import os
import json2
import vouch.smt

// vcheck verifies `assert` statements in straight-line and branching V code.
// It reads the AST that the V compiler prints as JSON, symbolically executes
// each path with SSA-style versions, and discharges assertions with Vouch.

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
	mut decls := map[string]bool{}
	mut s := Summary{}
	walk_stmts(f.children, []string{}, map[string]string{}, mut decls, mut s)
	return s
}

fn copy_versions(m map[string]string) map[string]string {
	mut out := map[string]string{}
	for k, v in m {
		out[k] = v
	}
	return out
}

fn current_name(versions map[string]string, name string) string {
	return versions[name] or { name }
}

// walk_stmts follows one path: `assumptions` holds the path condition and
// `versions` maps source variables to their current SSA names.
fn walk_stmts(stmts []AstNode, assumptions []string, versions map[string]string, mut decls map[string]bool, mut s Summary) {
	mut current := assumptions.clone()
	mut vars := copy_versions(versions)
	for i := 0; i < stmts.len; i++ {
		stmt := stmts[i]
		match stmt.kind {
			'decl_assign', 'assign_stmt', 'assign' {
				if stmt.children.len != 2 || stmt.children[0].kind != 'ident' {
					eprintln('unsupported assignment, skipping')
					continue
				}
				rhs := expr_smt(stmt.children[1], vars, mut decls) or {
					eprintln('unsupported assignment: ${err}')
					continue
				}
				// decls grows by one per version, so the name is unique
				new_name := '${stmt.children[0].value}!${decls.len}'
				vars[stmt.children[0].value] = new_name
				decls[new_name] = true
				current << '(= ${new_name} ${rhs})'
			}
			'assert_stmt' {
				if stmt.children.len == 1 {
					check_assert(stmt.children[0], current, vars, mut decls, mut s)
				}
			}
			'return_stmt' {
				return
			}
			'if_expr' {
				if stmt.children.len < 2 || stmt.children.len > 3 {
					eprintln('unsupported if shape, skipping')
					continue
				}
				cond := expr_smt(stmt.children[0], vars, mut decls) or {
					eprintln('unsupported condition: ${err}')
					continue
				}
				mut then_path := current.clone()
				then_path << cond
				walk_block(stmt.children[1], stmts[i + 1..], then_path, vars, mut decls, mut
					s)
				mut else_path := current.clone()
				else_path << '(not ${cond})'
				if stmt.children.len == 3 {
					walk_block(stmt.children[2], stmts[i + 1..], else_path, vars, mut decls, mut
						s)
				} else {
					walk_stmts(stmts[i + 1..], else_path, vars, mut decls, mut s)
				}
				return
			}
			else {}
		}
	}
}

fn walk_block(block AstNode, rest []AstNode, assumptions []string, versions map[string]string, mut decls map[string]bool, mut s Summary) {
	mut all := []AstNode{}
	for st in block.children {
		all << st
	}
	for st in rest {
		all << st
	}
	walk_stmts(all, assumptions, versions, mut decls, mut s)
}

fn check_assert(goal_node AstNode, assumptions []string, versions map[string]string, mut decls map[string]bool, mut s Summary) {
	s.checks++
	goal := expr_smt(goal_node, versions, mut decls) or {
		eprintln('unsupported assertion: ${err}')
		return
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
		return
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

fn expr_smt(n AstNode, versions map[string]string, mut decls map[string]bool) !string {
	match n.kind {
		'ident' {
			name := current_name(versions, n.value)
			decls[name] = true
			return name
		}
		'int_literal' {
			return n.value
		}
		'par_expr' {
			if n.children.len != 1 {
				return error('malformed parenthesized expression')
			}
			return expr_smt(n.children[0], versions, mut decls)
		}
		'prefix' {
			if n.children.len != 1 {
				return error('malformed prefix expression')
			}
			inner := expr_smt(n.children[0], versions, mut decls)!
			return match n.op {
				'minus' { '(- ${inner})' }
				'not' { '(not ${inner})' }
				else { return error('unsupported prefix operator `${n.op}`') }
			}
		}
		'infix' {
			if n.children.len != 2 {
				return error('malformed infix expression')
			}
			l := expr_smt(n.children[0], versions, mut decls)!
			r := expr_smt(n.children[1], versions, mut decls)!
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
