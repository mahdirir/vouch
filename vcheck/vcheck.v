module main

import os
import json2
import vouch.smt

// vcheck verifies `assert` statements in V code. It reads the AST that the V
// compiler prints as JSON, symbolically executes each path with SSA-style
// versions, and discharges assertions with Vouch. Function calls are modeled
// as uninterpreted functions, which is sound but incomplete.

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
	mut fns := map[string]AstNode{}
	for f in doc.files {
		for node in f.children {
			if node.kind == 'fn_decl' {
				fns[node.value] = node
			}
		}
	}
	// A function may be inlined only if every call to it is an assignment RHS;
	// otherwise some occurrences would stay uninterpreted and lose congruence.
	mut blocked := map[string]bool{}
	for f in doc.files {
		for node in f.children {
			if node.kind == 'fn_decl' {
				scan_calls(node.children, false, mut blocked)
			}
		}
	}
	mut total := Summary{}
	for f in doc.files {
		for node in f.children {
			if node.kind != 'fn_decl' {
				continue
			}
			s := check_fn(node, fns, blocked)
			total.checks += s.checks
			total.proved += s.proved
		}
	}
	return total
}

fn check_fn(f AstNode, fns map[string]AstNode, blocked map[string]bool) Summary {
	mut counter := [0]
	stmts := inline_stmts(f.children, fns, blocked, mut counter)
	// symbols maps a name to its arity: -1 for a value, n >= 0 for a function
	mut symbols := map[string]int{}
	mut s := Summary{}
	walk_stmts(stmts, []string{}, map[string]string{}, mut symbols, mut s)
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
fn walk_stmts(stmts []AstNode, assumptions []string, versions map[string]string, mut symbols map[string]int, mut s Summary) {
	mut current := assumptions.clone()
	mut vars := copy_versions(versions)
	// asserts directly before a loop are its invariants
	mut pending := []AstNode{}
	for i := 0; i < stmts.len; i++ {
		stmt := stmts[i]
		if stmt.kind == 'for_stmt' {
			walk_loop(stmt, pending, stmts[i + 1..], current, vars, mut symbols, mut s)
			return
		}
		if stmt.kind != 'assert_stmt' {
			pending = []
		}
		match stmt.kind {
			'decl_assign', 'assign_stmt', 'assign' {
				if stmt.children.len != 2 || stmt.children[0].kind != 'ident' {
					eprintln('unsupported assignment, skipping')
					continue
				}
				rhs := expr_smt(stmt.children[1], vars, mut symbols) or {
					eprintln('unsupported assignment: ${err}')
					continue
				}
				// symbols grows by one per version, so the name is unique
				new_name := '${stmt.children[0].value}!${symbols.len}'
				vars[stmt.children[0].value] = new_name
				symbols[new_name] = -1
				current << '(= ${new_name} ${rhs})'
			}
			'assert_stmt' {
				if stmt.children.len == 1 {
					check_assert(stmt.children[0], current, vars, mut symbols, mut s)
					pending << stmt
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
				cond := expr_smt(stmt.children[0], vars, mut symbols) or {
					eprintln('unsupported condition: ${err}')
					continue
				}
				mut then_path := current.clone()
				then_path << cond
				walk_block(stmt.children[1], stmts[i + 1..], then_path, vars, mut symbols, mut
					s)
				mut else_path := current.clone()
				else_path << '(not ${cond})'
				if stmt.children.len == 3 {
					walk_block(stmt.children[2], stmts[i + 1..], else_path, vars, mut symbols, mut
						s)
				} else {
					walk_stmts(stmts[i + 1..], else_path, vars, mut symbols, mut s)
				}
				return
			}
			else {}
		}
	}
}

fn walk_block(block AstNode, rest []AstNode, assumptions []string, versions map[string]string, mut symbols map[string]int, mut s Summary) {
	mut all := []AstNode{}
	for st in block.children {
		all << st
	}
	for st in rest {
		all << st
	}
	walk_stmts(all, assumptions, versions, mut symbols, mut s)
}

fn find_kinds(nodes []AstNode, kinds []string) bool {
	for n in nodes {
		if n.kind in kinds {
			return true
		}
		if find_kinds(n.children, kinds) {
			return true
		}
	}
	return false
}

fn assigned_names(nodes []AstNode, mut names map[string]bool) {
	for n in nodes {
		if n.kind in ['decl_assign', 'assign_stmt', 'assign'] && n.children.len == 2
			&& n.children[0].kind == 'ident' {
			names[n.children[0].value] = true
		}
		assigned_names(n.children, mut names)
	}
}

// walk_loop verifies a loop whose invariants are the asserts directly before
// it: the body is checked under the invariants and the condition, and the code
// after the loop under havoced variables that still satisfy the invariants.
fn walk_loop(stmt AstNode, invariants []AstNode, rest []AstNode, current []string, vars map[string]string, mut symbols map[string]int, mut s Summary) {
	if stmt.children.len < 4 || invariants.len == 0 {
		eprintln('loop without invariants (put asserts before it), skipping')
		walk_stmts(rest, current, vars, mut symbols, mut s)
		return
	}
	if stmt.children[0].kind != 'empty' || stmt.children[2].kind != 'empty' {
		eprintln('unsupported loop form (only "for cond" is supported), skipping')
		walk_stmts(rest, current, vars, mut symbols, mut s)
		return
	}
	mut body := []AstNode{}
	for k in 3 .. stmt.children.len {
		body << stmt.children[k]
	}
	if find_kinds(body, ['break_stmt', 'continue_stmt']) {
		eprintln('loop with break/continue, skipping')
		walk_stmts(rest, current, vars, mut symbols, mut s)
		return
	}
	cond := expr_smt(stmt.children[1], vars, mut symbols) or {
		eprintln('unsupported loop condition: ${err}')
		walk_stmts(rest, current, vars, mut symbols, mut s)
		return
	}
	// body: assume invariants and the condition, then re-establish them
	mut body_path := current.clone()
	for inv in invariants {
		goal := expr_smt(inv.children[0], vars, mut symbols) or { '' }
		if goal != '' {
			body_path << goal
		}
	}
	body_path << cond
	mut body_stmts := body.clone()
	for inv in invariants {
		body_stmts << inv
	}
	walk_stmts(body_stmts, body_path, vars, mut symbols, mut s)
	// after: havoc whatever the body may assign, then assume the invariants
	mut assigned := map[string]bool{}
	assigned_names(body, mut assigned)
	mut mut_vars := copy_versions(vars)
	for name in assigned.keys() {
		new_name := '${name}!${symbols.len}'
		symbols[new_name] = -1
		mut_vars[name] = new_name
	}
	mut after_path := current.clone()
	for inv in invariants {
		goal := expr_smt(inv.children[0], mut_vars, mut symbols) or { '' }
		if goal != '' {
			after_path << goal
		}
	}
	after_path << '(not ${cond})'
	walk_stmts(rest, after_path, mut_vars, mut symbols, mut s)
}

fn check_assert(goal_node AstNode, assumptions []string, versions map[string]string, mut symbols map[string]int, mut s Summary) {
	s.checks++
	goal := expr_smt(goal_node, versions, mut symbols) or {
		eprintln('unsupported assertion: ${err}')
		return
	}
	mut script := '(set-logic QF_UFLIA)\n'
	mut names := symbols.keys()
	names.sort()
	for name in names {
		arity := symbols[name]
		if arity < 0 {
			script += '(declare-const ${name} Int)\n'
		} else {
			mut arg_sorts := ''
			for _ in 0 .. arity {
				arg_sorts += ' Int'
			}
			script += '(declare-fun ${name} (${arg_sorts.trim_space()}) Int)\n'
		}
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

fn expr_smt(n AstNode, versions map[string]string, mut symbols map[string]int) !string {
	match n.kind {
		'ident' {
			name := current_name(versions, n.value)
			if name !in symbols {
				symbols[name] = -1
			}
			return name
		}
		'int_literal' {
			return n.value
		}
		'par_expr' {
			if n.children.len != 1 {
				return error('malformed parenthesized expression')
			}
			return expr_smt(n.children[0], versions, mut symbols)
		}
		'call' {
			if n.children.len < 1 || n.children[0].kind != 'ident' {
				return error('unsupported call')
			}
			fname := n.children[0].value
			arity := n.children.len - 1
			if fname !in symbols || symbols[fname] < arity {
				symbols[fname] = arity
			}
			mut call_args := ''
			for k in 1 .. n.children.len {
				arg := expr_smt(n.children[k], versions, mut symbols)!
				call_args += ' ${arg}'
			}
			return '(${fname}${call_args})'
		}
		'prefix' {
			if n.children.len != 1 {
				return error('malformed prefix expression')
			}
			inner := expr_smt(n.children[0], versions, mut symbols)!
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
			l := expr_smt(n.children[0], versions, mut symbols)!
			r := expr_smt(n.children[1], versions, mut symbols)!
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

// --- Inlining simple calls -------------------------------------------------
//
// A call `y := f(args)` is inlined when f is non-recursive and straight-line,
// ending in a single return. Callee locals are renamed with an `!inl` marker,
// so they can never capture caller variables.

fn calls_name(nodes []AstNode, name string) bool {
	for n in nodes {
		if n.kind == 'call' && n.children.len > 0 && n.children[0].kind == 'ident'
			&& n.children[0].value == name {
			return true
		}
		if calls_name(n.children, name) {
			return true
		}
	}
	return false
}

fn rename_idents(nodes []AstNode, renames map[string]string) []AstNode {
	mut out := []AstNode{}
	for n in nodes {
		value := if n.kind == 'ident' && n.value in renames { renames[n.value] } else { n.value }
		out << AstNode{
			kind:     n.kind
			value:    value
			op:       n.op
			children: rename_idents(n.children, renames)
		}
	}
	return out
}

fn inline_call(lhs string, call AstNode, f AstNode, mut counter []int) []AstNode {
	mut params := []AstNode{}
	mut body := []AstNode{}
	for ch in f.children {
		if ch.kind == 'param' {
			params << ch
		} else {
			body << ch
		}
	}
	if call.children.len - 1 != params.len || body.len == 0 {
		return []
	}
	last := body[body.len - 1]
	if last.kind != 'return_stmt' || last.children.len != 1 {
		return []
	}
	for k in 0 .. body.len - 1 {
		if body[k].kind !in ['decl_assign', 'assign', 'assign_stmt', 'assert_stmt'] {
			return []
		}
	}
	n := counter[0]
	counter[0]++
	if n > 200 {
		return []
	}
	mut renames := map[string]string{}
	for p in params {
		renames[p.value] = '${p.value}!inl${n}'
	}
	mut assigned := map[string]bool{}
	assigned_names(body, mut assigned)
	for name in assigned.keys() {
		if name !in renames {
			renames[name] = '${name}!inl${n}'
		}
	}
	mut out := []AstNode{}
	for k, p in params {
		out << AstNode{
			kind:     'decl_assign'
			value:    ''
			op:       'none'
			children: [
				AstNode{
					kind:     'ident'
					value:    renames[p.value]
					op:       'none'
					children: []AstNode{}
				},
				call.children[k + 1],
			]
		}
	}
	for k in 0 .. body.len - 1 {
		renamed := rename_idents([body[k]], renames)
		out << renamed[0]
	}
	ret := rename_idents([last.children[0]], renames)
	out << AstNode{
		kind:     'decl_assign'
		value:    ''
		op:       'none'
		children: [
			AstNode{
				kind:     'ident'
				value:    lhs
				op:       'none'
				children: []AstNode{}
			},
			ret[0],
		]
	}
	return out
}

fn inline_stmts(stmts []AstNode, fns map[string]AstNode, blocked map[string]bool, mut counter []int) []AstNode {
	mut out := []AstNode{}
	for stmt in stmts {
		if stmt.kind in ['decl_assign', 'assign_stmt', 'assign'] && stmt.children.len == 2
			&& stmt.children[0].kind == 'ident' && stmt.children[1].kind == 'call' {
			call := stmt.children[1]
			if call.children.len >= 1 && call.children[0].kind == 'ident' {
				fname := call.children[0].value
				if fname in fns && !blocked[fname] && !calls_name(fns[fname].children, fname) {
					inlined := inline_call(stmt.children[0].value, call, fns[fname], mut
						counter)
					if inlined.len > 0 {
						out << inline_stmts(inlined, fns, blocked, mut counter)
						continue
					}
				}
			}
		}
		mut node := stmt
		if node.children.len > 0 {
			mut kids := []AstNode{}
			for ch in node.children {
				if ch.kind == 'block' {
					kids << AstNode{
						kind:     'block'
						value:    ch.value
						op:       ch.op
						children: inline_stmts(ch.children, fns, blocked, mut counter)
					}
				} else {
					kids << ch
				}
			}
			node = AstNode{
				kind:     node.kind
				value:    node.value
				op:       node.op
				children: kids
			}
		}
		out << node
	}
	return out
}

// scan_calls marks a function as blocked when any call to it is not the whole
// right-hand side of an assignment, since then it must stay uninterpreted.
fn scan_calls(nodes []AstNode, inlineable_ctx bool, mut blocked map[string]bool) {
	for n in nodes {
		if n.kind == 'call' && n.children.len > 0 && n.children[0].kind == 'ident'
			&& !inlineable_ctx {
			blocked[n.children[0].value] = true
		}
		for k, ch in n.children {
			ctx := n.kind in ['decl_assign', 'assign', 'assign_stmt'] && k == 1
			scan_calls([ch], ctx, mut blocked)
		}
	}
}
