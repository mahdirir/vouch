module frontend

import vouch.kernel
import vouch.sat

fn test_parse_propositional_script() {
	text := '(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (and p (not q)))
(check-sat)
'
	script := parse_script(text) or { panic('${err}') }
	assert script.atoms == ['p', 'q']
	assert script.assertions.len == 1
	assert script.assertions[0].kind == .conj
}

fn test_encoding_is_checked() {
	script := parse_script('(declare-const p Bool)\n(assert (and p (not p)))\n') or {
		panic('${err}')
	}
	vars := script.atom_vars()
	cnf := kernel.encode(script.assertions, vars) or { panic('${err}') }
	ok := kernel.check_encoding(script.assertions, vars, cnf) or { panic('${err}') }
	assert ok
	mut tampered := cnf.clone()
	tampered[0] = [1, 2, 3]
	assert (kernel.check_encoding(script.assertions, vars, tampered) or { false }) == false
}

fn test_unsat_smt_roundtrip() {
	script := parse_script('(declare-const p Bool)\n(assert (and p (not p)))\n') or {
		panic('${err}')
	}
	vars := script.atom_vars()
	cnf := kernel.encode(script.assertions, vars) or { panic('${err}') }
	res := sat.solve(sat.Cnf{
		num_vars: sat.max_var(cnf)
		clauses:  cnf
	})
	assert res.status == .unsat
	ok := kernel.check(cnf, res.proof) or { panic('${err}') }
	assert ok
}

fn test_sat_smt() {
	script := parse_script('(declare-const p Bool)\n(declare-const q Bool)\n(assert (or p q))\n') or {
		panic('${err}')
	}
	vars := script.atom_vars()
	cnf := kernel.encode(script.assertions, vars) or { panic('${err}') }
	res := sat.solve(sat.Cnf{
		num_vars: sat.max_var(cnf)
		clauses:  cnf
	})
	assert res.status == .sat
}
