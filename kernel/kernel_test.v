module kernel

fn test_atom_key_canonical_form() {
	a := int_le(int_var('x'), int_const(3))
	b := int_le(int_add([int_var('x'), int_const(-3)]), int_const(0))
	ka := arith_atom_key(a) or { panic('${err}') }
	kb := arith_atom_key(b) or { panic('${err}') }
	assert ka == kb
	assert ka.starts_with('i;')
}

fn test_theory_atom_table() {
	assertion := int_le(int_var('x'), int_const(3))
	mut vars := map[string]int{}
	vars[arith_atom_key(assertion) or { panic('${err}') }] = 1
	atoms := theory_atoms([assertion], vars) or { panic('${err}') }
	assert atoms.len == 1
	assert atoms[0].var_id == 1
	assert atoms[0].coeffs['x'] == 1
	assert atoms[0].constant == -3
}

fn test_farkas_accepts_contradiction() {
	// x <= 3 and 4 <= x contradict each other.
	a := int_le(int_var('x'), int_const(3))
	b := int_le(int_const(4), int_var('x'))
	mut vars := map[string]int{}
	vars[arith_atom_key(a) or { panic('${err}') }] = 1
	vars[arith_atom_key(b) or { panic('${err}') }] = 2
	atoms := theory_atoms([a, b], vars) or { panic('${err}') }
	step := FarkasStep{
		id:     3
		lits:   [-1, -2]
		coeffs: [1, 1]
	}
	ok := check_farkas(atoms, step) or { panic('${err}') }
	assert ok
}

fn test_farkas_rejects_bad_combination() {
	a := int_le(int_var('x'), int_const(3))
	b := int_le(int_const(4), int_var('x'))
	mut vars := map[string]int{}
	vars[arith_atom_key(a) or { panic('${err}') }] = 1
	vars[arith_atom_key(b) or { panic('${err}') }] = 2
	atoms := theory_atoms([a, b], vars) or { panic('${err}') }
	// The variable does not cancel.
	bad := FarkasStep{
		id:     3
		lits:   [-2]
		coeffs: [1]
	}
	assert (check_farkas(atoms, bad) or { false }) == false
	// Coefficients must be positive.
	zero := FarkasStep{
		id:     3
		lits:   [-1, -2]
		coeffs: [0, 1]
	}
	assert (check_farkas(atoms, zero) or { false }) == false
}

fn test_combined_proof() {
	// CNF: (1) and (2). Farkas lemma 3: (not 1 or not 2). RUP lemma 4: empty.
	cnf := [[1], [2]]
	a := int_le(int_var('x'), int_const(3))
	b := int_le(int_const(4), int_var('x'))
	mut vars := map[string]int{}
	vars[arith_atom_key(a) or { panic('${err}') }] = 1
	vars[arith_atom_key(b) or { panic('${err}') }] = 2
	atoms := theory_atoms([a, b], vars) or { panic('${err}') }
	lemma := FarkasStep{
		id:     3
		lits:   [-1, -2]
		coeffs: [1, 1]
	}
	empty := RupStep{
		id:    4
		lits:  []
		hints: [1, 2, 3]
	}
	steps := [ProofStep(lemma), ProofStep(empty)]
	ok := check_proof(cnf, atoms, steps) or { panic('${err}') }
	assert ok
}

fn test_combined_proof_rejects_bad_lemma() {
	cnf := [[1], [2]]
	a := int_le(int_var('x'), int_const(3))
	b := int_le(int_const(4), int_var('x'))
	mut vars := map[string]int{}
	vars[arith_atom_key(a) or { panic('${err}') }] = 1
	vars[arith_atom_key(b) or { panic('${err}') }] = 2
	atoms := theory_atoms([a, b], vars) or { panic('${err}') }
	lemma := FarkasStep{
		id:     3
		lits:   [-1, -2]
		coeffs: [1, 2] // x does not cancel
	}
	empty := RupStep{
		id:    4
		lits:  []
		hints: [1, 2, 3]
	}
	steps := [ProofStep(lemma), ProofStep(empty)]
	assert (check_proof(cnf, atoms, steps) or { false }) == false
}

fn test_uf_atom_key_is_symmetric() {
	a := uf_eq(uf_app('f', [uf_app('x', [])]), uf_app('y', []))
	b := uf_eq(uf_app('y', []), uf_app('f', [uf_app('x', [])]))
	assert uf_eq_key(a) == uf_eq_key(b)
}

fn test_theory_eqs_table() {
	assertion := uf_eq(uf_app('x', []), uf_app('y', []))
	mut vars := map[string]int{}
	vars[uf_eq_key(assertion)] = 1
	eqs := theory_eqs([assertion], vars) or { panic('${err}') }
	assert eqs.len == 1
	assert eqs[0].var_id == 1
	clauses := encode([assertion], vars) or { panic('${err}') }
	assert clauses == [[1]]
}

fn test_congruence_accepts_transitivity() {
	// atoms: 1 = (x = y), 2 = (y = z), 3 = (x = z)
	eqs := [
		TheoryEq{
			var_id: 1
			left:   uf_app('x', [])
			right:  uf_app('y', [])
		},
		TheoryEq{
			var_id: 2
			left:   uf_app('y', [])
			right:  uf_app('z', [])
		},
		TheoryEq{
			var_id: 3
			left:   uf_app('x', [])
			right:  uf_app('z', [])
		},
	]
	// (not 1 or not 2 or 3)
	step := CongruenceStep{
		id:   4
		lits: [-1, -2, 3]
	}
	ok := check_congruence(eqs, step) or { panic('${err}') }
	assert ok
	// (not 1 or 3) is not justified
	bad := CongruenceStep{
		id:   4
		lits: [-1, 3]
	}
	assert (check_congruence(eqs, bad) or { false }) == false
}

fn test_proof_with_congruence_step() {
	// CNF: (1) x=y, (2) y=z, (3) not x=z
	cnf := [[1], [2], [-3]]
	eqs := [
		TheoryEq{
			var_id: 1
			left:   uf_app('x', [])
			right:  uf_app('y', [])
		},
		TheoryEq{
			var_id: 2
			left:   uf_app('y', [])
			right:  uf_app('z', [])
		},
		TheoryEq{
			var_id: 3
			left:   uf_app('x', [])
			right:  uf_app('z', [])
		},
	]
	// congruence lemma: (not 1 or not 2 or 3)
	cong := CongruenceStep{
		id:   4
		lits: [-1, -2, 3]
	}
	// RUP empty: hints 1 and 2 are unit, 3 is unit, 4 conflicts
	empty := RupStep{
		id:    5
		lits:  []
		hints: [1, 2, 3, 4]
	}
	steps := [ProofStep(cong), ProofStep(empty)]
	ok := check_proof_with_eqs(cnf, []TheoryAtom{}, eqs, steps) or { panic('${err}') }
	assert ok
	// The proof text round-trips through the parser.
	parsed := parse_proof(format_proof(steps)) or { panic('${err}') }
	assert parsed.len == 2
}

fn test_congruence_accepts_function_congruence() {
	// atoms: 1 = (x = y), 2 = (f x = f y)
	eqs := [
		TheoryEq{
			var_id: 1
			left:   uf_app('x', [])
			right:  uf_app('y', [])
		},
		TheoryEq{
			var_id: 2
			left:   uf_app('f', [uf_app('x', [])])
			right:  uf_app('f', [uf_app('y', [])])
		},
	]
	// (not 1 or 2)
	step := CongruenceStep{
		id:   3
		lits: [-1, 2]
	}
	assert check_congruence(eqs, step) or { panic('${err}') }
	// (1) alone: assuming 1 false, nothing follows
	bad := CongruenceStep{
		id:   3
		lits: [1]
	}
	assert (check_congruence(eqs, bad) or { false }) == false
}

fn sel(arr Term, idx Term) Term {
	return uf_app('select', [arr, idx])
}

fn sto(arr Term, idx Term, val Term) Term {
	return uf_app('store', [arr, idx, val])
}

fn test_array_read_over_write_same() {
	a := uf_app('a', [])
	i := uf_app('i', [])
	val := uf_app('v', [])
	eqs := [
		TheoryEq{
			var_id: 1
			left:   sel(sto(a, i, val), i)
			right:  val
		},
	]
	step := ArrayStep{
		id:   2
		lits: [1]
	}
	assert check_array_axiom(eqs, step) or { panic('${err}') }
	// A different select index is not an instance.
	eqs2 := [
		TheoryEq{
			var_id: 1
			left:   sel(sto(a, i, val), uf_app('j', []))
			right:  val
		},
	]
	assert (check_array_axiom(eqs2, step) or { false }) == false
}

fn test_array_read_over_write_diff() {
	a := uf_app('a', [])
	i := uf_app('i', [])
	j := uf_app('j', [])
	val := uf_app('v', [])
	eqs := [
		TheoryEq{
			var_id: 1
			left:   i
			right:  j
		},
		TheoryEq{
			var_id: 2
			left:   sel(sto(a, i, val), j)
			right:  sel(a, j)
		},
	]
	step := ArrayStep{
		id:   3
		lits: [1, 2]
	}
	assert check_array_axiom(eqs, step) or { panic('${err}') }
	// The assumed disequality must be between the store index and the select index.
	eqs2 := [
		TheoryEq{
			var_id: 1
			left:   i
			right:  j
		},
		TheoryEq{
			var_id: 2
			left:   sel(sto(a, i, val), i)
			right:  sel(a, i)
		},
	]
	assert (check_array_axiom(eqs2, step) or { false }) == false
}

fn test_array_store_over_store() {
	a := uf_app('a', [])
	i := uf_app('i', [])
	val := uf_app('v', [])
	w := uf_app('w', [])
	eqs := [
		TheoryEq{
			var_id: 1
			left:   sto(sto(a, i, val), i, w)
			right:  sto(a, i, w)
		},
	]
	step := ArrayStep{
		id:   2
		lits: [1]
	}
	assert check_array_axiom(eqs, step) or { panic('${err}') }
	// An unrelated equality is rejected.
	eqs2 := [
		TheoryEq{
			var_id: 1
			left:   sel(a, i)
			right:  sel(a, i)
		},
	]
	assert (check_array_axiom(eqs2, step) or { false }) == false
}

fn test_definition_steps() {
	// atoms: 1 = (x = y), 2 = (u = w); universe: [x, y, u, w]
	eqs := [
		TheoryEq{
			var_id: 1
			left:   uf_app('x', [])
			right:  uf_app('y', [])
		},
		TheoryEq{
			var_id: 2
			left:   uf_app('u', [])
			right:  uf_app('w', [])
		},
	]
	cnf := [[1], [-1]]
	steps := [
		ProofStep(TermStep{
			id:   4
			name: 'f'
			args: [0]
		}),
		ProofStep(DefinitionStep{
			id:    10
			left:  0
			right: 1
		}),
		ProofStep(CongruenceStep{
			id:   5
			lits: [-1, 10]
		}),
		ProofStep(RupStep{
			id:    6
			lits:  []
			hints: [1, 2]
		}),
	]
	ok := check_proof_with_eqs(cnf, []TheoryAtom{}, eqs, steps) or { panic('${err}') }
	assert ok
	// A lemma that attributes the wrong meaning to the defined atom is rejected.
	bad := [
		ProofStep(DefinitionStep{
			id:    10
			left:  0
			right: 1
		}),
		ProofStep(CongruenceStep{
			id:   5
			lits: [-2, 10]
		}),
		ProofStep(RupStep{
			id:    6
			lits:  []
			hints: [1, 2]
		}),
	]
	assert (check_proof_with_eqs(cnf, []TheoryAtom{}, eqs, bad) or { false }) == false
	// Redefining an atom is rejected.
	dup := [
		ProofStep(DefinitionStep{
			id:    10
			left:  0
			right: 1
		}),
		ProofStep(DefinitionStep{
			id:    10
			left:  0
			right: 2
		}),
	]
	assert (check_proof_with_eqs(cnf, []TheoryAtom{}, eqs, dup) or { false }) == false
}

fn test_sharing_lemmas() {
	// atom 1: (x = y), atom 2: (x - y <= 0), atom 3: (y - x <= 0)
	eqs := [
		TheoryEq{
			var_id: 1
			left:   int_var('x')
			right:  int_var('y')
		},
	]
	atoms := [
		TheoryAtom{
			var_id:   2
			coeffs:   {
				'x': 1
				'y': -1
			}
			constant: 0
		},
		TheoryAtom{
			var_id:   3
			coeffs:   {
				'x': -1
				'y': 1
			}
			constant: 0
		},
	]
	// (not 1 or 2)
	ok := check_sharing(eqs, atoms, SharingStep{
		id:   4
		lits: [-1, 2]
	}) or {
		panic('${err}')
	}
	assert ok
	// (not 1 or 3): 3 is the negated difference, also implied by x = y
	ok2 := check_sharing(eqs, atoms, SharingStep{
		id:   4
		lits: [-1, 3]
	}) or {
		panic('${err}')
	}
	assert ok2
	// (not 2 or not 3 or 1): antisymmetry
	ok3 := check_sharing(eqs, atoms, SharingStep{
		id:   4
		lits: [-2, -3, 1]
	}) or {
		panic('${err}')
	}
	assert ok3
	// (not 2 or 1) is not valid: antisymmetry needs both directions
	assert (check_sharing(eqs, atoms, SharingStep{
		id:   4
		lits: [-2, 1]
	}) or { false }) == false
}

fn test_proof_with_sharing_step() {
	cnf := [[1], [-2]]
	eqs := [
		TheoryEq{
			var_id: 1
			left:   int_var('x')
			right:  int_var('y')
		},
	]
	atoms := [
		TheoryAtom{
			var_id:   2
			coeffs:   {
				'x': 1
				'y': -1
			}
			constant: 0
		},
	]
	sharing := SharingStep{
		id:   3
		lits: [-1, 2]
	}
	empty := RupStep{
		id:    4
		lits:  []
		hints: [1, 2, 3]
	}
	steps := [ProofStep(sharing), ProofStep(empty)]
	ok := check_proof_with_eqs(cnf, atoms, eqs, steps) or { panic('${err}') }
	assert ok
}

fn test_farkas_strict() {
	// x < 3 and 3 <= x contradict each other strictly.
	a := real_lt(int_var('x'), int_const(3))
	b := real_le(int_const(3), int_var('x'))
	mut vars := map[string]int{}
	vars[arith_atom_key(a) or { panic('${err}') }] = 1
	vars[arith_atom_key(b) or { panic('${err}') }] = 2
	atoms := theory_atoms([a, b], vars) or { panic('${err}') }
	ok := check_farkas(atoms, FarkasStep{
		id:     3
		lits:   [-1, -2]
		coeffs: [1, 1]
	}) or {
		panic('${err}')
	}
	assert ok
	// x <= 3 and 3 <= x is consistent at x = 3, so the same combination
	// must be rejected without strictness.
	na := real_le(int_var('x'), int_const(3))
	nb := real_le(int_const(3), int_var('x'))
	mut nvars := map[string]int{}
	nvars[arith_atom_key(na) or { panic('${err}') }] = 1
	nvars[arith_atom_key(nb) or { panic('${err}') }] = 2
	natoms := theory_atoms([na, nb], nvars) or { panic('${err}') }
	assert (check_farkas(natoms, FarkasStep{
		id:     3
		lits:   [-1, -2]
		coeffs: [1, 1]
	}) or { false }) == false
}

fn test_quantifier_terms() {
	q := forall('x', int_le(int_var('x'), int_const(3)))
	assert q.kind == .forall
	assert q.name == 'x'
	inst := subst(q.args[0], 'x', int_const(5))
	assert inst.kind == .int_le
	assert inst.args[0].kind == .int_const
	assert inst.args[0].value == 5
	// a shadowing binder stops the substitution
	q2 := forall('x', forall('x', int_le(int_var('x'), int_const(3))))
	inner := subst(q2.args[0], 'x', int_const(5))
	assert inner.kind == .forall
	assert inner.args[0].kind == .int_le
}

fn test_subst_avoids_capture() {
	q := forall('y', int_le(int_var('x'), int_var('y')))
	r := subst(q, 'x', int_var('y'))
	// the binder is renamed so the replacement stays free
	assert r.kind == .forall
	assert r.name == 'y!0'
	assert r.args[0].kind == .int_le
	assert r.args[0].args[0].name == 'y'
	assert r.args[0].args[1].name == 'y!0'
}
