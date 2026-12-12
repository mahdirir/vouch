module kernel

fn test_atom_key_canonical_form() {
	a := int_le(int_var('x'), int_const(3))
	b := int_le(int_add([int_var('x'), int_const(-3)]), int_const(0))
	ka := arith_atom_key(a) or { panic('${err}') }
	kb := arith_atom_key(b) or { panic('${err}') }
	assert ka == kb
	assert ka.starts_with('a;')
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
