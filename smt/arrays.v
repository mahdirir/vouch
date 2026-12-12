module smt

import vouch.kernel

// ArrayState is the certificate state that array instantiation extends. It
// mirrors what the kernel will see: the same term universe (from
// kernel.term_universe), the same atom table, and the proof steps in order.
struct ArrayState {
mut:
	clauses  [][]int
	steps    []kernel.ProofStep
	table    []kernel.TheoryEq
	universe []kernel.Term
	index    map[string]int
	atom_of  map[string]int
	next_var int
	lemmas   map[string]bool
	gave_up  bool
}

fn array_atom_key(l kernel.Term, r kernel.Term) string {
	k1 := kernel.term_key(l)
	k2 := kernel.term_key(r)
	if k1 <= k2 {
		return '${k1}=${k2}'
	}
	return '${k2}=${k1}'
}

fn new_array_state(eqs []kernel.TheoryEq, clauses [][]int, next_var int) ArrayState {
	mut roots := []kernel.Term{}
	for q in eqs {
		roots << q.left
		roots << q.right
	}
	universe := kernel.term_universe(roots)
	mut index := map[string]int{}
	for i, t in universe {
		index[kernel.term_key(t)] = i
	}
	mut atom_of := map[string]int{}
	for q in eqs {
		atom_of[array_atom_key(q.left, q.right)] = q.var_id
	}
	return ArrayState{
		clauses:  clauses
		steps:    []kernel.ProofStep{}
		table:    eqs.clone()
		universe: universe
		index:    index
		atom_of:  atom_of
		next_var: next_var
		lemmas:   map[string]bool{}
		gave_up:  false
	}
}

// ensure_term returns the universe index of `t`, creating it (and its missing
// arguments) with term steps the kernel checks.
fn (mut a ArrayState) ensure_term(t kernel.Term) !int {
	key := kernel.term_key(t)
	if key in a.index {
		return a.index[key]
	}
	if t.kind != .uf_app {
		return error('cannot create a non-application term')
	}
	mut arg_ids := []int{}
	for arg in t.args {
		ai := a.ensure_term(arg)!
		arg_ids << ai
	}
	id := a.universe.len
	a.steps << kernel.ProofStep(kernel.TermStep{
		id:   id
		name: t.name
		args: arg_ids
	})
	a.universe << t
	a.index[key] = id
	return id
}

// ensure_atom returns the variable naming `l = r`, defining it (with a
// definition step the kernel checks) if it is new.
fn (mut a ArrayState) ensure_atom(l kernel.Term, r kernel.Term) !int {
	key := array_atom_key(l, r)
	if key in a.atom_of {
		return a.atom_of[key]
	}
	li := a.ensure_term(l)!
	ri := a.ensure_term(r)!
	id := a.next_var
	a.next_var++
	a.steps << kernel.ProofStep(kernel.DefinitionStep{
		id:    id
		left:  li
		right: ri
	})
	a.table << kernel.TheoryEq{
		var_id: id
		left:   l
		right:  r
	}
	a.atom_of[key] = id
	return id
}

fn (mut a ArrayState) add_lemma(lits []int) {
	mut sorted := lits.clone()
	sorted.sort()
	mut key := ''
	for lit in sorted {
		key += '${lit},'
	}
	if key in a.lemmas {
		return
	}
	if a.lemmas.len > 5000 {
		a.gave_up = true
		return
	}
	a.lemmas[key] = true
	id := a.clauses.len + 1
	a.clauses << lits.clone()
	a.steps << kernel.ProofStep(kernel.ArrayStep{
		id:   id
		lits: lits
	})
}

fn is_select(t kernel.Term) bool {
	return t.kind == .uf_app && t.name == 'select' && t.args.len == 2
}

fn is_store(t kernel.Term) bool {
	return t.kind == .uf_app && t.name == 'store' && t.args.len == 3
}

fn same_term(a kernel.Term, b kernel.Term) bool {
	return kernel.term_key(a) == kernel.term_key(b)
}

// sharing_ready reports whether both difference atoms exist for `l = r`, so
// the equality atom can be linked to arithmetic in both directions.
fn sharing_ready(atoms []kernel.TheoryAtom, l kernel.Term, r kernel.Term) bool {
	diff := eq_difference(kernel.TheoryEq{
		var_id: 0
		left:   l
		right:  r
	}) or {
		return false
	}
	mut has_diff := false
	mut has_neg := false
	for x in atoms {
		if linear_matches(x, diff) {
			has_diff = true
		}
		if linear_matches(x, neg_linear(diff)) {
			has_neg = true
		}
	}
	return has_diff && has_neg
}

// instantiate_arrays adds the array axiom instances that can be built from the
// current term universe, creating missing terms and atoms as needed. It
// returns true if it added anything.
fn instantiate_arrays(mut a ArrayState, atoms []kernel.TheoryAtom) !bool {
	before := a.steps.len
	terms := a.universe.clone()
	for t in terms {
		if is_select(t) && is_store(t.args[0]) {
			st := t.args[0]
			arr := st.args[0]
			i := st.args[1]
			val := st.args[2]
			k := t.args[1]
			if same_term(k, i) {
				atom := a.ensure_atom(t, val)!
				a.add_lemma([atom])
			} else {
				if (kernel.is_int(i) || kernel.is_int(k)) && !sharing_ready(atoms, i, k) {
					// Without both difference atoms the index equality cannot be
					// linked to arithmetic, so do not guess.
					a.gave_up = true
					continue
				}
				sel := kernel.uf_app('select', [arr, k])
				ik := a.ensure_atom(i, k)!
				eq := a.ensure_atom(t, sel)!
				a.add_lemma([ik, eq])
			}
		}
		if is_store(t) && is_store(t.args[0]) {
			inner := t.args[0]
			if same_term(t.args[1], inner.args[1]) {
				simplified := kernel.uf_app('store', [inner.args[0], inner.args[1], t.args[2]])
				atom := a.ensure_atom(t, simplified)!
				a.add_lemma([atom])
			}
		}
	}
	return a.steps.len > before
}

// complete_arrays reports whether the search can be trusted to claim sat:
// every needed instance was built, with nothing dropped by the caps.
fn complete_arrays(a ArrayState) bool {
	return !a.gave_up
}

fn eq_difference(q kernel.TheoryEq) ?kernel.LinearExpr {
	l := kernel.linearize(q.left) or { return none }
	r := kernel.linearize(q.right) or { return none }
	mut coeffs := map[string]int{}
	for k, v in l.coeffs {
		coeffs[k] += v
	}
	for k, v in r.coeffs {
		coeffs[k] -= v
	}
	mut clean := map[string]int{}
	for k, v in coeffs {
		if v != 0 {
			clean[k] = v
		}
	}
	return kernel.LinearExpr{
		coeffs:   clean
		constant: l.constant - r.constant
	}
}

fn linear_matches(x kernel.TheoryAtom, d kernel.LinearExpr) bool {
	mut m := map[string]int{}
	for k, v in x.coeffs {
		if v != 0 {
			m[k] = v
		}
	}
	if x.constant != d.constant || m.len != d.coeffs.len {
		return false
	}
	for k, v in d.coeffs {
		if (m[k] or { 0 }) != v {
			return false
		}
	}
	return true
}

fn neg_linear(d kernel.LinearExpr) kernel.LinearExpr {
	mut m := map[string]int{}
	for k, v in d.coeffs {
		m[k] = -v
	}
	return kernel.LinearExpr{
		coeffs:   m
		constant: -d.constant
	}
}

fn (mut a ArrayState) add_sharing(lits []int) {
	mut sorted := lits.clone()
	sorted.sort()
	mut key := 's'
	for lit in sorted {
		key += ',${lit}'
	}
	if key in a.lemmas {
		return
	}
	if a.lemmas.len > 5000 {
		a.gave_up = true
		return
	}
	a.lemmas[key] = true
	id := a.clauses.len + 1
	a.clauses << lits.clone()
	a.steps << kernel.ProofStep(kernel.SharingStep{
		id:   id
		lits: lits
	})
}

// instantiate_sharing adds Nelson-Oppen lemmas that link equality atoms with
// the arithmetic atoms of their difference. It returns true if it added any.
fn instantiate_sharing(mut a ArrayState, atoms []kernel.TheoryAtom) bool {
	before := a.steps.len
	for q in a.table.clone() {
		diff := eq_difference(q) or { continue }
		mut same := []int{}
		mut opposite := []int{}
		for x in atoms {
			if linear_matches(x, diff) {
				same << x.var_id
			} else if linear_matches(x, neg_linear(diff)) {
				opposite << x.var_id
			}
		}
		for b in same {
			a.add_sharing([-q.var_id, b])
		}
		for b in opposite {
			a.add_sharing([-q.var_id, b])
		}
		for b1 in same {
			for b2 in opposite {
				a.add_sharing([-b1, -b2, q.var_id])
			}
		}
	}
	return a.steps.len > before
}
