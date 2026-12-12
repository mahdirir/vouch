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

// ensure_atom returns the variable naming `l = r`, defining it (with a
// definition step the kernel checks) if it is new.
fn (mut a ArrayState) ensure_atom(l kernel.Term, r kernel.Term) !int {
	key := array_atom_key(l, r)
	if key in a.atom_of {
		return a.atom_of[key]
	}
	li := a.index[kernel.term_key(l)] or {
		return error('array atom references a term outside the universe')
	}
	ri := a.index[kernel.term_key(r)] or {
		return error('array atom references a term outside the universe')
	}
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

// instantiate_arrays adds the array axiom instances that can be built from the
// current term universe. It returns true if it added anything.
fn instantiate_arrays(mut a ArrayState) !bool {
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
				sel := kernel.uf_app('select', [arr, k])
				if kernel.term_key(sel) !in a.index {
					continue
				}
				ik := a.ensure_atom(i, k)!
				eq := a.ensure_atom(t, sel)!
				a.add_lemma([ik, eq])
			}
		}
		if is_store(t) && is_store(t.args[0]) {
			inner := t.args[0]
			if same_term(t.args[1], inner.args[1]) {
				simplified := kernel.uf_app('store', [inner.args[0], inner.args[1], t.args[2]])
				if kernel.term_key(simplified) !in a.index {
					continue
				}
				atom := a.ensure_atom(t, simplified)!
				a.add_lemma([atom])
			}
		}
	}
	return a.steps.len > before
}

// complete_arrays reports whether every axiom instance over the term universe
// could be instantiated. If not, a sat answer would not be trustworthy.
fn complete_arrays(mut a ArrayState) bool {
	if a.gave_up {
		return false
	}
	for t in a.universe {
		if is_select(t) && is_store(t.args[0]) {
			st := t.args[0]
			k := t.args[1]
			if !same_term(k, st.args[1]) {
				sel := kernel.uf_app('select', [st.args[0], k])
				if kernel.term_key(sel) !in a.index {
					return false
				}
			}
		}
		if is_store(t) && is_store(t.args[0]) {
			inner := t.args[0]
			simplified := kernel.uf_app('store', [inner.args[0], inner.args[1], t.args[2]])
			if kernel.term_key(simplified) !in a.index {
				return false
			}
		}
	}
	return true
}
