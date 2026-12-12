module smt

import vouch.kernel

pub enum CheckStatus {
	ok
	conflict
	undecided
}

pub struct CheckResult {
pub:
	status CheckStatus
	lits   []int
	coeffs []int
	ints   map[string]int
}

struct Edge {
	from int
	to   int
	w    int
	lit  int // the atom literal that is false under the model
}

fn undecided_result() CheckResult {
	return CheckResult{
		status: .undecided
		lits:   []int{}
		coeffs: []int{}
		ints:   map[string]int{}
	}
}

// check_theory decides the difference-logic fragment of an atom assignment.
// A negative cycle is a conflict with a Farkas certificate (all coefficients
// 1); shortest-path potentials are an integer model. Anything outside the
// fragment is undecided, never guessed.
pub fn check_theory(atoms []kernel.TheoryAtom, model []int) CheckResult {
	mut node := map[string]int{}
	mut next := 1 // node 0 is the constant zero
	for a in atoms {
		for name in a.coeffs.keys() {
			if name !in node {
				node[name] = next
				next++
			}
		}
	}
	mut edges := []Edge{}
	mut unsupported := false
	for a in atoms {
		val := model[a.var_id]
		if val == 0 {
			return undecided_result()
		}
		lit := if val == 1 { -a.var_id } else { a.var_id }
		names := a.coeffs.keys()
		if names.len == 0 {
			k := a.constant
			if (val == 1 && k > 0) || (val == -1 && k < 1) {
				return CheckResult{
					status: .conflict
					lits:   [lit]
					coeffs: [1]
					ints:   map[string]int{}
				}
			}
			continue
		}
		mut a_node := 0
		mut b_node := 0
		if names.len == 1 {
			c := a.coeffs[names[0]]
			if c != 1 && c != -1 {
				unsupported = true
				continue
			}
			if c == 1 {
				a_node = node[names[0]]
			} else {
				b_node = node[names[0]]
			}
		} else if names.len == 2 {
			c0 := a.coeffs[names[0]]
			c1 := a.coeffs[names[1]]
			if !((c0 == 1 && c1 == -1) || (c0 == -1 && c1 == 1)) {
				unsupported = true
				continue
			}
			if c0 == 1 {
				a_node = node[names[0]]
				b_node = node[names[1]]
			} else {
				a_node = node[names[1]]
				b_node = node[names[0]]
			}
		} else {
			unsupported = true
			continue
		}
		// The atom is x_a - x_b + k <= 0.
		if val == 1 {
			// x_a - x_b <= -k
			edges << Edge{
				from: b_node
				to:   a_node
				w:    -a.constant
				lit:  lit
			}
		} else {
			// x_b - x_a <= k - 1
			edges << Edge{
				from: a_node
				to:   b_node
				w:    a.constant - 1
				lit:  lit
			}
		}
	}
	// Bellman-Ford from a virtual source with zero edges to every node.
	mut dist := []int{len: next}
	mut pred := []int{len: next}
	mut changed := -1
	for _ in 0 .. next {
		changed = -1
		for ei, e in edges {
			if dist[e.to] > dist[e.from] + e.w {
				dist[e.to] = dist[e.from] + e.w
				pred[e.to] = ei
				changed = e.to
			}
		}
		if changed == -1 {
			break
		}
	}
	if changed != -1 {
		// Walk back into the cycle, then collect it.
		mut on_cycle := changed
		for _ in 0 .. next {
			on_cycle = edges[pred[on_cycle]].from
		}
		mut lits := []int{}
		mut coeffs := []int{}
		mut cur := on_cycle
		for {
			ei := pred[cur]
			lits << edges[ei].lit
			coeffs << 1
			cur = edges[ei].from
			if cur == on_cycle {
				break
			}
		}
		return CheckResult{
			status: .conflict
			lits:   lits
			coeffs: coeffs
			ints:   map[string]int{}
		}
	}
	if unsupported {
		return undecided_result()
	}
	mut ints := map[string]int{}
	for name, id in node {
		// Shift so the constant-zero node is 0; differences are preserved.
		ints[name] = dist[id] - dist[0]
	}
	return CheckResult{
		status: .ok
		lits:   []int{}
		coeffs: []int{}
		ints:   ints
	}
}
