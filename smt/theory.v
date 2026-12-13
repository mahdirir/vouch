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
	scale  int = 1 // model values are ints[name] / scale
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
fn check_idl(atoms []kernel.TheoryAtom, model []int) CheckResult {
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
		if val == 0 || a.real {
			// real atoms (strict inequalities) go through Fourier-Motzkin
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

// --- General linear arithmetic (Fourier-Motzkin) ---------------------------

enum FmStatus {
	feasible
	conflict
	gave_up
}

struct FmResult {
	status FmStatus
	cert   map[int]int
	model  map[string]int
	scale  int = 1
}

// Ineq is `sum(coeffs[x] * x) + constant <= 0`, carrying the multipliers of
// the original atom inequalities that produced it.
struct Ineq {
	coeffs   map[string]int
	constant int
	cert     map[int]int
	strict   bool
}

fn ineq_from_atom(a kernel.TheoryAtom, val int) Ineq {
	mut coeffs := map[string]int{}
	mut constant := 0
	mut strict := false
	if val == 1 {
		for name, c in a.coeffs {
			coeffs[name] = c
		}
		constant = a.constant
		strict = a.strict
	} else if a.real {
		// real atom false: e >= 0, that is -e <= 0, strict if the atom was <=
		for name, c in a.coeffs {
			coeffs[name] = -c
		}
		constant = -a.constant
		strict = !a.strict
	} else {
		// integer atom false: e > 0, that is 1 - e <= 0
		for name, c in a.coeffs {
			coeffs[name] = -c
		}
		constant = 1 - a.constant
	}
	mut cert := map[int]int{}
	cert[a.var_id] = 1
	return Ineq{
		coeffs:   coeffs
		constant: constant
		cert:     cert
		strict:   strict
	}
}

fn combine(p Ineq, kp int, n Ineq, kn int) Ineq {
	mut coeffs := map[string]int{}
	for name, c in p.coeffs {
		coeffs[name] += c * kp
	}
	for name, c in n.coeffs {
		coeffs[name] += c * kn
	}
	mut clean := map[string]int{}
	for name, c in coeffs {
		if c != 0 {
			clean[name] = c
		}
	}
	mut cert := map[int]int{}
	for id, c in p.cert {
		cert[id] += c * kp
	}
	for id, c in n.cert {
		cert[id] += c * kn
	}
	return Ineq{
		coeffs:   clean
		constant: p.constant * kp + n.constant * kn
		cert:     cert
		strict:   p.strict || n.strict
	}
}

fn floor_div(a int, b int) int {
	mut q := a / b
	if a % b != 0 && a < 0 {
		q--
	}
	return q
}

fn ceil_div(a int, b int) int {
	mut q := a / b
	if a % b != 0 && a > 0 {
		q++
	}
	return q
}

const fm_big = 1 << 62

fn fm_run(ineqs []Ineq, cap int, scale int) FmResult {
	mut cur := ineqs.clone()
	mut snapshots := [][]Ineq{}
	mut eliminated := []string{}
	for {
		mut names := map[string]bool{}
		for ineq in cur {
			for name in ineq.coeffs.keys() {
				names[name] = true
			}
		}
		if names.len == 0 {
			break
		}
		// Eliminate the variable that creates the fewest new inequalities.
		mut best := ''
		mut best_cost := 0
		for name in names.keys() {
			mut pos := 0
			mut neg := 0
			for ineq in cur {
				c := ineq.coeffs[name] or { 0 }
				if c > 0 {
					pos++
				} else if c < 0 {
					neg++
				}
			}
			cost := pos * neg
			if best == '' || cost < best_cost {
				best = name
				best_cost = cost
			}
		}
		snapshots << cur.clone()
		eliminated << best
		mut pos := []Ineq{}
		mut neg := []Ineq{}
		mut zero := []Ineq{}
		for ineq in cur {
			c := ineq.coeffs[best] or { 0 }
			if c > 0 {
				pos << ineq
			} else if c < 0 {
				neg << ineq
			} else {
				zero << ineq
			}
		}
		mut next := []Ineq{}
		next << zero
		for p in pos {
			for n in neg {
				cp := p.coeffs[best]
				cn := -n.coeffs[best]
				combined := combine(p, cn, n, cp)
				if combined.coeffs.len == 0 {
					if combined.constant > 0 || (combined.constant == 0 && combined.strict) {
						return FmResult{
							status: .conflict
							cert:   combined.cert
							model:  map[string]int{}
						}
					}
					continue
				}
				next << combined
				if next.len > cap {
					return FmResult{
						status: .gave_up
						cert:   map[int]int{}
						model:  map[string]int{}
					}
				}
			}
		}
		cur = next.clone()
	}
	for ineq in cur {
		if ineq.constant > 0 || (ineq.constant == 0 && ineq.strict) {
			return FmResult{
				status: .conflict
				cert:   ineq.cert
				model:  map[string]int{}
			}
		}
	}
	// Back-substitute to get an integer point, if the bounds allow one.
	mut values := map[string]int{}
	for k := eliminated.len - 1; k >= 0; k-- {
		name := eliminated[k]
		mut lo := -fm_big
		mut hi := fm_big
		for ineq in snapshots[k] {
			c := ineq.coeffs[name] or { 0 }
			if c == 0 {
				continue
			}
			mut rest := ineq.constant
			for other, co in ineq.coeffs {
				if other == name {
					continue
				}
				rest += co * (values[other] or { 0 })
			}
			// the model is y = scale * x, so bounds solve c*y + scale*rest
			scaled_rest := rest * scale
			if c > 0 {
				b := if ineq.strict {
					floor_div(-scaled_rest - 1, c)
				} else {
					floor_div(-scaled_rest, c)
				}
				if b < hi {
					hi = b
				}
			} else {
				b := if ineq.strict {
					ceil_div(scaled_rest + 1, -c)
				} else {
					ceil_div(scaled_rest, -c)
				}
				if b > lo {
					lo = b
				}
			}
		}
		if lo > hi {
			return FmResult{
				status: .gave_up
				cert:   map[int]int{}
				model:  map[string]int{}
			}
		}
		values[name] = if lo > -fm_big {
			lo
		} else if hi < fm_big {
			hi
		} else {
			0
		}
	}
	return FmResult{
		status: .feasible
		cert:   map[int]int{}
		model:  values
		scale:  scale
	}
}

// verify_scaled_model checks a candidate y = scale * x exactly against every
// atom, in integers.
fn verify_scaled_model(atoms []kernel.TheoryAtom, model []int, values map[string]int, scale int) bool {
	for a in atoms {
		mut sum := 0
		for name, c in a.coeffs {
			sum += c * (values[name] or { 0 })
		}
		total := sum + scale * a.constant
		if model[a.var_id] == 1 {
			if a.real && a.strict {
				if total >= 0 {
					return false
				}
			} else if total > 0 {
				return false
			}
		} else {
			if a.real {
				if a.strict {
					if total <= 0 {
						return false
					}
				} else if total < 0 {
					return false
				}
			} else if total < 1 {
				return false
			}
		}
	}
	return true
}

fn check_fm(atoms []kernel.TheoryAtom, model []int) CheckResult {
	mut ineqs := []Ineq{}
	mut all_real := true
	for a in atoms {
		val := model[a.var_id]
		if val == 0 {
			return undecided_result()
		}
		if !a.real {
			all_real = false
		}
		ineqs << ineq_from_atom(a, val)
	}
	// An integer witness is tried first; purely real systems may only have a
	// rational one, so retry with scaled denominators and verify exactly.
	mut scales := [1]
	if all_real {
		scales = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
	}
	for scale in scales {
		res := fm_run(ineqs, 3000, scale)
		match res.status {
			.conflict {
				mut lits := []int{}
				mut coeffs := []int{}
				mut ids := res.cert.keys()
				ids.sort()
				for id in ids {
					val := model[id]
					lits << if val == 1 { -id } else { id }
					coeffs << res.cert[id]
				}
				return CheckResult{
					status: .conflict
					lits:   lits
					coeffs: coeffs
					ints:   map[string]int{}
				}
			}
			.feasible {
				if verify_scaled_model(atoms, model, res.model, scale) {
					return CheckResult{
						status: .ok
						lits:   []int{}
						coeffs: []int{}
						ints:   res.model
						scale:  scale
					}
				}
			}
			.gave_up {}
		}
	}
	return undecided_result()
}

// check_theory decides an atom assignment: uninterpreted equalities by
// congruence closure, difference logic exactly, and general linear arithmetic
// via Fourier-Motzkin with Farkas certificates. An integer point is only
// reported when it was found and verified.
pub fn check_theory(atoms []kernel.TheoryAtom, eqs []kernel.TheoryEq, model []int) CheckResult {
	if eqs.len > 0 {
		euf := check_euf(eqs, model)
		if euf.status == .conflict {
			return euf
		}
	}
	res := check_idl(atoms, model)
	if res.status != .undecided {
		return res
	}
	return check_fm(atoms, model)
}

// --- Uninterpreted functions ----------------------------------------------

struct EufEngine {
mut:
	terms  []kernel.Term
	ids    map[string]int
	parent []int
	reason []map[int]bool
}

fn (mut c EufEngine) add(t kernel.Term) int {
	key := kernel.uf_key(t)
	if key in c.ids {
		return c.ids[key]
	}
	id := c.terms.len
	c.terms << t
	c.ids[key] = id
	c.parent << id
	c.reason << map[int]bool{}
	for a in t.args {
		c.add(a)
	}
	return id
}

fn (mut c EufEngine) find(x int) int {
	mut root := x
	for c.parent[root] != root {
		root = c.parent[root]
	}
	mut y := x
	for c.parent[y] != y {
		next := c.parent[y]
		c.parent[y] = root
		y = next
	}
	return root
}

fn (mut c EufEngine) union(a int, b int, why map[int]bool) {
	ra := c.find(a)
	rb := c.find(b)
	if ra == rb {
		return
	}
	mut merged := map[int]bool{}
	for r, _ in c.reason[ra] {
		merged[r] = true
	}
	for r, _ in c.reason[rb] {
		merged[r] = true
	}
	for r, _ in why {
		merged[r] = true
	}
	c.parent[rb] = ra
	c.reason[ra] = merged
}

struct Disequality {
	var_id int
	left   int
	right  int
}

// check_euf closes the assumed equalities under congruence. A violated assumed
// disequality yields a congruence lemma: the negations of the equalities that
// merge its sides, plus the disequality atom itself. Congruence conflicts carry
// no Farkas coefficients.
fn check_euf(eqs []kernel.TheoryEq, model []int) CheckResult {
	mut c := EufEngine{
		ids: map[string]int{}
	}
	mut diseqs := []Disequality{}
	for q in eqs {
		val := model[q.var_id]
		if val == 0 {
			return undecided_result()
		}
		li := c.add(q.left)
		ri := c.add(q.right)
		if val == -1 {
			diseqs << Disequality{
				var_id: q.var_id
				left:   li
				right:  ri
			}
		} else {
			mut why := map[int]bool{}
			why[q.var_id] = true
			c.union(li, ri, why)
		}
	}
	for {
		mut changed := false
		mut sigs := map[string]int{}
		snapshot := c.terms.clone()
		for i, t in snapshot {
			if t.kind != .uf_app {
				continue
			}
			mut sig := t.name + '('
			for a in t.args {
				sig += '${c.find(c.ids[kernel.uf_key(a)])},'
			}
			sig += ')'
			if sig in sigs {
				other := sigs[sig]
				if c.find(other) != c.find(i) {
					mut why := map[int]bool{}
					for k in 0 .. t.args.len {
						ra := c.find(c.ids[kernel.uf_key(snapshot[other].args[k])])
						for r, _ in c.reason[ra] {
							why[r] = true
						}
					}
					c.union(c.find(other), c.find(i), why)
					changed = true
				}
			} else {
				sigs[sig] = i
			}
		}
		if !changed {
			break
		}
	}
	for d in diseqs {
		if c.find(d.left) == c.find(d.right) {
			mut lits := [d.var_id]
			for r, _ in c.reason[c.find(d.left)] {
				lits << -r
			}
			return CheckResult{
				status: .conflict
				lits:   lits
				coeffs: []int{}
				ints:   map[string]int{}
			}
		}
	}
	return CheckResult{
		status: .ok
		lits:   []int{}
		coeffs: []int{}
		ints:   map[string]int{}
	}
}
