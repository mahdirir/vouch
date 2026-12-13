module sat

import vouch.kernel

// The untrusted engine. Its answers are only as good as the certificates the
// kernel accepts, so it is free to be fast and clever.

pub enum Status {
	sat
	unsat
	unknown
}

pub struct Cnf {
pub:
	num_vars int
	clauses  [][]int
}

pub struct SolveResult {
pub:
	status Status
	model  []int
	proof  []kernel.RupStep
}

fn var_of(lit int) int {
	return if lit < 0 { -lit } else { lit }
}

fn normalize(lits []int) []int {
	mut seen := map[int]bool{}
	mut out := []int{cap: lits.len}
	for lit in lits {
		if lit == 0 || lit in seen {
			continue
		}
		seen[lit] = true
		out << lit
	}
	return out
}

pub fn max_var(clauses [][]int) int {
	mut m := 0
	for c in clauses {
		for lit in c {
			v := var_of(lit)
			if v > m {
				m = v
			}
		}
	}
	return m
}

// parse_dimacs reads the classic DIMACS CNF format:
//   p cnf <vars> <clauses>
//   <lit> ... 0
pub fn parse_dimacs(text string) !Cnf {
	mut num_vars := 0
	mut clauses := [][]int{}
	mut current := []int{}
	mut header_seen := false
	for line_nr, raw in text.split_into_lines() {
		line := raw.trim_space()
		if line == '' || line.starts_with('c') {
			continue
		}
		if line.starts_with('p') {
			toks := line.split(' ').filter(it != '')
			if toks.len < 4 || toks[1] != 'cnf' {
				return error('line ${line_nr + 1}: expected "p cnf <vars> <clauses>"')
			}
			num_vars = toks[2].int()
			header_seen = true
			continue
		}
		if !header_seen {
			return error('line ${line_nr + 1}: clause before header')
		}
		for tok in line.split(' ').filter(it != '') {
			lit := tok.int()
			if lit == 0 {
				clauses << current
				current = []
			} else {
				current << lit
			}
		}
	}
	if current.len > 0 {
		return error('unterminated clause (missing 0)')
	}
	return Cnf{
		num_vars: num_vars
		clauses:  clauses
	}
}

fn lit_index(lit int) int {
	return 2 * var_of(lit) + if lit < 0 { 1 } else { 0 }
}

fn unknown_result() SolveResult {
	return SolveResult{
		status: .unknown
		model:  []int{}
		proof:  []kernel.RupStep{}
	}
}

// Cdcl is a conflict-driven clause-learning solver with two watched literals
// per clause, VSIDS branching, phase saving and restarts. Every learned clause
// is recorded as a RUP step, so the kernel can check the whole refutation.
struct Cdcl {
mut:
	clauses    [][]int
	watches    [][]int // lit_index(lit) -> clauses watching lit
	occ        [][]int // lit_index(lit) -> clauses containing lit
	assignment []int   // var -> 1 (true), -1 (false), 0 (unassigned)
	level      []int   // var -> decision level
	reason     []int   // var -> clause id that implied it, 0 for decisions
	trail      []int   // assigned literals, in assignment order
	trail_lim  []int   // trail index where each decision level starts
	qhead      int
	num_vars   int
	proof      []kernel.RupStep
	conflicts  int
	activity   []f64
	phase      []int // saved polarity: 1 = true, -1 = false
	var_inc    f64
	restart_at int
	ok         bool
}

fn (mut s Cdcl) value(lit int) int {
	val := s.assignment[var_of(lit)]
	if val == 0 {
		return 0
	}
	if (lit > 0 && val == 1) || (lit < 0 && val == -1) {
		return 1
	}
	return -1
}

fn (mut s Cdcl) assign(lit int, reason int) {
	v := var_of(lit)
	s.assignment[v] = if lit > 0 { 1 } else { -1 }
	s.level[v] = s.trail_lim.len
	s.reason[v] = reason
	s.phase[v] = s.assignment[v]
	s.trail << lit
}

fn (mut s Cdcl) enqueue(lit int, reason int) bool {
	if s.assignment[var_of(lit)] != 0 {
		return s.value(lit) == 1
	}
	s.assign(lit, reason)
	return true
}

// propagate performs watched-literal unit propagation and returns the id of
// a conflicting clause, or 0.
fn (mut s Cdcl) propagate() int {
	for s.qhead < s.trail.len {
		p := s.trail[s.qhead]
		s.qhead++
		pi := lit_index(-p)
		ws := s.watches[pi]
		mut new_ws := []int{cap: ws.len}
		mut confl := 0
		mut i := 0
		for i < ws.len {
			cid := ws[i]
			i++
			mut c := s.clauses[cid - 1]
			if c[0] == -p {
				tmp := c[0]
				c[0] = c[1]
				c[1] = tmp
			}
			if c[1] != -p {
				// stale watch entry
				s.clauses[cid - 1] = c
				continue
			}
			first := c[0]
			if s.value(first) == 1 {
				new_ws << cid
				s.clauses[cid - 1] = c
				continue
			}
			mut moved := false
			for k in 2 .. c.len {
				if s.value(c[k]) != -1 {
					c[1] = c[k]
					c[k] = -p
					s.watches[lit_index(c[1])] << cid
					s.clauses[cid - 1] = c
					moved = true
					break
				}
			}
			if moved {
				continue
			}
			new_ws << cid
			s.clauses[cid - 1] = c
			if s.value(first) == -1 {
				confl = cid
				break
			}
			s.assign(first, cid)
		}
		for i < ws.len {
			new_ws << ws[i]
			i++
		}
		s.watches[pi] = new_ws
		if confl > 0 {
			s.qhead = s.trail.len
			return confl
		}
	}
	return 0
}

fn resolve(a []int, b []int, pivot_var int) []int {
	mut out := []int{cap: a.len + b.len}
	for lit in a {
		if var_of(lit) != pivot_var {
			out << lit
		}
	}
	for lit in b {
		if var_of(lit) != pivot_var {
			out << lit
		}
	}
	return normalize(out)
}

struct Analysis {
	learned []int
	btlevel int
	uip     int
}

fn (mut s Cdcl) bump(v int) {
	s.activity[v] += s.var_inc
	if s.activity[v] > 1e100 {
		for i in 0 .. s.activity.len {
			s.activity[i] /= 1e100
		}
		s.var_inc /= 1e100
	}
}

// analyze performs first-UIP conflict analysis: resolve the conflict clause
// with the reasons of the latest assigned literals until one literal from the
// current level remains (the UIP). That literal is the asserting one.
fn (mut s Cdcl) analyze(confl int) Analysis {
	cur_level := s.trail_lim.len
	mut seen := map[int]bool{}
	mut counter := 0
	mut lower := []int{}
	mut cur := s.clauses[confl - 1]
	mut idx := s.trail.len - 1
	for lit in cur {
		v := var_of(lit)
		if seen[v] || s.level[v] == 0 {
			continue
		}
		seen[v] = true
		s.bump(v)
		if s.level[v] == cur_level {
			counter++
		} else {
			lower << lit
		}
	}
	mut uip := 0
	for counter > 0 {
		for idx >= 0 && !seen[var_of(s.trail[idx])] {
			idx--
		}
		p := s.trail[idx]
		idx--
		seen[var_of(p)] = false
		counter--
		if counter == 0 {
			uip = -p
			break
		}
		r := s.reason[var_of(p)]
		cur = resolve(cur, s.clauses[r - 1], var_of(p))
		for lit in cur {
			v := var_of(lit)
			if seen[v] || s.level[v] == 0 {
				continue
			}
			seen[v] = true
			s.bump(v)
			if s.level[v] == cur_level {
				counter++
			} else {
				lower << lit
			}
		}
	}
	mut learned := []int{cap: lower.len + 1}
	learned << uip
	for lit in lower {
		learned << lit
	}
	learned = normalize(learned)
	learned = s.minimize(learned)
	mut btlevel := 0
	for lit in learned {
		l := s.level[var_of(lit)]
		if l > btlevel && l < cur_level {
			btlevel = l
		}
	}
	return Analysis{
		learned: learned
		btlevel: btlevel
		uip:     uip
	}
}

// minimize drops literals whose reason chains end only in other clause
// literals or level-0 assignments, which shortens every learned clause.
fn (mut s Cdcl) minimize(learned []int) []int {
	if learned.len <= 1 {
		return learned
	}
	mut in_clause := map[int]bool{}
	for lit in learned {
		in_clause[var_of(lit)] = true
	}
	mut out := []int{cap: learned.len}
	out << learned[0]
	for i in 1 .. learned.len {
		if !s.redundant(learned[i], in_clause) {
			out << learned[i]
		}
	}
	return out
}

fn (mut s Cdcl) redundant(lit int, in_clause map[int]bool) bool {
	mut seen := map[int]bool{}
	for v, _ in in_clause {
		seen[v] = true
	}
	mut stack := [lit]
	for stack.len > 0 {
		p := stack.pop()
		reason := s.reason[var_of(p)]
		if reason == 0 {
			return false
		}
		clause := s.clauses[reason - 1]
		for q in clause {
			v := var_of(q)
			if seen[v] || s.level[v] == 0 {
				continue
			}
			if s.reason[v] == 0 {
				return false
			}
			stack << q
			seen[v] = true
		}
	}
	return true
}

fn (mut s Cdcl) backtrack(level int) {
	if s.trail_lim.len <= level {
		return
	}
	start := s.trail_lim[level]
	for i in start .. s.trail.len {
		v := var_of(s.trail[i])
		s.assignment[v] = 0
		s.level[v] = 0
		s.reason[v] = 0
	}
	s.trail = s.trail[..start]
	s.trail_lim = s.trail_lim[..level]
	s.qhead = s.trail.len
}

// rup_hints replays unit propagation under the negation of `learned` over the
// current clause database and records the clauses used, ending with a conflict.
// The kernel checks this sequence independently, so the hints need not be
// pretty, only valid.
//
// Clauses are reached through the occurrence lists, so the replay only touches
// clauses whose literals actually got falsified.
fn (mut s Cdcl) rup_hints(learned []int) ?[]int {
	mut assign := map[int]int{}
	for lit in learned {
		assign[var_of(lit)] = if lit > 0 { -1 } else { 1 }
	}
	mut hints := []int{}
	mut queue := []int{}
	// Seed with unit clauses and immediate conflicts.
	for idx, c in s.clauses {
		mut unassigned := 0
		mut u := 0
		mut satisfied := false
		for lit in c {
			val := assign[var_of(lit)] or { 0 }
			if val == 0 {
				unassigned++
				u = lit
			} else if (lit > 0 && val == 1) || (lit < 0 && val == -1) {
				satisfied = true
				break
			}
		}
		if satisfied {
			continue
		}
		if unassigned == 0 {
			hints << idx + 1
			return hints
		}
		if unassigned == 1 {
			hints << idx + 1
			assign[var_of(u)] = if u > 0 { 1 } else { -1 }
			queue << u
		}
	}
	mut q := 0
	for q < queue.len {
		lit := queue[q]
		q++
		for cid in s.occ[lit_index(-lit)] {
			c := s.clauses[cid - 1]
			mut unassigned := 0
			mut u := 0
			mut satisfied := false
			for l in c {
				val := assign[var_of(l)] or { 0 }
				if val == 0 {
					unassigned++
					u = l
				} else if (l > 0 && val == 1) || (l < 0 && val == -1) {
					satisfied = true
					break
				}
			}
			if satisfied {
				continue
			}
			if unassigned == 0 {
				hints << cid
				return hints
			}
			if unassigned == 1 {
				hints << cid
				assign[var_of(u)] = if u > 0 { 1 } else { -1 }
				queue << u
			}
		}
	}
	return none
}

fn (mut s Cdcl) add_learned(c []int) int {
	s.clauses << c.clone()
	id := s.clauses.len
	if c.len >= 2 {
		s.watches[lit_index(c[0])] << id
		s.watches[lit_index(c[1])] << id
	}
	for lit in c {
		s.occ[lit_index(lit)] << id
	}
	return id
}

fn (mut s Cdcl) pick_branch() int {
	mut best := 0
	mut best_act := -1.0
	for v in 1 .. (s.num_vars + 1) {
		if s.assignment[v] != 0 {
			continue
		}
		if s.activity[v] > best_act {
			best_act = s.activity[v]
			best = v
		}
	}
	if best == 0 {
		return 0
	}
	return if s.phase[best] == -1 { -best } else { best }
}

fn (mut s Cdcl) verify_model() bool {
	for c in s.clauses {
		mut satisfied := false
		for lit in c {
			if s.value(lit) == 1 {
				satisfied = true
				break
			}
		}
		if !satisfied {
			return false
		}
	}
	return true
}

fn (mut s Cdcl) model() []int {
	mut m := []int{len: s.num_vars + 1}
	for v in 1 .. (s.num_vars + 1) {
		m[v] = if s.assignment[v] == 1 { 1 } else { -1 }
	}
	return m
}

fn (mut s Cdcl) emit_empty(hints []int) {
	s.proof << kernel.RupStep{
		id:    s.clauses.len + 1
		lits:  []int{}
		hints: hints
	}
}

pub fn solve(cnf Cnf) SolveResult {
	mv := max_var(cnf.clauses)
	num_vars := if mv > cnf.num_vars { mv } else { cnf.num_vars }
	mut s := Cdcl{
		clauses:    [][]int{}
		watches:    [][]int{len: 2 * (num_vars + 1)}
		occ:        [][]int{len: 2 * (num_vars + 1)}
		assignment: []int{len: num_vars + 1}
		level:      []int{len: num_vars + 1}
		reason:     []int{len: num_vars + 1}
		trail:      []int{}
		trail_lim:  []int{}
		qhead:      0
		num_vars:   num_vars
		proof:      []kernel.RupStep{}
		conflicts:  0
		activity:   []f64{len: num_vars + 1}
		phase:      []int{len: num_vars + 1}
		var_inc:    1.0
		restart_at: 100
		ok:         true
	}
	for c in cnf.clauses {
		norm := normalize(c)
		s.clauses << norm
		id := s.clauses.len
		if norm.len == 0 {
			s.ok = false
		} else if norm.len == 1 {
			if !s.enqueue(norm[0], id) {
				s.ok = false
			}
		} else {
			s.watches[lit_index(norm[0])] << id
			s.watches[lit_index(norm[1])] << id
		}
		for lit in norm {
			s.occ[lit_index(lit)] << id
		}
	}
	if !s.ok {
		hints := s.rup_hints([]int{}) or { return unknown_result() }
		s.emit_empty(hints)
		return SolveResult{
			status: .unsat
			model:  []int{}
			proof:  s.proof
		}
	}
	for {
		c := s.propagate()
		if c > 0 {
			s.conflicts++
			if s.trail_lim.len == 0 {
				hints := s.rup_hints([]int{}) or { return unknown_result() }
				s.emit_empty(hints)
				return SolveResult{
					status: .unsat
					model:  []int{}
					proof:  s.proof
				}
			}
			an := s.analyze(c)
			s.backtrack(an.btlevel)
			hints := s.rup_hints(an.learned) or { return unknown_result() }
			id := s.add_learned(an.learned)
			s.proof << kernel.RupStep{
				id:    id
				lits:  an.learned.clone()
				hints: hints
			}
			if !s.enqueue(an.uip, id) {
				return unknown_result()
			}
			s.var_inc *= 1.0 / 0.95
			if s.conflicts >= s.restart_at {
				s.backtrack(0)
				s.restart_at = s.conflicts + 100
			}
		} else {
			lit := s.pick_branch()
			if lit == 0 {
				if s.verify_model() {
					return SolveResult{
						status: .sat
						model:  s.model()
						proof:  []kernel.RupStep{}
					}
				}
				return unknown_result()
			}
			s.trail_lim << s.trail.len
			s.enqueue(lit, 0)
		}
	}
	return unknown_result()
}
