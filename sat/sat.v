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

// Cdcl is a conflict-driven clause-learning solver. Every learned clause is
// recorded as a RUP step, so the kernel can check the whole refutation.
struct Cdcl {
mut:
	clauses    [][]int // index + 1 is the clause id
	assignment []int   // var -> 1 (true), -1 (false), 0 (unassigned)
	level      []int   // var -> decision level
	reason     []int   // var -> clause id that implied it, 0 for decisions
	trail      []int   // assigned literals, in assignment order
	trail_lim  []int   // trail index where each decision level starts
	num_vars   int
	proof      []kernel.RupStep
	conflicts  int
}

fn (mut s Cdcl) assign(lit int, reason int) {
	v := var_of(lit)
	s.assignment[v] = if lit > 0 { 1 } else { -1 }
	s.level[v] = s.trail_lim.len
	s.reason[v] = reason
	s.trail << lit
}

// propagate performs unit propagation over all clauses and returns the id of
// a conflicting clause, or 0. The scan is naive on purpose: correctness first.
fn (mut s Cdcl) propagate() int {
	for {
		mut confl := 0
		mut progressed := false
		for idx, c in s.clauses {
			mut satisfied := false
			mut unassigned := 0
			mut unit := 0
			for lit in c {
				val := s.assignment[var_of(lit)]
				if val == 0 {
					unassigned++
					unit = lit
				} else if (lit > 0 && val == 1) || (lit < 0 && val == -1) {
					satisfied = true
					break
				}
			}
			if satisfied {
				continue
			}
			if unassigned == 0 {
				confl = idx + 1
				break
			}
			if unassigned == 1 {
				s.assign(unit, idx + 1)
				progressed = true
			}
		}
		if confl > 0 {
			return confl
		}
		if !progressed {
			return 0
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
}

// rup_hints replays unit propagation under the negation of `learned` over the
// current clause database and records the clauses used, ending with a conflict.
// The kernel checks this sequence independently, so the hints need not be
// pretty, only valid.
fn (mut s Cdcl) rup_hints(learned []int) []int {
	mut assign := map[int]int{}
	for lit in learned {
		assign[var_of(lit)] = if lit > 0 { -1 } else { 1 }
	}
	mut hints := []int{}
	for {
		mut chosen := 0
		mut unit := 0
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
				chosen = idx + 1
				unit = u
				break
			}
		}
		if chosen == 0 {
			return hints
		}
		hints << chosen
		assign[var_of(unit)] = if unit > 0 { 1 } else { -1 }
	}
	return hints
}

fn (mut s Cdcl) model() []int {
	mut m := []int{len: s.num_vars + 1}
	for v in 1 .. (s.num_vars + 1) {
		m[v] = if s.assignment[v] == 1 { 1 } else { -1 }
	}
	return m
}

pub fn solve(cnf Cnf) SolveResult {
	mv := max_var(cnf.clauses)
	num_vars := if mv > cnf.num_vars { mv } else { cnf.num_vars }
	mut s := Cdcl{
		clauses:    cnf.clauses.clone()
		assignment: []int{len: num_vars + 1}
		level:      []int{len: num_vars + 1}
		reason:     []int{len: num_vars + 1}
		trail:      []int{}
		trail_lim:  []int{}
		num_vars:   num_vars
		proof:      []kernel.RupStep{}
		conflicts:  0
	}
	confl := s.propagate()
	if confl > 0 {
		hints := s.rup_hints([]int{})
		s.proof << kernel.RupStep{
			id:    s.clauses.len + 1
			lits:  []int{}
			hints: hints
		}
		return SolveResult{
			status: .unsat
			model:  []int{}
			proof:  s.proof
		}
	}
	for {
		mut pick := 0
		for v in 1 .. (num_vars + 1) {
			if s.assignment[v] == 0 {
				pick = v
				break
			}
		}
		if pick == 0 {
			return SolveResult{
				status: .sat
				model:  s.model()
				proof:  []kernel.RupStep{}
			}
		}
		s.trail_lim << s.trail.len
		s.assign(pick, 0)
		for {
			c := s.propagate()
			if c == 0 {
				break
			}
			if s.trail_lim.len == 0 {
				hints := s.rup_hints([]int{})
				s.proof << kernel.RupStep{
					id:    s.clauses.len + 1
					lits:  []int{}
					hints: hints
				}
				return SolveResult{
					status: .unsat
					model:  []int{}
					proof:  s.proof
				}
			}
			an := s.analyze(c)
			hints := s.rup_hints(an.learned)
			s.clauses << an.learned.clone()
			id := s.clauses.len
			s.proof << kernel.RupStep{
				id:    id
				lits:  an.learned.clone()
				hints: hints
			}
			s.backtrack(an.btlevel)
			s.assign(an.uip, id)
			s.conflicts++
		}
	}
	return SolveResult{
		status: .unknown
		model:  []int{}
		proof:  []kernel.RupStep{}
	}
}
