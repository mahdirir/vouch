module sat

import vouch.kernel

// The untrusted engine. Its answers are only as good as the certificates the
// kernel accepts, so this module is free to be fast and clever later.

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
	proof  []kernel.ProofStep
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

fn is_tautology(lits []int) bool {
	mut seen := map[int]bool{}
	for lit in lits {
		if -lit in seen {
			return true
		}
		seen[lit] = true
	}
	return false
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

// max_var returns the largest variable mentioned in `clauses`.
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

// solve searches for a model first, and only when that fails does it run the
// proof-producing refutation. An answer without a certificate is `unknown`.
pub fn solve(cnf Cnf) SolveResult {
	mv := max_var(cnf.clauses)
	num_vars := if mv > cnf.num_vars { mv } else { cnf.num_vars }
	for c in cnf.clauses {
		if c.len == 0 {
			return SolveResult{
				status: .unsat
				model:  []int{}
				proof:  []kernel.ProofStep{}
			}
		}
	}
	if model := dpll(cnf.clauses, num_vars) {
		return SolveResult{
			status: .sat
			model:  model
			proof:  []kernel.ProofStep{}
		}
	}
	proof, derived := dp_refute(cnf.clauses)
	if derived {
		return SolveResult{
			status: .unsat
			model:  []int{}
			proof:  proof
		}
	}
	return SolveResult{
		status: .unknown
		model:  []int{}
		proof:  proof
	}
}

fn dpll(clauses [][]int, num_vars int) ?[]int {
	assignment := []int{len: num_vars + 1}
	return dpll_rec(clauses, num_vars, assignment)
}

fn dpll_rec(clauses [][]int, num_vars int, assignment []int) ?[]int {
	mut a := assignment.clone()
	// Unit propagation to a fixpoint.
	for {
		mut changed := false
		for clause in clauses {
			mut unassigned := 0
			mut last := 0
			mut satisfied := false
			for lit in clause {
				v := var_of(lit)
				if a[v] == 0 {
					unassigned++
					last = lit
				} else if (lit > 0 && a[v] == 1) || (lit < 0 && a[v] == -1) {
					satisfied = true
					break
				}
			}
			if satisfied {
				continue
			}
			if unassigned == 0 {
				return none
			}
			if unassigned == 1 {
				v := var_of(last)
				a[v] = if last > 0 { 1 } else { -1 }
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	mut all_satisfied := true
	for clause in clauses {
		mut satisfied := false
		for lit in clause {
			v := var_of(lit)
			if (lit > 0 && a[v] == 1) || (lit < 0 && a[v] == -1) {
				satisfied = true
				break
			}
		}
		if !satisfied {
			all_satisfied = false
			break
		}
	}
	if all_satisfied {
		for v in 1 .. (num_vars + 1) {
			if a[v] == 0 {
				a[v] = -1
			}
		}
		return a
	}
	mut pick := 0
	for v in 1 .. (num_vars + 1) {
		if a[v] == 0 {
			pick = v
			break
		}
	}
	if pick == 0 {
		return none
	}
	a[pick] = 1
	if r := dpll_rec(clauses, num_vars, a) {
		return r
	}
	a[pick] = -1
	if r := dpll_rec(clauses, num_vars, a) {
		return r
	}
	return none
}

// dp_refute eliminates variables Davis-Putnam style. Every resolvent is
// recorded as a kernel proof step, so an empty clause is a checked refutation.
fn dp_refute(clauses [][]int) ([]kernel.ProofStep, bool) {
	mut store := map[int][]int{}
	for i, c in clauses {
		norm := normalize(c)
		if is_tautology(norm) {
			continue
		}
		store[i + 1] = norm
	}
	mut next_id := clauses.len + 1
	mut steps := []kernel.ProofStep{}
	mut active := store.keys()
	active.sort()
	// Eliminate the variable with the fewest resolvents first: Tseitin gate
	// variables are cheap, input variables are expensive.
	for active.len > 0 {
		mut pos_count := map[int]int{}
		mut neg_count := map[int]int{}
		for id in active {
			for lit in store[id] {
				if lit > 0 {
					pos_count[lit]++
				} else {
					neg_count[-lit]++
				}
			}
		}
		mut all := pos_count.keys()
		all << neg_count.keys()
		mut best := 0
		mut best_cost := 0
		for cand in all {
			mut cost := pos_count[cand] * neg_count[cand]
			if pos_count[cand] <= 1 || neg_count[cand] <= 1 {
				// Units and pure literals always simplify the clause set.
				cost = -1
			}
			if best == 0 || cost < best_cost || (cost == best_cost && cand < best) {
				best = cand
				best_cost = cost
			}
		}
		if best == 0 {
			break
		}
		v := best
		mut pos := []int{}
		mut neg := []int{}
		mut others := []int{}
		for id in active {
			lits := store[id]
			if v in lits {
				pos << id
			} else if -v in lits {
				neg << id
			} else {
				others << id
			}
		}
		mut new_ids := []int{}
		for pid in pos {
			for nid in neg {
				mut res := []int{}
				for lit in store[pid] {
					if lit != v {
						res << lit
					}
				}
				for lit in store[nid] {
					if lit != -v {
						res << lit
					}
				}
				res = normalize(res)
				if is_tautology(res) {
					continue
				}
				new_id := next_id
				next_id++
				store[new_id] = res
				steps << kernel.ProofStep{
					id:    new_id
					lits:  res
					left:  pid
					right: nid
					pivot: v
				}
				if res.len == 0 {
					return steps, true
				}
				if steps.len > 50_000 {
					// Give up rather than hang: the caller reports `unknown`.
					return steps, false
				}
				new_ids << new_id
			}
		}
		mut next_active := []int{cap: others.len + new_ids.len}
		next_active << others
		next_active << new_ids
		active = next_active.clone()
	}
	return steps, false
}
