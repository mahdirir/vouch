module kernel

// The trusted core of Vouch: a checker for resolution refutations.
//
// This module stays small and dependency-free. It never imports the solver,
// and no certificate is trusted just because the solver produced it.

// ProofStep is one resolution step: `lits` is derived by resolving the
// clauses `left` and `right` on the variable `pivot`.
pub struct ProofStep {
pub:
	id    int
	lits  []int
	left  int
	right int
	pivot int
}

pub fn (s ProofStep) str() string {
	mut lits := ''
	for i, lit in s.lits {
		if i > 0 {
			lits += ' '
		}
		lits += lit.str()
	}
	return 'derive ${s.id} ${lits} 0 from ${s.left} ${s.right} on ${s.pivot}'
}

pub fn format_steps(steps []ProofStep) string {
	mut out := ''
	for s in steps {
		out += '${s}\n'
	}
	return out
}

// parse_proof reads the line-oriented certificate format:
//   derive <id> <lits...> 0 from <left> <right> on <pivot>
// Lines starting with `#` or `c` are comments.
pub fn parse_proof(text string) ![]ProofStep {
	mut steps := []ProofStep{}
	for line_nr, raw in text.split_into_lines() {
		line := raw.trim_space()
		if line == '' || line.starts_with('#') || line == 'c' || line.starts_with('c ') {
			continue
		}
		toks := line.split(' ').filter(it != '')
		if toks.len < 6 || toks[0] != 'derive' {
			return error('line ${line_nr + 1}: expected "derive <id> <lits...> 0 from <left> <right> on <pivot>"')
		}
		id := toks[1].int()
		mut i := 2
		mut lits := []int{}
		for i < toks.len && toks[i] != '0' {
			lits << toks[i].int()
			i++
		}
		if i >= toks.len {
			return error('line ${line_nr + 1}: missing 0 terminator after literals')
		}
		i++
		if i + 4 >= toks.len || toks[i] != 'from' || toks[i + 3] != 'on' {
			return error('line ${line_nr + 1}: expected "from <left> <right> on <pivot>"')
		}
		steps << ProofStep{
			id:    id
			lits:  lits
			left:  toks[i + 1].int()
			right: toks[i + 2].int()
			pivot: toks[i + 4].int()
		}
	}
	return steps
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

fn same_set(a []int, b []int) bool {
	if a.len != b.len {
		return false
	}
	mut seen := map[int]bool{}
	for x in a {
		seen[x] = true
	}
	for x in b {
		if x !in seen {
			return false
		}
	}
	return true
}

fn var_of(lit int) int {
	return if lit < 0 { -lit } else { lit }
}

// check verifies that `steps` is a resolution refutation of `cnf`: every step
// must be the exact resolvent of two earlier clauses, and the empty clause
// must be derived (or present in the input).
pub fn check(cnf [][]int, steps []ProofStep) !bool {
	mut clauses := map[int][]int{}
	for i, c in cnf {
		clauses[i + 1] = normalize(c)
		if c.len == 0 {
			return true
		}
	}
	for step in steps {
		if step.id <= 0 {
			return error('invalid clause id ${step.id}')
		}
		if step.id in clauses {
			return error('clause id ${step.id} already exists')
		}
		if step.left !in clauses {
			return error('step ${step.id}: unknown parent ${step.left}')
		}
		if step.right !in clauses {
			return error('step ${step.id}: unknown parent ${step.right}')
		}
		left := clauses[step.left]
		right := clauses[step.right]
		pivot := step.pivot
		if pivot == 0 || var_of(pivot) != pivot {
			return error('step ${step.id}: pivot ${pivot} is not a variable')
		}
		left_has_pivot := pivot in left
		right_has_pivot := pivot in right
		if !((left_has_pivot && -pivot in right) || (right_has_pivot && -pivot in left)) {
			return error('step ${step.id}: pivot ${pivot} does not occur with opposite signs in the parents')
		}
		mut resolvent := []int{cap: left.len + right.len}
		for lit in left {
			if (left_has_pivot && lit == pivot) || (!left_has_pivot && lit == -pivot) {
				continue
			}
			resolvent << lit
		}
		for lit in right {
			if (right_has_pivot && lit == pivot) || (!right_has_pivot && lit == -pivot) {
				continue
			}
			resolvent << lit
		}
		resolvent = normalize(resolvent)
		claimed := normalize(step.lits)
		if !same_set(resolvent, claimed) {
			return error('step ${step.id}: claimed clause is not the resolvent')
		}
		clauses[step.id] = claimed
		if claimed.len == 0 {
			return true
		}
	}
	return error('proof does not derive the empty clause')
}
