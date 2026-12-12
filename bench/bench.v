module main

import time
import vouch

// A small self-contained benchmark harness: it generates formulas, solves them
// in process and prints timings. Run with `v run bench`.

fn main() {
	run_cnf('php(5,4)', php(5, 4))
	run_cnf('php(6,5)', php(6, 5))
	run_cnf('random-3sat n=100', random_3sat(100, 426, 7))
	run_cnf('random-3sat n=150', random_3sat(150, 639, 11))
	run_cnf('random-3sat n=200', random_3sat(200, 852, 13))
	run_smt('bv-comm 8', bv_comm(8))
	run_smt('bv-comm 16', bv_comm(16))
	run_smt('bv-add-zero 16', bv_add_zero(16))
	run_smt('bv-concat-extract 16', bv_concat_extract(16))
}

fn pad(s string, n int) string {
	mut out := s
	for out.len < n {
		out += ' '
	}
	return out
}

fn run_cnf(name string, text string) {
	t0 := time.now()
	res := vouch.solve_cnf(text) or {
		println('${pad(name, 28)} error    ${err}')
		return
	}
	ms := time.since(t0).milliseconds()
	label := match res.status {
		.sat { 'sat' }
		.unsat { 'unsat' }
		.unknown { 'unknown' }
	}
	println('${pad(name, 28)} ${pad(label, 8)} ${ms:6} ms')
}

fn run_smt(name string, text string) {
	t0 := time.now()
	res := vouch.solve_smt(text) or {
		println('${pad(name, 28)} error    ${err}')
		return
	}
	ms := time.since(t0).milliseconds()
	label := match res.status {
		.sat { 'sat' }
		.unsat { 'unsat' }
		.unknown { 'unknown' }
	}
	println('${pad(name, 28)} ${pad(label, 8)} ${ms:6} ms')
}

// php generates the pigeonhole formula for n+1 pigeons in n holes (unsat).
fn php(pigeons int, holes int) string {
	mut next := 1
	mut var := [][]int{len: pigeons}
	for i in 0 .. pigeons {
		for _ in 0 .. holes {
			var[i] << next
			next++
		}
	}
	mut clauses := [][]int{}
	for i in 0 .. pigeons {
		clauses << var[i].clone()
	}
	for j in 0 .. holes {
		for i in 0 .. pigeons {
			for k in i + 1 .. pigeons {
				clauses << [-var[i][j], -var[k][j]]
			}
		}
	}
	mut out := 'p cnf ${next - 1} ${clauses.len}\n'
	for c in clauses {
		for lit in c {
			out += '${lit} '
		}
		out += '0\n'
	}
	return out
}

// random_3sat generates m random 3-clauses over n variables with a small LCG,
// so the output is deterministic.
fn random_3sat(n int, m int, seed int) string {
	mut state := seed
	mut out := 'p cnf ${n} ${m}\n'
	for _ in 0 .. m {
		for k in 0 .. 3 {
			state = (state * 1103515245 + 12345) & 0x7fffffff
			v := state % n + 1
			neg := ((state >> 16) & 1) == 1
			out += if neg { '${-v} ' } else { '${v} ' }
			if k == 2 {
				out += '0\n'
			}
		}
	}
	return out
}

fn bv_comm(w int) string {
	return '(declare-const x (_ BitVec ${w}))
(declare-const y (_ BitVec ${w}))
(assert (not (= (bvadd x y) (bvadd y x))))
'
}

fn bv_add_zero(w int) string {
	return '(declare-const x (_ BitVec ${w}))
(assert (not (= (bvadd x (_ bv0 ${w})) x)))
'
}

fn bv_concat_extract(w int) string {
	h := w / 2
	return '(declare-const x (_ BitVec ${w}))
(assert (not (= (concat ((_ extract ${w - 1} ${h}) x) ((_ extract ${h - 1} 0) x)) x)))
'
}
