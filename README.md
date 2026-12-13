# Vouch

An SMT solver with a checked proof kernel, written in V.

The solver proposes; the kernel vouches. Every answer is a certificate that a
small, independent checker re-validates, and an answer the kernel rejects is
withdrawn as `unknown`. One binary, one proof language, no trust in the search.

## Status

Early scaffold (v0.0.1): booleans, bit-vectors, integer arithmetic,
uninterpreted functions and arrays, each with kernel-checked proofs.

- [x] RUP certificate checking (the LRAT core, one checker in the trusted base)
- [x] CDCL engine whose learned clauses are kernel-checked RUP steps
- [x] DIMACS CNF input; `vouch solve` / `vouch check` CLI
- [x] SMT-LIB2 frontend for boolean formulas, with kernel-checked Tseitin encoding
- [x] Bit-blasting and QF_BV core operators (kernel-checked: arithmetic, division, shifts, rotates, signed comparisons, extend/repeat)
- [x] Integer arithmetic with kernel-checked Farkas lemmas: difference logic decided exactly, general linear arithmetic by Fourier-Motzkin (may answer `unknown`)
- [x] Uninterpreted functions (`QF_UF`) with kernel-checked congruence lemmas
- [x] Real arithmetic with strict inequalities and kernel-checked Farkas lemmas (integer-valued expressions; decimal literals not yet)
- [x] Arrays (read-over-write, store-over-store) with kernel-checked axiom lemmas; incomplete (no extensionality yet)
- [x] Incremental scripts: `push` / `pop` and multiple `check-sat`
- [x] V assertion checking with `vcheck` (branches, loops with invariants, inlined or UF-modeled calls)

## Quickstart

```sh
v -o vouch.exe cmd/vouch

vouch solve formula.cnf               # sat + model, or unsat
vouch solve formula.smt2              # same, through the SMT-LIB2 frontend
vouch solve formula.cnf 2> proof.txt   # keep the proof of an unsat answer
vouch check formula.cnf proof.txt      # re-check the proof independently
vouch solve examples/unsat_arith.smt2  # bundled examples: arithmetic, UF, arrays, BV

v test .                              # run the test suite
```

## Library

```v
import vouch

out := vouch.solve_smt('(declare-const p Bool)
(assert (and p (not p)))')!
assert out.status == .unsat
```

The root module also exposes `solve_cnf`, `check_smt_proof` and
`check_cnf_proof`.

## Checking V code

`vcheck` verifies `assert` statements in V code by translating each path to
SMT and discharging it with Vouch. Loops are supported when their invariants
are written as `assert`s directly before them. Simple calls are inlined;
others are modeled as uninterpreted functions:

```sh
v run vcheck vcheck/testdata/sample.v
```

## Layout

```
bench/       benchmark harness
cmd/vouch/   CLI
examples/    runnable SMT-LIB and CNF examples
frontend/    SMT-LIB2 parser, translated into kernel terms
kernel/      trusted proof checker, term language and CNF encoding
sat/         untrusted engine: CDCL over CNF, DIMACS
smt/         SMT driver and theory solvers
vcheck/      assertion checker for a subset of V
```

## Docs

- [PLAN.md](PLAN.md) - phases, gates, success claims, non-goals
- [docs/proofs.md](docs/proofs.md) - certificate formats and the trust model
- [AGENTS.md](AGENTS.md) - rules for agents working in this repo
