# Vouch

An SMT solver with a checked proof kernel, written in V.

The solver proposes; the kernel vouches. Every answer is a certificate that a
small, independent checker re-validates, and an answer the kernel rejects is
withdrawn as `unknown`. One binary, one proof language, no trust in the search.

## Status

Early scaffold (v0.0.1). The trusted kernel, the first proof-producing engine
and the bit-vector core exist; the remaining SMT theories do not yet.

- [x] Resolution-proof kernel (trusted, independent of the solver)
- [x] RUP certificate checking (the LRAT core)
- [x] CDCL engine whose learned clauses are kernel-checked RUP steps
- [x] DIMACS CNF input; `vouch solve` / `vouch check` CLI
- [x] SMT-LIB2 frontend for boolean formulas, with kernel-checked Tseitin encoding
- [x] Bit-blasting and QF_BV core operators (kernel-checked: arithmetic, shifts, signed comparisons, extend/repeat/rotate)
- [x] Integer arithmetic with kernel-checked Farkas lemmas: difference logic decided exactly, general linear arithmetic by Fourier-Motzkin (may answer `unknown`)
- [x] Uninterpreted functions (`QF_UF`) with kernel-checked congruence lemmas
- [x] Arrays (read-over-write, store-over-store) with kernel-checked axiom lemmas; incomplete (no extensionality yet)
- [x] Incremental scripts: `push` / `pop` and multiple `check-sat`
- [ ] V program verification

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
cmd/vouch/   CLI
frontend/    SMT-LIB2 parser, translated into kernel terms
kernel/      trusted proof checker, term language and CNF encoding
sat/         untrusted engine: DPLL, Davis-Putnam refutation, DIMACS
```

## Docs

- [PLAN.md](PLAN.md) - phases, gates, success claims, non-goals
- [docs/proofs.md](docs/proofs.md) - certificate formats and the trust model
- [AGENTS.md](AGENTS.md) - rules for agents working in this repo
