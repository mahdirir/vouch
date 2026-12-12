# Vouch

An SMT solver with a checked proof kernel, written in V.

The solver proposes; the kernel vouches. Every answer is a certificate that a
small, independent checker re-validates, and an answer the kernel rejects is
withdrawn as `unknown`. One binary, one proof language, no trust in the search.

## Status

Early scaffold (v0.0.1). The trusted kernel and the first proof-producing
engine exist; the SMT theories do not yet.

- [x] Resolution-proof kernel (trusted, independent of the solver)
- [x] DPLL model search and a Davis-Putnam refutation that emits kernel proofs
- [x] DIMACS CNF input; `vouch solve` / `vouch check` CLI
- [ ] SMT-LIB2 frontend
- [ ] Bit-blasting and QF_BV
- [ ] Arithmetic (QF_LIA/LRA) with Farkas certificates
- [ ] V API and V program verification

## Quickstart

```sh
v -o vouch.exe cmd/vouch

vouch solve formula.cnf               # sat + model, or unsat
vouch solve formula.cnf 2> proof.txt   # keep the proof of an unsat answer
vouch check formula.cnf proof.txt      # re-check the proof independently

v test sat                            # run the test suite
```

## Layout

```
cmd/vouch/   CLI
kernel/      trusted proof checker and certificate format
sat/         untrusted engine: DPLL, Davis-Putnam refutation, DIMACS
```

## Docs

- [PLAN.md](PLAN.md) - phases, gates, success claims, non-goals
- [AGENTS.md](AGENTS.md) - rules for agents working in this repo
