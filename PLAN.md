# Vouch plan

## Vision

One binary that solves SMT-LIB goals, emits a certificate for every answer,
and checks that certificate in a small trusted kernel. Usable from V today,
able to verify V programs later.

The solver proposes; the kernel vouches.

## Why this can be better

| | Strengths | Missing |
|---|---|---|
| Z3 | Fast, huge theory portfolio, bindings everywhere | `unsat` is trusted unless the proof is exported elsewhere |
| cvc5 | Open, broad theories, SyGuS, proof production | Still no general proof language; proofs are reconstructed elsewhere |
| Lean | Small trusted kernel, real proof language | No built-in SMT engine |
| **Vouch** | Solver + kernel + proof format in one binary, V-native | Young; small theory coverage at first |

No SMT solver exists in V today (0 repositories on GitHub, nothing in the vpm
registry), so a working V-native solver is already new ground.

## Architecture

```
front ends (CLI, V API, later V AST -> VC)
    |
untrusted engine: DPLL(T), bit-blasting, rewriting, simplex, congruence closure
    |  emits certificates
certificate IR: resolution steps, theory lemmas with checked expansions
    |  check(assertions, certificate)
trusted kernel: small, independent, no unsafe, no engine imports
```

Rules:

- The kernel shares no code with the engine and imports nothing from it.
- A certificate references assertions by id, so a parser bug cannot invent a proof.
- If the kernel rejects, the answer is `unknown`.

## Phases and gates

| Phase | Work | Gate |
|---|---|---|
| Q1 | Foundations: module layout, DIMACS + proof formats, kernel v0 (resolution), DPLL, DP refutation | Kernel accepts every generated proof and rejects every mutated one |
| Q2 | SMT-LIB2 frontend, CNF encoding, kernel checks the encoding | Pinned SMT-LIB benchmarks round-trip; results table committed |
| Q3 | Bit-blasting + QF_BV | Solve a pinned QF_BV slice; every unsat answer checked |
| Q4 | QF_LIA/LRA + EUF: simplex, Farkas certificates, congruence closure | Zero wrong answers in differential testing vs Z3 and cvc5 |
| Q5 | V API, CLI UX, fuzzing, docs, vpm release | Another person can `import vouch` and check a proof |
| Q6 | Hybrid turn: lemma language on the kernel, arrays, quantifiers; stretch: V AST -> VC | A hand-written lemma and an SMT discharge in one file, both checked |

## Success claims (year one)

1. The only SMT pipeline with end-to-end checked proofs in a single binary.
2. Competitive (within ~2x median) on a pinned QF_BV/QF_LIA slice.
3. A first-class V API, with no C dependency for users.

## Known limitations

- The engine is CDCL with watched literals, VSIDS, phase saving, restarts and
  RUP certificates checked by the kernel; clause deletion is not in yet.
- The arithmetic theory decides difference logic exactly. General linear
  arithmetic goes through Fourier-Motzkin with Farkas certificates, so it is
  sound but incomplete on integers: cases that need cuts end in `unknown`,
  never in a wrong answer. Nonlinear terms are rejected.
- `Real` is supported with strict inequalities and decimal literals. Models may
  be rational witnesses (a scaled integer point, verified exactly); a solution
  that needs a denominator above 1024 can still answer `unknown`.
- Next milestones: LRAT deletions for bounded checker memory, a simplex-based
  LIA/LRA solver with cuts, and quantifiers.
- Uninterpreted functions are supported, but sorts are not checked. Equality
  sharing (Nelson-Oppen) covers equality atoms whose arithmetic difference
  atoms exist; other combinations stay unshared.
- Arrays instantiate read-over-write and store-over-store, creating missing
  terms and atoms through definitional certificate steps. Extensionality is not
  implemented, and Int-indexed instances stay `unknown` until arithmetic and UF
  share equalities (Nelson-Oppen).
- Quantifiers: the kernel has quantified terms and capture-avoiding
  substitution. Still missing: a certificate mechanism to declare the atoms
  instantiation creates (arithmetic atoms, not just equalities) and an
  instantiation term universe shared with the engine.
- vcheck (the V front end) handles integer code with `assert`, assignments,
  if/else and `for cond` loops whose invariants are asserts before the loop.
  Straight-line calls are inlined; other calls are modeled as uninterpreted
  functions (sound, incomplete). It does not handle break/continue or sort
  checking yet.

## Non-goals

- Beating Z3 or cvc5 overall.
- A mathlib-scale library.
- Full dependent type theory in v1.

## Benchmarks

Pinned slices, same machine, same timeout, results committed here each phase.

| Date | Slice | Vouch | Z3 | cvc5 | Notes |
|---|---|---|---|---|---|
| 2026-12-13 | php(5,4) / php(6,5) | 3 / 23 ms | n/a | n/a | `v run bench`; both unsat, proofs checked |
| 2026-12-13 | random-3sat n=100 / 150 / 200 | 0.10 / 0.6 / 84 s | n/a | n/a | 4.26 clauses per var |
| 2026-12-13 | bv-comm 8 / 16 | 70 / 318 ms | n/a | n/a | kernel-checked unsat |
| 2026-12-13 | bv-add-zero 16 | 6 ms | n/a | n/a | kernel-checked unsat |

Clause minimization was added after this run: it is a large win on some
instances (3sat n=150: 1.5 s -> 0.6 s), neutral on n=200, and a loss on
bv-comm 16 (218 -> 318 ms). It is kept as a standard technique, with the
mixed numbers recorded honestly.

Z3 and cvc5 are not installed on this machine, so the table is a Vouch-only
baseline for now. Every `unsat` above came with a proof the kernel accepted.
These numbers are after switching hint generation to occurrence-list
propagation; the remaining gap to a mature CDCL is in the search heuristics.

Tried and rejected: LBD-based clause deletion (delete half, then a tuned
third; random-3sat n=200: 96 s without, 163 s then 104 s with) and LBD-driven
restarts (n=150: 0.62 s with fixed restarts, 0.77 s with LBD restarts). Both
were reverted. The cheap heuristics have hit their limit; the next real engine
wins are structural (incremental solving, inprocessing), not more tuning.

## Ranked backlog (research pass)

1. SMT-LIB compatibility: quoted symbols, n-ary `=`, `!` annotations, Int
   `ite`, `get-model`, `push/pop` with multiple `check-sat`, and answering
   `unknown` instead of aborting on unsupported constructs.
2. QF_BV completion: shifts, `udiv/urem/sdiv/srem`, signed comparisons,
   extensions/rotates, wide constants, hash-consing in the blaster.
3. EUF + uninterpreted sorts + a kernel-checked congruence lemma (QF_UF).
4. LRA: simplex over rationals, strict inequalities in Farkas, Real sort.
5. LIA: branch-and-bound split lemmas on top of simplex.
6. Arrays: read-over-write and extensionality, as kernel-checked lemmas.
7. Solver plumbing: real DPLL(T), incremental SAT, resource limits, LRAT
   deletions.
8. Quantifiers: e-matching with kernel-checked instantiation steps.

Suggested order: M1 = 1+2, M2 = 3, M3 = 4+5, M4 = 6, M5 = 8 and 7 by measurement.

## Ideas worth stealing

| Source | What to take |
|---|---|
| Z3 | Tactic framework, model/proof production, SMT-LIB compliance, API design |
| cvc5 | Theory combination, proof reconstruction, rewriting, SyGuS |
| Lean 4 | Small kernel, metavariable elaborator, tactic language |
| Yices2 | Simplex arithmetic, efficient bit-blasting |
| Alt-Ergo + Why3 | VC-generation pipeline |
| Dafny / Boogie | Verifying an imperative language by VC generation |
| F* | Dependent types backed by an SMT solver |
| egg | E-graphs for simplification |
| CaDiCaL / Kissat | Modern CDCL, inprocessing, LRAT proofs |
| Vampire / E | Superposition for quantified goals |
| Alethe / LFSC / Dedukti / SMTCoq | Proof formats and certificate checking across tools |
| Alloy / Kodkod | Bounded model finding via SAT |
