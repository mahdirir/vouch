# AGENTS.md

Vouch is an SMT solver with a checked proof kernel, in V. The solver proposes;
the kernel vouches.

## Read first

- README.md - what it is and how to run it.
- PLAN.md - phases, gates, non-goals. Don't add scope that isn't there without asking.

## Commands

- Build: `v -o vouch.exe cmd/vouch`
- Test: `v test sat` and `v test frontend`
- Format: `v fmt -w .`

## Invariants (never break)

- kernel/ never imports sat/, frontend/ or any engine code. It is the trusted base.
- kernel/ has no `unsafe`, no C interop, and no dependency outside the stdlib.
- Every solver answer is a certificate: sat carries a model, unsat carries proof
  steps the kernel accepts.
- An answer the kernel rejects is `unknown`, never sat or unsat.
- Every new kernel rule lands with a valid test and an invalid test that must be
  rejected.
- No performance claim without updating the benchmark table in PLAN.md, on the
  same machine and with the same timeout.

## Layout

- kernel/ - trusted checker, certificate format, term language and Tseitin encoding.
- frontend/ - SMT-LIB2 parsing, translated into kernel terms.
- sat/ - untrusted engine: DPLL search, Davis-Putnam proof-producing refutation,
  DIMACS parsing.
- cmd/vouch/ - CLI.

## Style

- Run `v fmt` before committing; V indents with tabs.
- Use `!` result types; don't swallow errors with an empty `or {}`.
- Keep the kernel small: clarity over cleverness.
