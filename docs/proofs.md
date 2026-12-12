# Proofs in Vouch

Vouch never asks you to trust its search. Every `unsat` answer comes with a
certificate that a small checker re-validates; if the checker rejects it, the
answer is withdrawn as `unknown`.

The checker lives in `kernel/`. It never imports the engine.

## What a certificate is

A certificate is a sequence of numbered proof steps. Each step derives a
clause and adds it to the database for the steps that follow. Clause ids
`1..n` are the input clauses (the CNF, in order); later steps pick fresh ids.

There are two step kinds.

### RUP steps

```
<id> <lits...> 0 <hint ids...> 0
```

The clause `<lits...>` is added if unit propagation derives a conflict from
its negation:

1. Assume every literal of `<lits...>` is false.
2. Take each hinted clause in order. It must be unit (assign its literal) or
   conflicting.
3. Accept only if a hinted clause conflicts.

Every clause a CDCL solver learns is RUP with respect to the clauses used in
conflict analysis, so this checks ordinary SAT search.

### Farkas steps

```
t <id> <coef>:<lit> <coef>:<lit> ... 0
```

This is a lemma of integer linear arithmetic. Each `<coef>` is a positive
integer and each `<lit>` is a literal over an arithmetic atom. The clause being
derived is the disjunction of those literals.

The checker recomputes the linear inequality behind every atom:

- an atom is stored canonically as `sum(c_i * x_i) + k <= 0`,
- `a < b` over integers is normalized to `a - b + 1 <= 0`,
- a positive literal `A` is assumed false, which means `1 - e_A <= 0`,
- a negative literal `not A` is assumed false, which means `e_A <= 0`.

All inequalities are multiplied by their coefficients and summed. The step is
valid only if every variable cancels and the constant is strictly positive -
a contradiction of `0 <= negative`.

A negative cycle in difference constraints, or a Fourier-Motzkin elimination
step, is exactly such a combination, which is why the engine can emit these
lemmas directly.

### Theory lemma steps

Three step kinds carry a theory lemma; their clause is the disjunction of the
listed literals, each of which names an atom.

```
g <id> <lits...> 0
```

A congruence lemma. Assuming every literal false, the equality atoms named by
negative literals are merged, congruence closure runs over the terms, and some
disequality named by a positive literal must end up between congruent terms.

```
r <id> <lits...> 0
```

An array axiom instance: read-over-write (same or different index) or
store-over-store. Extra literals are allowed, since they only weaken it.

```
s <id> <lits...> 0
```

An equality-sharing lemma between an equality atom `A` for `(l = r)` and the
arithmetic atoms for `l - r`:

- `(not A or B)` where `B` is the atom for `±(l - r) <= 0`,
- `(not B1 or not B2 or A)` where `B1` and `B2` are the two opposite
  differences.

This is what keeps the integer view of a term and the uninterpreted view of it
consistent.

### Definition steps

Theory lemmas sometimes need terms and atoms the input never mentions. Two
definitional steps extend the certificate's own world:

```
e <term index> <function> <arg indexes...> 0
d <atom id> <left term index> <right term index> 0
```

`e` appends `function(args)` to the term universe (the index must be exactly
the next one), and `d` names a fresh atom id as the equality of two universe
terms. The atom id must not be an existing variable, and both term indexes must
already exist.

Definitions assert nothing - they only name things - so any model of the
original formula extends to them. That is what lets the engine reason about
terms such as `select(a, j)` that the input never wrote down.

## Worked example

```
(declare-const x Int)
(assert (<= x 3))   ; atom 1: x - 3 <= 0
(assert (>= x 4))   ; atom 2: 4 - x <= 0
```

The atoms conflict. Assuming both atoms true:

```
t 3 1:-1 1:-2 0      ; (x - 3) + (4 - x) = 1 > 0
4  0 1 2 3 0        ; RUP: hints 1 and 2 force the atoms true, 3 conflicts
```

The second step is RUP: hint 1 is the unit clause `(1)`, hint 2 is `(2)`, and
hint 3 is `(-1 or -2)`, which conflicts once both atoms are true.

## Checking a certificate

```sh
vouch solve formula.smt2 2> proof.txt
vouch check formula.smt2 proof.txt
```

`vouch check` re-parses the script, re-encodes it through the kernel (so the
CNF cannot be swapped), and replays every step. It prints `valid` or the first
error.

## What is guaranteed, and what is not

Guaranteed by a `valid` certificate:

- the CNF is the kernel's own Tseitin encoding of the script's assertions,
- every RUP step follows by unit propagation from earlier clauses,
- every Farkas step is a genuine nonnegative combination of the arithmetic
  atoms into a contradiction.

Not guaranteed:

- a `sat` answer is model-verified by the engine but not kernel-checked (yet),
- the SMT-LIB parser is not part of the trusted base; a parsing bug can make
  the kernel verify a different formula than you intended,
- integer arithmetic lemmas go beyond Farkas (e.g. cutting planes) are not
  expressible yet, so some valid problems answer `unknown`.
