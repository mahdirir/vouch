; Equalities are transitive and functions are congruent: unsat.
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(declare-const b U)
(assert (= a b))
(assert (distinct (f a) (f b)))
(check-sat)
