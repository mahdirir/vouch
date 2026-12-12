; x is at most 3 but at least 4: unsat, proved by a Farkas lemma.
(declare-const x Int)
(assert (<= x 3))
(assert (>= x 4))
(check-sat)
