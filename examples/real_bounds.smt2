; x is below 3.5 but at least 4: unsat, proved with a strict Farkas lemma.
(declare-const x Real)
(assert (< x 3.5))
(assert (>= x 4))
(check-sat)
