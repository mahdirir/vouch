; x + y = y + x for bit-vectors: unsat of the negation.
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (not (= (bvadd x y) (bvadd y x))))
(check-sat)
