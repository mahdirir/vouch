; Reading back what was just written: unsat by read-over-write.
(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const v Int)
(assert (not (= (select (store a i v) i) v)))
(check-sat)
