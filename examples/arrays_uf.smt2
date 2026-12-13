; Reading a store back at a different, uninterpreted index: unsat.
(declare-sort U 0)
(declare-const a (Array U Int))
(declare-const i U)
(declare-const j U)
(declare-const v Int)
(assert (not (= i j)))
(assert (not (= (select (store a i v) j) (select a j))))
(check-sat)
