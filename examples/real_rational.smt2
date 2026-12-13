; 2x = 1 has no integer solution, but x = 1/2 is a witness: sat.
(declare-const x Real)
(assert (= (* 2 x) 1))
(check-sat)
