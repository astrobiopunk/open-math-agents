; Each negated arithmetic claim should be unsatisfiable.
(set-logic QF_NIA)
(declare-const q Int)
(declare-const p Int)
(declare-const h Int)
(declare-const k Int)
(declare-const v Int)
(declare-const m Int)

; If p+1 = kq and ph = qv+1 then h+1 = q(kh-v).
(push)
(assert (= p (- (* k q) 1)))
(assert (= (* p h) (+ (* q v) 1)))
(assert (distinct (+ h 1) (* q (- (* k h) v))))
(check-sat)
(pop)

; Every positive multiple h+1 of q is at least q.
(push)
(assert (and (>= q 5) (> h 0) (= (+ h 1) (* q m))))
(assert (< (+ h 1) q))
(check-sat)
(pop)

; Hence a positive integer equal to 1 modulo q with such a factor p
; is too large to be q+1, q^2+1, or q^2-q+1.
(push)
(assert (and (>= q 5) (>= (+ p 1) (* 2 q)) (>= (+ h 1) q)))
(assert (<= (* p h) (+ (* q q) 1)))
(check-sat)
(pop)
