; Generic strong-induction step and boundary check for two-move games {a,b}.
; Run with z3; every check-sat should return unsat.
(set-logic QF_NIA)
(set-option :timeout 20000)
(declare-const d Int)
(declare-const n Int)
(declare-const t Int)
(assert (and (>= d 1) (>= n 1) (<= 0 t) (< t d)))
(define-fun a () Int (+ (* n d) t))
(define-fun b () Int (+ a d))
(declare-const q Int)
(declare-const e Int)
(declare-const r Int)
(declare-const j Int)
; j is the unique integer such that a-j*d <= r < a-(j-1)*d.
(define-fun floorPoint ((J Int)) Int (- a (* J d)))
(define-fun normalized ((Q Int) (E Int) (R Int) (J Int)) Bool
  (and (>= Q 0) (or (= E 0) (= E 1)) (<= 0 R) (< R b)
       (>= J 0) (<= (floorPoint J) R) (< R (+ (floorPoint J) d))))
(define-fun heap ((Q Int) (E Int) (R Int)) Int (+ (* (+ (* 2 Q) E) b) R))
(define-fun bonus ((Q Int) (J Int)) Int
  (ite (and (<= J Q) (> (floorPoint J) 0)) (floorPoint J) 0))
(define-fun first ((Q Int) (E Int) (J Int)) Int
  (ite (= E 0) (+ (* Q b) (bonus Q J)) (* (+ Q 1) b)))
(define-fun second ((Q Int) (E Int) (J Int)) Int
  (ite (= E 0) (* Q b) (+ (* Q b) (bonus Q J))))
(assert (normalized q e r j))
(define-fun h () Int (heap q e r))
(define-fun H () Int (+ (* 2 n b) a t))
; Lexicographic test against H=(2n)*b+(a+t). For t=0 all heaps are eligible.
(define-fun before ((Q Int) (E Int) (R Int)) Bool
  (or (= t 0) (< Q n) (and (= Q n) (= E 0) (< R (+ a t)))))
; Normalized legality avoids multiplication in comparisons.
(define-fun legal ((s Int)) Bool (or (> q 0) (= e 1) (>= r s)))
(define-fun carry ((s Int)) Bool (and (= s a) (>= r a)))
(define-fun childQ ((s Int)) Int (ite (carry s) q (ite (= e 0) (- q 1) q)))
(define-fun childE ((s Int)) Int (ite (carry s) e (- 1 e)))
(define-fun childR ((s Int)) Int (ite (carry s) (- r a) (+ r (- b s))))
(define-fun childJ ((s Int)) Int
  (ite (= s b) j (ite (carry s) (ite (< (- r a) t) (+ n 1) n) (- j 1))))
(define-fun own ((s Int)) Int
  (+ s (second (childQ s) (childE s) (childJ s))))
(define-fun other ((s Int)) Int (first (childQ s) (childE s) (childJ s)))
(define-fun childOK ((s Int)) Bool
  (=> (legal s)
      (and (normalized (childQ s) (childE s) (childR s) (childJ s))
           (= (heap (childQ s) (childE s) (childR s)) (- h s)))))
(define-fun bestOK ((s Int) (alt Int)) Bool
  (=> (and (legal s) (or (not (legal alt)) (>= (own s) (own alt))))
      (and (= (own s) (first q e j)) (= (other s) (second q e j)))))
(define-fun boundary () Bool (and (> t 0) (= q n) (= e 0) (= r (+ a t))))
(push)
; Check the normalization, zero-quotient boundary and the legality predicate.
(assert (not (and (= (before q e r) (or (= t 0) (< h H)))
                  (= (legal a) (>= h a)) (= (legal b) (>= h b))
                  (childOK a) (childOK b))))
(check-sat)
(pop)
(push)
; Terminal case and choice of any own-score maximizing move before H.
(assert (before q e r))
(assert (not (and (=> (not (legal a)) (and (= (first q e j) 0) (= (second q e j) 0)))
                  (bestOK a b) (bestOK b a))))
(check-sat)
(pop)
(push)
; At the very first discrepancy both moves tie on own score, but the
; opponent gets exactly t extra after a; both children lie in the proven prefix.
(assert boundary)
(assert (not (and (= h H) (legal a) (legal b)
                  (before (childQ a) (childE a) (childR a))
                  (before (childQ b) (childE b) (childR b))
                  (= (own a) (+ (* n b) a)) (= (own b) (+ (* n b) a))
                  (= (other a) (+ (* n b) t)) (= (other b) (* n b)))))
(check-sat)
(pop)
