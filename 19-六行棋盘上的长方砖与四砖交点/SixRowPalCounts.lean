import SixRowCounts

namespace SixRowWords
open Slab
open SixRowCounts (pals pals_spec pals_nodup wrap)

/-- Count actual palindromes from the outer-pair recursion of SixRowCounts. -/
def palCount (n : Nat) (t : Int) : Int :=
  ((pals n).countP (fun w => decide (score none w = t)) : Nat)

theorem palCount_eq (n : Nat) (t : Int) :
    palCount n t = ((selected n t).countP fixed : Int) := by
  simp only [palCount,List.countP_eq_length_filter, Int.ofNat_inj]
  apply List.Perm.length_eq
  apply SixRowCounts.perm_of_nodup
  · exact (pals_nodup _).filter _
  · exact ((words_nodup _).filter _).filter _
  · intro w; simp [selected,words_spec,pals_spec,fixed,and_left_comm,and_comm,and_assoc]

private def endTest (x : Slab) (t : Int) (w : Word) :=
  decide (w.head? = some x ∧ score none w = t)

private def ends (x : Slab) (n : Nat) (t : Int) : Int :=
  ((pals n).countP (endTest x t) : Nat)

private theorem score_wrap (a b : Slab) (xs : Word) (hf : (b::xs).reverse = b::xs) :
    score none (wrap a (b::xs)) = score none (b::xs) + 2*join (some a) (some b) := by
  have hl : (b::xs).getLast? = some b := by
    rw [← List.head?_reverse,hf]; rfl
  change score none (([a] ++ (b::xs)) ++ [a]) = _
  rw [append_score,append_score]
  have ha : score none [a] = 0 := by cases a <;> rfl
  simp [hl,ha,join_symm (some b) (some a)] <;> omega

private theorem count_wrap (a : Slab) (ws : List Word)
    (admissible : ∀ w ∈ ws, w ≠ [] ∧ w.reverse = w) (t : Int) :
    ws.countP (fun w => decide (score none (wrap a w) = t)) =
      ws.countP (endTest A (t-2*join (some a) (some A))) +
      ws.countP (endTest B (t-2*join (some a) (some B))) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw := admissible w (by simp)
    have rec := ih (fun v hv => admissible v (by simp [hv]))
    cases w with
    | nil => simp at hw
    | cons b bs =>
      have hs := score_wrap a b bs hw.2
      by_cases h : score none (wrap a (b::bs)) = t
      · have hit : score none (b::bs) = t-2*join (some a) (some b) := by omega
        cases b <;> simp [List.countP_cons, rec, endTest, h, hit] <;> omega
      · have miss : score none (b::bs) ≠ t-2*join (some a) (some b) := by omega
        cases b <;> simp [List.countP_cons, rec, endTest, h, miss] <;> omega

private theorem admissible {n : Nat} (hn : 0 < n) (w : Word) (hw : w ∈ pals n) :
    w ≠ [] ∧ w.reverse = w := by
  obtain ⟨hs,hf⟩ := (pals_spec _ _).mp hw
  exact ⟨fun e => by subst w; simp [width] at hs; omega, hf⟩

private theorem a_step (n : Nat) (t : Int) :
    ends A (n+7) t = ends A (n+3) (t-2) + ends B (n+3) t := by
  have h := count_wrap A (pals (n+3)) (admissible (by omega)) t
  simp only [ends, pals, List.countP_append, List.countP_map, Int.natCast_add]
  simpa [Function.comp_def, endTest, wrap, join, weight] using congrArg Int.ofNat h

private theorem b_step (n : Nat) (t : Int) :
    ends B (n+7) t = ends A (n+1) t + ends B (n+1) (t-4) := by
  have h := count_wrap B (pals (n+1)) (admissible (by omega)) t
  simp only [ends, pals, List.countP_append, List.countP_map, Int.natCast_add]
  simpa [Function.comp_def, endTest, wrap, join, weight] using congrArg Int.ofNat h

private theorem sum_ends (n : Nat) (t : Int) :
    palCount (n+1) t = ends A (n+1) t + ends B (n+1) t := by
  have aux (l : List Word) (hn : ∀ x ∈ l, x ≠ []) :
      l.countP (fun w => decide (score none w = t)) =
        l.countP (endTest A t) + l.countP (endTest B t) := by
    induction l with
    | nil => rfl
    | cons w ws ih =>
      have h := hn w (by simp)
      have rec := ih (fun x hx => hn x (by simp [hx]))
      cases w with
      | nil => contradiction
      | cons a xs =>
        cases a <;> simp [List.countP_cons, endTest, rec] <;> split <;> omega
  simpa [palCount,ends] using congrArg Int.ofNat
    (aux (pals (n+1)) (fun x hx => (admissible (by omega) x hx).1))


private theorem ends_negative (a : Slab) (n : Nat) (t : Int) (ht : t < 0) :
    ends a n t = 0 := by
  have h (w : Word) : score none w ≠ t := by have := score_nonneg none w; omega
  have f : endTest a t = fun _ => false := by funext w; simp [endTest,h]
  simp [ends,f]

private theorem shiftA (n : Nat) (t : Int) :
    ends A (n+18) t - ends A (n+8) t = ends A (n+14) (t-2) + ends B (n+8) (t-4) := by
  have h := a_step (n+11) t
  have k := b_step (n+7) t
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

private theorem shiftB (n : Nat) (t : Int) :
    ends B (n+18) t - ends B (n+8) t = ends A (n+8) (t-2) + ends B (n+12) (t-4) := by
  have h := b_step (n+11) t
  have k := a_step (n+5) t
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

private theorem zeroA (n : Nat) : ends A (n+18) 0 = ends A (n+8) 0 := by
  have h := shiftA n 0
  rw [ends_negative A _ (0-2) (by decide), ends_negative B _ (0-4) (by decide)] at h
  omega

theorem pal_one_tail (n : Nat) : palCount (n+18) 1 = palCount (n+8) 1 := by
  have h := shiftA n 1
  have k := shiftB n 1
  rw [ends_negative A _ (1-2) (by decide), ends_negative B _ (1-4) (by decide)] at h k
  rw [sum_ends (n+17),sum_ends (n+7)]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem pal_two_tail (n : Nat) :
    palCount (n+28) 2 - 2*palCount (n+18) 2 + palCount (n+8) 2 = 0 := by
  have h := shiftA n 2
  have k := shiftB n 2
  have hh := shiftA (n+10) 2
  have kk := shiftB (n+10) 2
  have minusTwo (i : Nat) : ends B i (-2) = 0 := ends_negative _ _ _ (by decide)
  simp only [Int.reduceSub, minusTwo, Int.add_zero,
    Nat.add_assoc,Nat.reduceAdd] at h k hh kk
  have h0 := zeroA n
  have h6 := zeroA (n+6)
  rw [sum_ends (n+27),sum_ends (n+17),sum_ends (n+7)]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

#print axioms palCount_eq
#print axioms pal_one_tail
#print axioms pal_two_tail

end SixRowWords
