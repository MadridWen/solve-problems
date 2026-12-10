import OddGreedy

/-! A quantitative relative density, using only natural numbers. Position i
denotes the denominator i+4, so every eligible fraction is proper. -/
namespace OddGreedy.Density

def eligible (i : Nat) := decide ((i+4) % 2 = 1 ∧ Nat.gcd 3 (i+4) = 1)
def success (i : Nat) := eligible i && (stopWithin 3 3 (i+4) == some 3)
def prefixCount (p : Nat → Bool) (n : Nat) := (List.range n).countP p

private theorem eligible_period (i : Nat) : eligible (i+30) = eligible i := by
  simp only [eligible, Nat.gcd_rec 3]
  congr 1
  have h2 : (i+30+4) % 2 = (i+4)%2 := by omega
  have h3 : (i+30+4) % 3 = (i+4)%3 := by omega
  rw [h2,h3]

private theorem success_period (i : Nat) : success (i+30) = success i := by
  simp only [success,eligible_period]
  by_cases h : eligible i = true
  · have h' := (eligible_period i).trans h
    simp only [eligible,decide_eq_true_eq] at h h'
    have lo := numerator_three_mod_thirty (i+4) h.1 h.2
    have hi := numerator_three_mod_thirty (i+30+4) h'.1 h'.2
    rw [show (i+30+4)%30=(i+4)%30 by omega] at hi
    by_cases member : (i+4)%30 ∈ threeResidues
    · simp [hi.mpr member,lo.mpr member]
    · have a := mt hi.mp member
      have b := mt lo.mp member
      have aa : (stopWithin 3 3 (i+30+4) == some 3) = false := beq_eq_false_iff_ne.mpr a
      have bb : (stopWithin 3 3 (i+4) == some 3) = false := beq_eq_false_iff_ne.mpr b
      rw [aa,bb]
  · simp [Bool.eq_false_iff.mpr h]

private theorem blocks (p : Nat → Bool) (per : ∀ i, p (i+30) = p i) (k r : Nat) :
    prefixCount p (30*k+r) = k * prefixCount p 30 + prefixCount p r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 30*(k+1)+r=30+(30*k+r) by omega]
    unfold prefixCount
    rw [List.range_add,List.countP_append,List.countP_map]
    have e : (p ∘ (fun x => 30+x)) = p := by funext i; change p (30+i) = p i; rw [Nat.add_comm,per]
    rw [e]
    unfold prefixCount at ih
    rw [ih,Nat.succ_mul]
    omega

theorem exact_blocks (k r : Nat) :
    prefixCount eligible (30*k+r) = 10*k + prefixCount eligible r ∧
    prefixCount success (30*k+r) = 7*k + prefixCount success r := by
  have sizes : prefixCount eligible 30 = 10 ∧ prefixCount success 30 = 7 := by decide
  rw [blocks eligible eligible_period k r,blocks success success_period k r,sizes.1,sizes.2]
  omega

/-- |10 successes − 7 eligible| written in Nat, avoiding signed division. -/
def errorNum (s e : Nat) := (10*s - 7*e) + (7*e - 10*s)

private theorem discrepancy (N : Nat) :
    errorNum (prefixCount success N) (prefixCount eligible N) ≤ 20 := by
  have residual : ∀ r : Fin 30, errorNum (prefixCount success r) (prefixCount eligible r) ≤ 20 := by decide
  have h := exact_blocks (N/30) (N%30)
  rw [Nat.div_add_mod] at h
  have v := residual ⟨N%30, Nat.mod_lt _ (by decide)⟩
  change errorNum (prefixCount success (N%30)) (prefixCount eligible (N%30)) ≤ 20 at v
  unfold errorNum at *
  omega

/-- For every positive m, beyond an explicit threshold the relative frequency
S/E differs from 7/10 by less than 1/m, after clearing the denominators. -/
theorem relative_density {m : Nat} (hm : 0 < m) :
    ∃ threshold, ∀ N ≥ threshold,
      0 < prefixCount eligible N ∧
      m * errorNum (prefixCount success N) (prefixCount eligible N) <
        10 * prefixCount eligible N := by
  refine ⟨30*m, ?_⟩
  intro N hN
  have h := (exact_blocks (N/30) (N%30)).1
  rw [Nat.div_add_mod] at h
  have err := Nat.mul_le_mul_left m (discrepancy N)
  rw [Nat.mul_comm m 20] at err
  omega

end OddGreedy.Density
