import Std

namespace TenProblems.Giuga

/-- Integer ceiling of 10^6 / q for positive q. -/
def weight (q : Nat) : Nat := 999999 / q + 1

def allowed (has3 has5 : Bool) (q : Nat) : Bool :=
  q ≥ 3 && (q != 3 || has3) && (q != 5 || has5) &&
    [2, 3, 5, 7, 11, 13, 17, 19].all (fun d => q == d || q % d != 0) &&
    (!has3 || (q-1) % 3 != 0) && (!has5 || (q-1) % 5 != 0)

def cutoff (has5 : Bool) : Nat := if has5 then 443 else 331

def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => partialSum f k + f k

def entries (pick : Nat → Bool) (q : Nat) := if pick q then 1 else 0

def points (pick : Nat → Bool) (q : Nat) := if pick q then weight q else 0

def premium (a b : Bool) (q : Nat) :=
  if allowed a b q then weight q - weight (cutoff b) else 0

def certificate (a b : Bool) :=
  64 * weight (cutoff b) + partialSum (premium a b) (cutoff b)

set_option maxRecDepth 4096 in
theorem four_certificates :
    certificate false false = 995402 ∧ certificate false true = 997840 ∧
    certificate true false = 889583 ∧ certificate true true = 924332 := by decide

private theorem charge_prefix (a b : Bool) (pick : Nat → Bool)
    (admissible : ∀ q, pick q = true → allowed a b q = true) (k : Nat) :
    partialSum (points pick) k ≤
      partialSum (entries pick) k * weight (cutoff b) + partialSum (premium a b) k := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    simp only [partialSum, Nat.add_mul]
    cases h : pick k with
    | false =>
      simp only [points, entries, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.zero_mul] <;> omega
    | true =>
      have ha := admissible k h
      simp only [points, entries, h, ↓reduceIte, Nat.one_mul]
      simp only [premium, ha, ↓reduceIte]
      omega

/-- Arbitrarily large factors cost no more than the charge at the cutoff. -/
private theorem charge_all (a b : Bool) (pick : Nat → Bool)
    (admissible : ∀ q, pick q = true → allowed a b q = true) (r : Nat) :
    partialSum (points pick) (cutoff b + r) ≤
      partialSum (entries pick) (cutoff b + r) * weight (cutoff b) +
      partialSum (premium a b) (cutoff b) := by
  induction r with
  | zero => exact charge_prefix a b pick admissible (cutoff b)
  | succ r ih =>
    change partialSum (points pick) (cutoff b + r) + points pick (cutoff b + r) ≤
      (partialSum (entries pick) (cutoff b + r) + entries pick (cutoff b + r)) *
        weight (cutoff b) + partialSum (premium a b) (cutoff b)
    rw [Nat.add_mul]
    have ht : 0 < cutoff b := by cases b <;> decide
    have hw : weight (cutoff b + r) ≤ weight (cutoff b) :=
      Nat.add_le_add_right (Nat.div_le_div_left (Nat.le_add_right _ _) ht) 1
    cases h : pick (cutoff b + r) <;>
      simp only [points, entries, h, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_mul, Nat.one_mul, Nat.add_zero] <;> omega

/-- Any admissible selection of at most 64 integers has integer weight below 10^6. -/
theorem at_most_64 (a b : Bool) (pick : Nat → Bool)
    (admissible : ∀ q, pick q = true → allowed a b q = true) (r : Nat)
    (small : partialSum (entries pick) (cutoff b + r) ≤ 64) :
    partialSum (points pick) (cutoff b + r) < 1000000 := by
  have h := charge_all a b pick admissible r
  have hs := Nat.mul_le_mul_right (weight (cutoff b)) small
  have limit : certificate a b < 1000000 := by
    obtain ⟨ff, ft, tf, tt⟩ := four_certificates
    cases a <;> cases b <;> omega
  unfold certificate at limit
  omega

end TenProblems.Giuga
