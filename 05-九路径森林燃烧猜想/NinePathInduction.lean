import Std

/-! The n = 9 induction for Tan–Teh Conjecture 2.7, with explicit finite
hypotheses. As in NinePaths.SplitAt, a list records the path receiving each
odd number, in descending order. This standalone file uses Lean 4.19.0. -/
set_option warningAsError true

namespace NinePathInduction

abbrev Forest := Fin 9 → Nat

def total (v : Forest) : Nat :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8

def Domain (m : Nat) (v : Forest) : Prop :=
  total v = m*m ∧ ∀ i, 68 ≤ v i

/-- Tan–Teh's B_m(l), with the sentinel m+1 if no t in [1,m] qualifies. -/
def minSlots (m l : Nat) : Nat :=
  ((List.range (m+1)).find? (fun t =>
    decide (0 < t ∧ t % 2 = l % 2 ∧ l ≤ t * (2*m-t)))).getD (m+1)

def Compatible (m : Nat) (v : Forest) : Prop :=
  total (fun i => minSlots m (v i)) ≤ m

def assigned : List (Fin 9) → Fin 9 → Nat
  | [], _ => 0
  | q :: qs, i => (if i = q then 2*qs.length+1 else 0) + assigned qs i

def SplitAt (m : Nat) (v : Forest) : Prop :=
  ∃ qs : List (Fin 9), qs.length = m ∧ ∀ i, assigned qs i = v i

/-- Add the next odd number to path q. -/
def extend (m : Nat) (q : Fin 9) (w : Forest) : Forest :=
  fun i => (if i = q then 2*m+1 else 0) + w i

theorem liftSplit {m : Nat} {w : Forest} (hw : SplitAt m w) (q : Fin 9) :
    SplitAt (m+1) (extend m q w) := by
  obtain ⟨qs, hlen, hs⟩ := hw
  exact ⟨q :: qs, by simp [hlen], fun i => by simp [assigned, extend, hlen, hs]⟩

private theorem total_extend (m : Nat) (q : Fin 9) (w : Forest) :
    total (extend m q w) = total w + (2*m+1) := by
  have cases9 : ∀ i : Fin 9, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide
  rcases cases9 q with h|h|h|h|h|h|h|h|h <;> subst q <;> simp +decide [total, extend] <;> omega

private theorem square_step (m : Nat) :
    (m+1)*(m+1) = m*m + 2*m + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem reduceLong {m : Nat} {v : Forest} (hv : Domain (m+1) v)
    (q : Fin 9) (hq : 68+(2*m+1) ≤ v q) :
    ∃ w : Forest, Domain m w ∧ extend m q w = v := by
  let w : Forest := fun i => if i=q then v i-(2*m+1) else v i
  have he : extend m q w = v := by
    funext i
    by_cases hi : i=q
    · subst i
      simp [w, extend]
      omega
    · simp [w, extend, hi]
  refine ⟨w, ⟨?_, ?_⟩, he⟩
  · have hsum := total_extend m q w
    rw [he] at hsum
    have hs := hv.1
    have hsq := square_step m
    omega
  · intro i
    by_cases hi : i=q
    · subst i
      simp [w]
      omega
    · simpa [w, hi] using hv.2 i

/-- All compatible cases with no path long enough to peel, up to round 36. -/
def CriticalCases : Prop :=
  ∀ m (v : Forest), m ≤ 36 → Domain m v →
    (∀ i, v i ≤ 2*m+66) → Compatible m v → SplitAt m v

/-- A compatible child of an obstructed parent, up to round 36, has a packing. -/
def ObstructedParentExtensions : Prop :=
  ∀ m (w : Forest) (q : Fin 9), m+1 ≤ 36 → Domain m w →
    ¬ Compatible m w → Compatible (m+1) (extend m q w) →
    SplitAt (m+1) (extend m q w)

def NoObstruction36 : Prop := ∀ v : Forest, Domain 36 v → Compatible 36 v


/- The small certificate checks a linear lower bound on the order of a path
with a given slot count, and the parity of that count, at round 36. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem slope_table :
    ∀ a : Fin 26, ∀ b : Fin 30, let l := a.val*30+b.val
      68 ≤ l → l ≤ 752 →
        59 * minSlots 36 l ≤ l+104 ∧ minSlots 36 l % 2 = l % 2 := by
  decide +kernel

private theorem slope_at_36 (l : Nat) (lo : 68 ≤ l) (hi : l ≤ 752) :
    59 * minSlots 36 l ≤ l+104 ∧ minSlots 36 l % 2 = l % 2 := by
  let a : Fin 26 := ⟨l/30, by omega⟩
  let b : Fin 30 := ⟨l%30, Nat.mod_lt _ (by decide)⟩
  have e : a.val*30+b.val = l := by dsimp [a,b]; omega
  have cert := slope_table a b
  dsimp only at cert
  rw [e] at cert
  exact cert lo hi

private theorem total_mod_eq {f g : Forest} (h : ∀ i, f i % 2 = g i % 2) :
    total f % 2 = total g % 2 := by
  have step {x y u v : Nat} (hx : x % 2 = u % 2) (hy : y % 2 = v % 2) :
      (x+y) % 2 = (u+v) % 2 := by
    rw [Nat.add_mod x y, Nat.add_mod u v, hx, hy]
  unfold total
  repeat first | apply step | exact h _

/-- All nine-path forests at round 36 with minimum order 68 meet Tan–Teh's
slot-count condition. The capacities sum to 1296, so each path has order ≤752. -/
theorem noObstructionAt36 : NoObstruction36 := by
  intro v hv
  have hs : total v = 1296 := hv.1
  have n0 := hv.2 0
  have n1 := hv.2 1
  have n2 := hv.2 2
  have n3 := hv.2 3
  have n4 := hv.2 4
  have n5 := hv.2 5
  have n6 := hv.2 6
  have n7 := hv.2 7
  have n8 := hv.2 8
  have hi (i : Fin 9) : v i ≤ 752 := by
    have cases9 : ∀ j : Fin 9, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by decide
    unfold total at hs
    rcases cases9 i with r|r|r|r|r|r|r|r|r <;> subst i <;> omega
  let b : Forest := fun i => minSlots 36 (v i)
  have cert (i : Fin 9) : 59*b i ≤ v i + 104 ∧ b i % 2 = v i % 2 :=
    slope_at_36 (v i) (hv.2 i) (hi i)
  have even := total_mod_eq (fun i => (cert i).2)
  rw [hs] at even
  have bound : 59 * total b ≤ 2232 := by
    have := (cert 0).1
    have := (cert 1).1
    have := (cert 2).1
    have := (cert 3).1
    have := (cert 4).1
    have := (cert 5).1
    have := (cert 6).1
    have := (cert 7).1
    have := (cert 8).1
    unfold total at hs ⊢
    omega
  change total b ≤ 36
  omega

theorem through36 (critical : CriticalCases) (extensions : ObstructedParentExtensions) :
    ∀ m (v : Forest), m ≤ 36 → Domain m v → Compatible m v → SplitAt m v := by
  intro m
  induction m with
  | zero =>
    intro v _ hv _
    have hpos := hv.2 0
    have hsum := hv.1
    simp [total] at hsum
    omega
  | succ m ih =>
    intro v hbound hv hgood
    by_cases hlong : ∃ q : Fin 9, 68+(2*m+1) ≤ v q
    · obtain ⟨q, hq⟩ := hlong
      obtain ⟨w, hw, he⟩ := reduceLong hv q hq
      rw [← he] at hgood ⊢
      by_cases parent : Compatible m w
      · exact liftSplit (ih w (by omega) hw parent) q
      · exact extensions m w q hbound hw parent hgood
    · apply critical (m+1) v hbound hv _ hgood
      intro i
      have hi : ¬ 68+(2*m+1) ≤ v i := fun h => hlong ⟨i,h⟩
      omega

private theorem exceeds_small_totals (k : Nat) :
    9*(2*(35+k)+66) < (35+k)*(35+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs := square_step (35+k)
    change 9*(2*((35+k)+1)+66) < ((35+k)+1)*((35+k)+1)
    omega

private theorem has_long {m : Nat} {v : Forest} (hm : 35 ≤ m+1)
    (hv : Domain (m+1) v) : ∃ q : Fin 9, 68+(2*m+1) ≤ v q := by
  apply Classical.byContradiction
  intro h
  have small (i : Fin 9) : v i ≤ 2*(m+1)+66 := by
    have hi : ¬ 68+(2*m+1) ≤ v i := fun hh => h ⟨i,hh⟩
    omega
  have upper : total v ≤ 9*(2*(m+1)+66) := by
    unfold total
    have := small 0
    have := small 1
    have := small 2
    have := small 3
    have := small 4
    have := small 5
    have := small 6
    have := small 7
    have := small 8
    omega
  have eq : 35 + ((m+1)-35) = m+1 := by omega
  have exceed := exceeds_small_totals ((m+1)-35)
  rw [eq] at exceed
  have hsum := hv.1
  omega

theorem all_from_36 (critical : CriticalCases) (extensions : ObstructedParentExtensions)
    (base : NoObstruction36) (k : Nat) (v : Forest) (hv : Domain (36+k) v) :
    SplitAt (36+k) v := by
  induction k generalizing v with
  | zero => exact through36 critical extensions 36 v (by decide) hv (base v hv)
  | succ k ih =>
    obtain ⟨q, hq⟩ := has_long (m := 36+k) (by omega) hv
    obtain ⟨w, hw, he⟩ := reduceLong hv q hq
    rw [← he]
    exact liftSplit (ih w hw) q

/-- The finite inputs imply the sufficient direction of Conjecture 2.7 for
nine paths, at every round count, assuming the minimum path order is 68. -/
theorem all_rounds (critical : CriticalCases) (extensions : ObstructedParentExtensions)
    (m : Nat) (v : Forest) (hv : Domain m v)
    (hgood : Compatible m v) : SplitAt m v := by
  by_cases h : m ≤ 36
  · exact through36 critical extensions m v h hv hgood
  · have heq : 36 + (m-36) = m := by omega
    exact heq ▸ all_from_36 critical extensions noObstructionAt36 (m-36) v (heq.symm ▸ hv)

end NinePathInduction

#print axioms NinePathInduction.all_rounds
