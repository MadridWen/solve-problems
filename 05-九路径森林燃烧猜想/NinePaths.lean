import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Odd-capacity packing for the explicit nine-path obstruction, and the
numerical bounds on critical square instances in the finite reduction. -/

namespace NinePaths

abbrev Slot := Fin 29

def capacity (j : Slot) : ℕ := 2*j.val+1
def mass (l : List Slot) := (l.map capacity).sum

private theorem three_of_77 (l : List Slot) (h : mass l = 77) : 3 ≤ l.length := by
  rcases l with _ | ⟨a,l⟩
  · simp [mass] at h
  rcases l with _ | ⟨b,l⟩
  · simp [mass, capacity] at h
    have := a.isLt
    omega
  rcases l with _ | ⟨c,l⟩
  · simp [mass, capacity] at h
    omega
  simp

private theorem four_of_114 (l : List Slot) (hn : l.Nodup) (h : mass l = 114) :
    4 ≤ l.length := by
  rcases l with _ | ⟨a,l⟩
  · simp [mass] at h
  rcases l with _ | ⟨b,l⟩
  · simp [mass, capacity] at h
    omega
  rcases l with _ | ⟨c,l⟩
  · have hab : a ≠ b := by simpa using hn
    have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have ha := a.isLt
    have hb := b.isLt
    simp [mass, capacity] at h
    omega
  rcases l with _ | ⟨d,l⟩
  · simp [mass, capacity] at h
    omega
  simp

def minimumSlots (n : ℕ) : ℕ := if n = 77 then 3 else if n = 114 then 4 else 0

private theorem required_le (l : List Slot) (hn : l.Nodup) :
    minimumSlots (mass l) ≤ l.length := by
  unfold minimumSlots
  split
  · exact three_of_77 _ ‹_›
  split
  · exact four_of_114 _ hn ‹_›
  exact Nat.zero_le _

private theorem total_required (blocks : List (List Slot)) (hn : blocks.flatten.Nodup) :
    ((blocks.map mass).map minimumSlots).sum ≤ blocks.flatten.length := by
  induction blocks with
  | nil => simp
  | cons l ls ih =>
    change (l ++ ls.flatten).Nodup at hn
    have hd := List.nodup_append.mp hn
    simpa only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      using Nat.add_le_add (required_le l hd.1) (ih hd.2.1)

def exampleLengths : List ℕ := [77,77,77,77,77,114,114,114,114]

/-- All 29 slots occur exactly once, and each block has the prescribed mass. -/
def Packs (lengths : List ℕ) : Prop :=
  ∃ blocks : List (List Slot), blocks.flatten.Perm (List.finRange 29) ∧ blocks.map mass = lengths

theorem example_total : exampleLengths.sum = 29^2 := by decide

/-- The explicit nine paths cannot partition the 29 odd capacities. -/
theorem no_packing : ¬ Packs exampleLengths := by
  rintro ⟨blocks, hperm, hmass⟩
  have hn : blocks.flatten.Nodup := hperm.symm.nodup (List.nodup_finRange 29)
  have hreq := total_required blocks hn
  have hsize : blocks.flatten.length = 29 := by simpa using hperm.length_eq
  rw [hmass, hsize] at hreq
  have he : (exampleLengths.map minimumSlots).sum = 31 := by decide
  omega

/-- The unreduced nine-path square instances have only ten possible values of m. -/
theorem critical_round_bounds (m : ℕ) (lengths : List ℕ) (hn : lengths.length = 9)
    (hs : lengths.sum = m^2) (h : ∀ x ∈ lengths, 78 ≤ x ∧ x ≤ 2*m+76) :
    27 ≤ m ∧ m ≤ 36 := by
  have aux (l : List ℕ) (hl : ∀ x ∈ l, 78 ≤ x ∧ x ≤ 2*m+76) :
      l.length*78 ≤ l.sum ∧ l.sum ≤ l.length*(2*m+76) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := hl x (by simp)
      have hh := ih (fun y hy => hl y (by simp [hy]))
      rw [List.length_cons, List.sum_cons, Nat.succ_mul l.length 78, Nat.succ_mul l.length (2*m+76)]
      omega
  have hh := aux lengths h
  rw [hn, hs] at hh
  constructor
  · by_contra! hn'
    have u : m ≤ 26 := by omega
    have hu := Nat.mul_le_mul u u
    simp only [pow_two] at hh
    omega
  · by_contra! hn'
    have u : 37 ≤ m := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le u
    subst m
    nlinarith [Nat.zero_le (k^2)]

/-- The list records the path receiving each odd capacity, largest capacity first. -/
def assigned : List (Fin 9) → Fin 9 → ℕ
  | [], _ => 0
  | q :: qs, i => (if i = q then 2*qs.length+1 else 0) + assigned qs i

def SplitAt (m : ℕ) (v : Fin 9 → ℕ) : Prop :=
  ∃ qs : List (Fin 9), qs.length = m ∧ ∀ i, assigned qs i = v i

/-- If the ten layers of critical square instances are packable, every square
instance with nine lengths at least 78 is packable. The hypothesis is explicit. -/
theorem reduce_to_critical_layers
    (critical : ∀ m (v : Fin 9 → ℕ), 27 ≤ m → m ≤ 36 → (∑ i, v i) = m^2 →
      (∀ i, 78 ≤ v i ∧ v i ≤ 2*m+76) → SplitAt m v) :
    ∀ m (v : Fin 9 → ℕ), (∑ i, v i) = m^2 → (∀ i, 78 ≤ v i) → SplitAt m v := by
  intro m
  induction m with
  | zero =>
    intro v hsum hmin
    rw [Fin.sum_univ_succ] at hsum
    norm_num at hsum
    have h0 := hmin 0
    omega
  | succ m ih =>
    intro v hsum hmin
    by_cases hlong : ∃ q, 2*(m+1)+77 ≤ v q
    · obtain ⟨q,hq⟩ := hlong
      let w (i : Fin 9) := if i=q then v i-(2*m+1) else v i
      have hwmin (i) : 78 ≤ w i := by
        by_cases hi : i=q
        · subst i
          simp only [w, ite_true]
          omega
        · simpa [w,hi] using hmin i
      have hpoint (i) : v i = w i + (if i=q then 2*m+1 else 0) := by
        by_cases hi : i=q <;> simp [w,hi]
        omega
      have hsplit : (∑ i, v i) = (∑ i, w i) + (2*m+1) := by
        calc
          _ = ∑ i, (w i + (if i=q then 2*m+1 else 0)) :=
            Finset.sum_congr rfl fun i _ => hpoint i
          _ = _ := by simp [Finset.sum_add_distrib]
      have hsq : (m+1)^2 = m^2 + (2*m+1) := by ring
      have hwsum : (∑ i, w i) = m^2 := by omega
      obtain ⟨qs, hlen, hit⟩ := ih w hwsum hwmin
      refine ⟨q::qs, by simp [hlen], ?_⟩
      intro i
      simpa only [assigned, hlen, hit, Nat.add_comm] using (hpoint i).symm
    · have hv (i) : 78 ≤ v i ∧ v i ≤ 2*(m+1)+76 :=
        ⟨hmin i, by by_contra! hh; exact hlong ⟨i, by omega⟩⟩
      have hr := critical_round_bounds (m+1) (List.ofFn v) (by simp)
        (by simpa only [List.sum_ofFn] using hsum) (by
          intro x hx
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
          exact hv i)
      exact critical (m+1) v hr.1 hr.2 hsum hv

end NinePaths

#print axioms NinePaths.no_packing
#print axioms NinePaths.critical_round_bounds

#print axioms NinePaths.reduce_to_critical_layers
