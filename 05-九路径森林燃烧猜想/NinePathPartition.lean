import NinePathInduction

/-! A checker for odd-capacity partitions using Lean 4.19.0 and Std. -/
set_option warningAsError true

namespace NinePathInduction

/-- A positional split of the available capacities. Equal values, if present,
are still separate occurrences. -/
inductive Cut : List Nat → List Nat → List Nat → Prop
  | nil : Cut [] [] []
  | take : Cut xs left right → Cut (x :: xs) (x :: left) right
  | skip : Cut xs left right → Cut (x :: xs) left (x :: right)

theorem Cut.sum_eq (h : Cut xs left right) : left.sum + right.sum = xs.sum := by
  induction h <;> simp_all <;> omega

/-- Bit i is set when i is obtainable by using each occurrence at most once. -/
def subsetSums : List Nat → Nat
  | [] => 1
  | x :: xs => let sums := subsetSums xs; sums ||| (sums <<< x)

theorem subsetSums_correct (xs : List Nat) (n : Nat) :
    (subsetSums xs).testBit n = true ↔ ∃ left right, Cut xs left right ∧ left.sum = n := by
  induction xs generalizing n with
  | nil =>
    rw [subsetSums, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨[], [], .nil, rfl⟩
    · rintro ⟨left, right, h, hs⟩
      cases h
      simpa using hs.symm
  | cons x xs ih =>
    rw [subsetSums, Nat.testBit_or, Nat.testBit_shiftLeft]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨left, right, hcut, hs⟩ := (ih n).mp h
        exact ⟨left, x :: right, hcut.skip, hs⟩
      · obtain ⟨hle, hbit⟩ := Bool.and_eq_true_iff.mp h
        have hx : x ≤ n := of_decide_eq_true hle
        obtain ⟨left, right, hcut, hs⟩ := (ih (n - x)).mp hbit
        exact ⟨x :: left, right, hcut.take, by simp [hs]; omega⟩
    · rintro ⟨left, right, hcut, hs⟩
      apply Bool.or_eq_true_iff.mpr
      cases hcut with
      | take h =>
        right
        simp only [List.sum_cons] at hs
        exact Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (show x ≤ n by omega), (ih (n - x)).mpr ⟨_, _, h, by omega⟩⟩
      | skip h =>
        left
        exact (ih n).mpr ⟨_, _, h, hs⟩

/-- Truncation to a fixed-width bitset preserves every queried bit in range,
including truncation after each update as in C++. -/
def subsetSumsBounded (width : Nat) : List Nat → Nat
  | [] => 1 &&& (2^width - 1)
  | x :: xs =>
    let sums := subsetSumsBounded width xs
    (sums ||| (sums <<< x)) &&& (2^width - 1)

theorem subsetSumsBounded_bit (width : Nat) (xs : List Nat) (n : Nat) (hn : n < width) :
    (subsetSumsBounded width xs).testBit n = (subsetSums xs).testBit n := by
  induction xs generalizing n with
  | nil => simp [subsetSumsBounded, subsetSums, hn]
  | cons x xs ih =>
    simp only [subsetSumsBounded, subsetSums, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hn, decide_true, Bool.and_true]
    rw [ih n hn]
    rw [ih (n - x) (by omega)]

theorem two_path_complement {xs : List Nat} {a b : Nat}
    (hsum : xs.sum = a + b) (hbit : (subsetSums xs).testBit a = true) :
    ∃ left right, Cut xs left right ∧ left.sum = a ∧ right.sum = b := by
  obtain ⟨left, right, h, hleft⟩ := (subsetSums_correct xs a).mp hbit
  have hright := h.sum_eq
  exact ⟨left, right, h, hleft, by omega⟩

/-- An ordered list of path lengths obtained by repeated disjoint cuts. -/
inductive Partition : List Nat → List Nat → Prop
  | nil : Partition [] []
  | cons : Cut xs left right → left.sum = target → Partition right targets →
      Partition xs (target :: targets)

theorem Cut.allLeft (xs : List Nat) : Cut xs xs [] := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact ih.take

theorem two_path_partition {xs : List Nat} {a b : Nat}
    (hsum : xs.sum = a + b) (hbit : (subsetSums xs).testBit a = true) :
    Partition xs [a, b] := by
  obtain ⟨left, right, h, ha, hb⟩ := two_path_complement hsum hbit
  exact .cons h ha (.cons (Cut.allLeft right) hb .nil)

/-- A mask uses the C++ convention: bit i selects odd capacity 2*i+1. -/
def cutMask (xs : List Nat) (mask : Nat) : List Nat × List Nat :=
  xs.partition (fun x => mask.testBit (x / 2))

theorem cutMask_sound (xs : List Nat) (mask : Nat) :
    Cut xs (cutMask xs mask).1 (cutMask xs mask).2 := by
  simp only [cutMask, List.partition_eq_filter_filter]
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h : mask.testBit (x / 2)
    · simpa [h] using (Cut.skip (x := x) ih)
    · simpa [h] using (Cut.take (x := x) ih)

/-- Odd capacities in the order used by `assigned`. -/
def capacities : Nat → List Nat
  | 0 => []
  | m+1 => (2*m+1) :: capacities m

@[simp] theorem capacities_length (m : Nat) : (capacities m).length = m := by
  induction m <;> simp_all [capacities]

@[simp] theorem capacities_sum (m : Nat) : (capacities m).sum = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [capacities, List.sum_cons, ih, Nat.succ_eq_add_one,
      Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Sum of the capacities paired with label i. -/
def labelledMass : List Nat → List (Fin 9) → Fin 9 → Nat
  | x :: xs, q :: qs, i => (if i = q then x else 0) + labelledMass xs qs i
  | _, _, _ => 0

private theorem Cut.label {xs left right : List Nat} (h : Cut xs left right)
    (q : Fin 9) (labels : List (Fin 9)) (hlen : labels.length = right.length) :
    ∃ qs : List (Fin 9), qs.length = xs.length ∧
      ∀ i, labelledMass xs qs i =
        (if i = q then left.sum else 0) + labelledMass right labels i := by
  induction h generalizing labels with
  | nil =>
    exact ⟨[], rfl, fun i => by simp [labelledMass]⟩
  | @take xs left right x h ih =>
    obtain ⟨qs, hlen', he⟩ := ih labels hlen
    refine ⟨q :: qs, by simp [hlen'], fun i => ?_⟩
    by_cases hi : i = q <;> simp [labelledMass, he, hi, Nat.add_assoc]
  | @skip xs left right x h ih =>
    cases labels with
    | nil => simp at hlen
    | cons p ps =>
      obtain ⟨qs, hlen', he⟩ := ih ps (by simpa using hlen)
      exact ⟨p :: qs, by simp [hlen'], fun i => by
        simp only [labelledMass, he]
        omega⟩

/-- Sum target lengths for a given label. This is invariant under reordering. -/
def targetMass (targets : List (Fin 9 × Nat)) (i : Fin 9) : Nat :=
  (targets.map (fun (q, t) => if i = q then t else 0)).sum

theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all [Nat.add_left_comm]

theorem targetMass_perm {ts us : List (Fin 9 × Nat)} (h : ts.Perm us) (i : Fin 9) :
    targetMass ts i = targetMass us i := by
  exact sum_perm (h.map _)

theorem Partition.label {xs targets : List Nat} (h : Partition xs targets)
    (ts : List (Fin 9 × Nat)) (ht : ts.map Prod.snd = targets) :
    ∃ qs : List (Fin 9), qs.length = xs.length ∧
      ∀ i, labelledMass xs qs i = targetMass ts i := by
  induction h generalizing ts with
  | nil =>
    cases ts
    · exact ⟨[], rfl, fun _ => rfl⟩
    · simp at ht
  | @cons xs left right t targets hc hsum hp ih =>
    cases ts with
    | nil => simp at ht
    | cons entry ts =>
      obtain ⟨he, ht⟩ := List.cons.inj ht
      obtain ⟨labels, hlen, hm⟩ := ih ts ht
      obtain ⟨qs, hlen', hq⟩ := hc.label entry.1 labels hlen
      refine ⟨qs, hlen', fun i => ?_⟩
      rw [hq, hm, hsum, ← he]
      rfl

private theorem labelledMass_capacities (qs : List (Fin 9)) (i : Fin 9) :
    labelledMass (capacities qs.length) qs i = assigned qs i := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [labelledMass, assigned, capacities, ih]

theorem Partition.splitAt {m : Nat} {v : Forest} {ts : List (Fin 9 × Nat)}
    (h : Partition (capacities m) (ts.map Prod.snd))
    (ht : ∀ i, targetMass ts i = v i) : SplitAt m v := by
  obtain ⟨qs, hlen, hmass⟩ := h.label ts rfl
  rw [capacities_length] at hlen
  exact ⟨qs, hlen, fun i => by rw [← labelledMass_capacities, hlen, hmass, ht]⟩

end NinePathInduction

#print axioms NinePathInduction.subsetSums_correct
#print axioms NinePathInduction.subsetSumsBounded_bit
#print axioms NinePathInduction.two_path_complement
#print axioms NinePathInduction.Partition.splitAt
