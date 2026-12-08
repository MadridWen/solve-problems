import NinePathPartition

/-! Independent replay of individual partitions and shared sorted regions. -/
set_option warningAsError true

namespace NinePathInduction

/-- Check a mask against the currently available capacities and the target.
Rebuilding the mask from selected slots rejects bits outside the available set. -/
def checkedCut (xs : List Nat) (target mask : Nat) : Option (List Nat) :=
  let parts := cutMask xs mask
  if parts.1.sum == target &&
     parts.1.foldl (fun bits x => bits ||| (1 <<< (x / 2))) 0 == mask
  then some parts.2 else none

theorem checkedCut_sound {xs : List Nat} {target mask : Nat} {right : List Nat}
    (h : checkedCut xs target mask = some right) : ∃ left, Cut xs left right ∧ left.sum = target := by
  dsimp only [checkedCut] at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    cases h
    exact ⟨_, cutMask_sound xs mask, hs.1⟩
  · contradiction

/-- One integer per path, in target order. The checker consumes each capacity
once and rejects extra masks, missing masks and leftover capacities. -/
def checkPartition (xs targets masks : List Nat) : Bool :=
  match targets, masks with
  | [], [] => xs.isEmpty
  | t :: ts, mask :: ms =>
    match checkedCut xs t mask with
    | some rest => checkPartition rest ts ms
    | none => false
  | _, _ => false

theorem checkPartition_sound {xs targets masks : List Nat}
    (h : checkPartition xs targets masks = true) : Partition xs targets := by
  induction targets generalizing xs masks with
  | nil =>
    cases masks <;> simp [checkPartition] at h
    subst xs
    exact .nil
  | cons t ts ih =>
    cases masks with
    | nil => simp [checkPartition] at h
    | cons mask ms =>
      simp only [checkPartition] at h
      split at h
      · rename_i rest he
        obtain ⟨left, hc, hs⟩ := checkedCut_sound he
        exact .cons hc hs (ih h)
      · contradiction

theorem checkPartition_splitAt {m : Nat} {v : Forest} {ts : List (Fin 9 × Nat)}
    {masks : List Nat}
    (h : checkPartition (capacities m) (ts.map Prod.snd) masks = true)
    (ht : ∀ i, targetMass ts i = v i) : SplitAt m v :=
  (checkPartition_sound h).splitAt ht

/-- Read masks for a fixed prefix, leaving the remaining capacities for a
shared region. Unlike checkPartition, the final residual mask may be nonempty. -/
def checkPrefix (xs targets masks : List Nat) : Option (List Nat) :=
  match targets, masks with
  | [], [] => some xs
  | t :: ts, mask :: ms => do
    let rest ← checkedCut xs t mask
    checkPrefix rest ts ms
  | _, _ => none

theorem checkPrefix_sound {xs targets masks rest : List Nat}
    (h : checkPrefix xs targets masks = some rest) :
    rest.sum + targets.sum = xs.sum ∧
      ∀ goals, Partition rest goals → Partition xs (targets ++ goals) := by
  induction targets generalizing xs masks with
  | nil =>
    cases masks <;> simp [checkPrefix] at h
    subst xs
    exact ⟨by simp, fun _ hp => hp⟩
  | cons t ts ih =>
    cases masks with
    | nil => simp [checkPrefix] at h
    | cons mask ms =>
      simp only [checkPrefix] at h
      cases he : checkedCut xs t mask with
      | none => simp [he] at h
      | some right =>
        obtain ⟨left, hcut, ht⟩ := checkedCut_sound he
        obtain ⟨hs, hp⟩ := ih (by simpa [he] using h)
        have hm := hcut.sum_eq
        exact ⟨by simp only [List.sum_cons]; omega, fun goals hg => .cons hcut ht (hp goals hg)⟩

structure SortedGoals (k lo hi mass : Nat) (goals : List Nat) : Prop where
  length_eq : goals.length = k
  sum_eq : goals.sum = mass
  ordered : goals.Pairwise (· ≤ ·)
  bounds : ∀ x ∈ goals, lo ≤ x ∧ x ≤ hi

/-- All feasible first values must lie in this interval. -/
def firstChoices (k lo hi mass : Nat) : List Nat :=
  let low := max lo (mass - (k-1)*hi)
  let high := min hi (mass/k)
  List.range' low (high + 1 - low)

private theorem sum_bounds (ys : List Nat) (lo hi : Nat)
    (h : ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi) :
    ys.length * lo ≤ ys.sum ∧ ys.sum ≤ ys.length * hi := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    have hb := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem SortedGoals.head_mem {x : Nat} {ys : List Nat}
    (h : SortedGoals (k+1) lo hi mass (x :: ys)) :
    x ∈ firstChoices (k+1) lo hi mass := by
  have hlen : ys.length = k := by simpa using h.length_eq
  have hx := h.bounds x (by simp)
  have hp := (List.pairwise_cons.mp h.ordered).1
  have hb := sum_bounds ys x hi (fun z hz => ⟨hp z hz, (h.bounds z (by simp [hz])).2⟩)
  rw [hlen] at hb
  have hs : x + ys.sum = mass := h.sum_eq
  have hd : x ≤ mass / (k+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
    omega
  have hlow : max lo (mass - k*hi) ≤ x := by omega
  have hhigh : x ≤ min hi (mass/(k+1)) := by omega
  simp only [firstChoices, Nat.add_sub_cancel, List.mem_range'_1]
  omega

theorem SortedGoals.tail {x : Nat} {ys : List Nat}
    (h : SortedGoals (k+1) lo hi mass (x :: ys)) :
    SortedGoals k x hi (mass-x) ys := by
  have hp := List.pairwise_cons.mp h.ordered
  refine ⟨by simpa using h.length_eq, ?_, hp.2, fun y hy => ⟨hp.1 y hy, ?_⟩⟩
  · have hs : x + ys.sum = mass := h.sum_eq
    omega
  · exact (h.bounds y (by simp [hy])).2

theorem SortedGoals.drop_prefix {pre rest : List Nat}
    (h : SortedGoals (pre.length+k) lo hi mass (pre ++ rest)) :
    SortedGoals k (pre.getLastD lo) hi (mass-pre.sum) rest := by
  induction pre generalizing lo mass with
  | nil => simpa using h
  | cons x pre ih =>
    have ht : SortedGoals (pre.length+k+1) lo hi mass (x :: (pre ++ rest)) := by
      simpa [Nat.add_right_comm] using h
    have hp := ih ht.tail
    have hs : mass - (x :: pre).sum = mass - x - pre.sum := by
      simp only [List.sum_cons]
      omega
    rw [List.getLastD_cons, hs]
    exact hp

/-- A region shares one choice per first length, except at three paths,
where several first masks can cover different second lengths. Lists are
indexed by the consecutive interval returned by `firstChoices`. -/
inductive RegionCertificate where
  | empty
  | one
  | two
  | three (choices : List (List Nat))
  | branch (children : List (Nat × RegionCertificate))

def checkRows (keys : List α) (rows : List β) (check : α → β → Bool) : Bool :=
  keys.length == rows.length && (keys.zip rows).all (fun (key, row) => check key row)

theorem checkRows_at {keys : List α} {rows : List β} {check : α → β → Bool}
    (h : checkRows keys rows check = true) {key : α} (hk : key ∈ keys) :
    ∃ row ∈ rows, check key row = true := by
  simp only [checkRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hir : i < rows.length := by omega
  have hpair : (keys[i], rows[i]) ∈ keys.zip rows := by
    have hz : i < (keys.zip rows).length := by simp; omega
    have hmem := List.getElem_mem (l := keys.zip rows) hz
    simpa using hmem
  exact ⟨rows[i], List.getElem_mem hir, h.2 _ hpair⟩

private def unionSums (xs : List Nat) (a : Nat) (masks : List Nat) : Nat :=
  masks.foldr (fun mask bits =>
    match checkedCut xs a mask with
    | some rest => subsetSumsBounded 149 rest ||| bits
    | none => bits) 0

private theorem unionSums_sound {xs : List Nat} {a b : Nat} {masks : List Nat}
    (hb : b < 149) (h : (unionSums xs a masks).testBit b = true) :
    ∃ left right, Cut xs left right ∧ left.sum = a ∧ (subsetSums right).testBit b = true := by
  induction masks with
  | nil => simp [unionSums] at h
  | cons mask masks ih =>
    simp only [unionSums, List.foldr_cons] at h
    split at h
    · rename_i right he
      rw [Nat.testBit_or, subsetSumsBounded_bit _ _ _ hb, Bool.or_eq_true_iff] at h
      rcases h with h | h
      · obtain ⟨left, hc, hs⟩ := checkedCut_sound he
        exact ⟨left, right, hc, hs, h⟩
      · exact ih h
    · exact ih h

/-- Replay shared C++ choices. At two paths only a bitset is recomputed.
At three paths each mask supplies all attainable second lengths at once.
No reported completion count is read by the checker. -/
def checkRegion (hi : Nat) : Nat → Nat → List Nat → RegionCertificate → Bool
  | 0, _, xs, .empty => xs.isEmpty
  | k+1, lo, xs, .empty => (firstChoices (k+1) lo hi xs.sum).isEmpty
  | 1, _, _, .one => true
  | 2, lo, xs, .two =>
    let bits := subsetSumsBounded 149 xs
    hi < 149 && (firstChoices 2 lo hi xs.sum).all bits.testBit
  | 3, lo, xs, .three choices =>
    hi < 149 && checkRows (firstChoices 3 lo hi xs.sum) choices (fun a masks =>
      let bits := unionSums xs a masks
      (firstChoices 2 a hi (xs.sum-a)).all bits.testBit)
  | k+1, lo, xs, .branch children =>
    checkRows (firstChoices (k+1) lo hi xs.sum) children (fun a (mask, cert) =>
      match checkedCut xs a mask with
      | some rest => checkRegion hi k a rest cert
      | none => false)
  | _, _, _, _ => false

theorem checkRegion_sound {hi k lo : Nat} {xs goals : List Nat} {cert : RegionCertificate}
    (hc : checkRegion hi k lo xs cert = true)
    (hg : SortedGoals k lo hi xs.sum goals) : Partition xs goals := by
  induction k generalizing lo xs goals cert with
  | zero =>
    have he : goals = [] := List.length_eq_zero_iff.mp hg.length_eq
    subst goals
    cases cert <;> simp [checkRegion] at hc
    subst xs
    exact .nil
  | succ k ih =>
    cases goals with
    | nil => have hl := hg.length_eq; simp at hl
    | cons a goals =>
      cases cert with
      | empty =>
        have hm := hg.head_mem
        simp [checkRegion] at hc
        simp [hc] at hm
      | one =>
        cases k with
        | zero =>
          have he : goals = [] := List.length_eq_zero_iff.mp hg.tail.length_eq
          subst goals
          exact .cons (Cut.allLeft xs) (by simpa using hg.sum_eq.symm) .nil
        | succ k => simp [checkRegion] at hc
      | two =>
        cases k with
        | zero => simp [checkRegion] at hc
        | succ k =>
          cases k with
          | zero =>
            have hl := hg.tail.length_eq
            cases goals with
            | nil => simp at hl
            | cons b rest =>
              have he : rest = [] := by simpa using hl
              subst rest
              simp only [checkRegion, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
              have hbit := hc.2 a hg.head_mem
              have hab := (hg.bounds a (by simp)).2
              rw [subsetSumsBounded_bit _ _ _ (by omega)] at hbit
              exact two_path_partition (by simpa using hg.sum_eq.symm) hbit
          | succ k => simp [checkRegion] at hc
      | three choices =>
        cases k with
        | zero => simp [checkRegion] at hc
        | succ k =>
          cases k with
          | zero => simp [checkRegion] at hc
          | succ k =>
            cases k with
            | zero =>
              have hl := hg.tail.length_eq
              cases goals with
              | nil => simp at hl
              | cons b rest =>
                have hll := hg.tail.tail.length_eq
                cases rest with
                | nil => simp at hll
                | cons c rest =>
                  have he : rest = [] := by simpa using hll
                  subst rest
                  simp only [checkRegion, Bool.and_eq_true, decide_eq_true_eq] at hc
                  obtain ⟨masks, _, hm⟩ := checkRows_at hc.2 hg.head_mem
                  have hbit := List.all_eq_true.mp hm b hg.tail.head_mem
                  have hbb := (hg.bounds b (by simp)).2
                  obtain ⟨used, right, hcut, hs, hb⟩ :=
                    unionSums_sound (by omega) hbit
                  have hm := hcut.sum_eq
                  have ht : a + (b + c) = xs.sum := by simpa using hg.sum_eq
                  exact .cons hcut hs (two_path_partition (by omega) hb)
            | succ k => simp [checkRegion] at hc
      | branch children =>
        simp only [checkRegion] at hc
        obtain ⟨⟨mask, child⟩, _, he⟩ := checkRows_at hc hg.head_mem
        split at he
        · rename_i right hr
          obtain ⟨left, hcut, hs⟩ := checkedCut_sound hr
          have hm := hcut.sum_eq
          have heq : xs.sum-a = right.sum := by omega
          have ht := hg.tail
          rw [heq] at ht
          exact .cons hcut hs (ih he ht)
        · contradiction

theorem checkRegion_splitAt {m lo hi : Nat} {v : Forest} {ts : List (Fin 9 × Nat)}
    {cert : RegionCertificate}
    (hc : checkRegion hi 9 lo (capacities m) cert = true)
    (hg : SortedGoals 9 lo hi (m*m) (ts.map Prod.snd))
    (ht : ∀ i, targetMass ts i = v i) : SplitAt m v :=
  (checkRegion_sound hc (by simpa using hg)).splitAt ht

end NinePathInduction

#print axioms NinePathInduction.checkPartition_splitAt
#print axioms NinePathInduction.checkRegion_splitAt
