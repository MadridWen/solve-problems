import NinePathCertificate

/-! Coverage lemmas for finite checks, independent of the C++ enumeration. -/
set_option warningAsError true

namespace NinePathInduction

/-- Independent enumeration of the sorted domain. `firstChoices` bounds
the first length using the total still to be distributed. -/
def enumerateGoals (hi : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, mass => if mass = 0 then [[]] else []
  | k+1, lo, mass => (firstChoices (k+1) lo hi mass).flatMap (fun x =>
      (enumerateGoals hi k x (mass-x)).map (List.cons x))

theorem SortedGoals.mem_enumerate {hi k lo mass : Nat} {goals : List Nat}
    (h : SortedGoals k lo hi mass goals) : goals ∈ enumerateGoals hi k lo mass := by
  induction k generalizing lo mass goals with
  | zero =>
    have he := List.length_eq_zero_iff.mp h.length_eq
    subst goals
    have hm : mass = 0 := h.sum_eq.symm
    simp [enumerateGoals, hm]
  | succ k ih =>
    cases goals with
    | nil => have hl := h.length_eq; simp at hl
    | cons x xs =>
      simp only [enumerateGoals, List.mem_flatMap, List.mem_map]
      exact ⟨x, h.head_mem, xs, ih h.tail, rfl⟩

private def labelledForest (v : Forest) : List (Fin 9 × Nat) :=
  [(0, v 0), (1, v 1), (2, v 2), (3, v 3), (4, v 4), (5, v 5), (6, v 6),
   (7, v 7), (8, v 8)]

private theorem cases9 (i : Fin 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  decide +revert

private def sortForest (v : Forest) : List (Fin 9 × Nat) :=
  (labelledForest v).mergeSort (fun a b => a.2 ≤ b.2)

def sortedLengths (v : Forest) : List Nat := (sortForest v).map Prod.snd

private theorem sortForest_perm (v : Forest) : (sortForest v).Perm (labelledForest v) :=
  List.mergeSort_perm _ _

private theorem sortForest_mass (v : Forest) (i : Fin 9) :
    targetMass (sortForest v) i = v i := by
  rw [targetMass_perm (sortForest_perm v)]
  rcases cases9 i with h|h|h|h|h|h|h|h|h <;>
    subst i <;> simp +decide [labelledForest, targetMass]

private theorem sortedLengths_total (v : Forest) (f : Nat → Nat) :
    ((sortedLengths v).map f).sum = total (fun i => f (v i)) := by
  rw [show ((sortedLengths v).map f).sum =
      ((labelledForest v).map Prod.snd |>.map f).sum from
    sum_perm (((sortForest_perm v).map Prod.snd).map f)]
  simp [labelledForest, total, Nat.add_assoc]

private theorem sortedLengths_ordered (v : Forest) : (sortedLengths v).Pairwise (· ≤ ·) := by
  simp only [sortedLengths, List.pairwise_map]
  have hsort := List.sorted_mergeSort
    (le := fun (a b : Fin 9 × Nat) => decide (a.2 ≤ b.2))
    (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => Bool.or_eq_true_iff.mpr
      ((Nat.le_total a.2 b.2).imp decide_eq_true decide_eq_true))
    (labelledForest v)
  simpa [sortForest] using hsort

private theorem sortedLengths_spec {m lo hi : Nat} {v : Forest}
    (hsum : total v = m*m) (h : ∀ i, lo ≤ v i ∧ v i ≤ hi) :
    SortedGoals 9 lo hi (m*m) (sortedLengths v) := by
  have hperm := (sortForest_perm v).map Prod.snd
  refine ⟨hperm.length_eq, ?_, sortedLengths_ordered v, ?_⟩
  · simpa using (sortedLengths_total v id).trans hsum
  · intro x hx
    have hm := hperm.mem_iff.mp hx
    simp [labelledForest] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply h

def CriticalLayer (m : Nat) : Prop :=
  ∀ v : Forest, Domain m v → (∀ i, v i ≤ 2*m+66) → Compatible m v → SplitAt m v

def checkCriticalLayer (m : Nat) (rows : List (List Nat)) : Bool :=
  checkRows (enumerateGoals (2*m+66) 9 68 (m*m)) rows (fun lengths masks =>
    if m < (lengths.map (minSlots m)).sum then masks.isEmpty
    else checkPartition (capacities m) lengths masks)

theorem checkCriticalLayer_sound {m : Nat} {rows : List (List Nat)}
    (hc : checkCriticalLayer m rows = true) : CriticalLayer m := by
  intro v hd hu hg
  have hs := sortedLengths_spec hd.1 (fun i => ⟨hd.2 i, hu i⟩)
  obtain ⟨masks, _, hm⟩ := checkRows_at hc hs.mem_enumerate
  have hc' : (List.map (minSlots m) (sortedLengths v)).sum ≤ m := by
    rw [sortedLengths_total]
    exact hg
  simp only [if_neg (Nat.not_lt.mpr hc')] at hm
  exact checkPartition_splitAt hm (sortForest_mass v)

/-- Replay a batch of full partitions for explicitly listed sorted lengths.
Domain coverage is established separately from this row check. -/
def checkSortedBatch (m : Nat) (rows : List (List Nat × List Nat)) : Bool :=
  rows.all (fun (lengths, masks) => checkPartition (capacities m) lengths masks)

theorem checkSortedBatch_sound {m : Nat} {v : Forest} {rows : List (List Nat × List Nat)}
    (h : checkSortedBatch m rows = true)
    (hv : sortedLengths v ∈ rows.map Prod.fst) : SplitAt m v := by
  obtain ⟨⟨lengths, masks⟩, hmem, he⟩ := List.mem_map.mp hv
  change lengths = sortedLengths v at he
  have hc := List.all_eq_true.mp h (lengths, masks) hmem
  rw [he] at hc
  exact checkPartition_splitAt (ts := sortForest v) hc (sortForest_mass v)

/-- Combine a fixed prefix and a shared suffix with arbitrary original
path labels. The prefix length plus the suffix arity must be nine. -/
theorem checkPrefixedRegion_sound {m hi k : Nat} {v : Forest}
    {pre masks rest : List Nat} {cert : RegionCertificate}
    (hlen : pre.length+k = 9) (hd : Domain m v) (hu : ∀ i, v i ≤ hi)
    (hpre : (sortedLengths v).take pre.length = pre)
    (hp : checkPrefix (capacities m) pre masks = some rest)
    (hr : checkRegion hi k (pre.getLastD 68) rest cert = true) : SplitAt m v := by
  let suffix := (sortedLengths v).drop pre.length
  have he : pre ++ suffix = sortedLengths v := by
    simpa only [suffix, hpre] using List.take_append_drop pre.length (sortedLengths v)
  have hg := sortedLengths_spec hd.1 (fun i => ⟨hd.2 i, hu i⟩)
  rw [← he, ← hlen] at hg
  have ht := hg.drop_prefix
  have ⟨hsum, hall⟩ := checkPrefix_sound hp
  rw [capacities_sum] at hsum
  have hm : m*m - pre.sum = rest.sum := by omega
  rw [hm] at ht
  have hpack := hall suffix (checkRegion_sound hr ht)
  rw [he] at hpack
  exact hpack.splitAt (sortForest_mass v)

/-- Every domain forest starts at round 25. -/
theorem rounds_ge_25 {m : Nat} {v : Forest} (h : Domain m v) : 25 ≤ m := by
  have hs := h.1
  have h0 := h.2 0
  have h1 := h.2 1
  have h2 := h.2 2
  have h3 := h.2 3
  have h4 := h.2 4
  have h5 := h.2 5
  have h6 := h.2 6
  have h7 := h.2 7
  have h8 := h.2 8
  by_cases hm : m ≤ 24
  · have hsq := Nat.mul_le_mul hm hm
    unfold total at hs
    omega
  · omega

/-- The last two rounds permitted in CriticalCases have empty critical domains. -/
theorem noCriticalAt35Or36 {m : Nat} (hl : 35 ≤ m) (hu : m ≤ 36) : CriticalLayer m := by
  intro v hd hbound _
  have hs := hd.1
  have h0 := hbound 0
  have h1 := hbound 1
  have h2 := hbound 2
  have h3 := hbound 3
  have h4 := hbound 4
  have h5 := hbound 5
  have h6 := hbound 6
  have h7 := hbound 7
  have h8 := hbound 8
  unfold total at hs
  have hm : m = 35 ∨ m = 36 := by omega
  rcases hm with rfl | rfl <;> omega

def ExtensionLayer (m : Nat) : Prop :=
  ∀ (w : Forest) (q : Fin 9), Domain m w →
    ¬ Compatible m w → Compatible (m+1) (extend m q w) →
    SplitAt (m+1) (extend m q w)

private theorem domain_upper {m : Nat} {w : Forest} (h : Domain m w) (q : Fin 9) :
    w q ≤ m*m := by
  have hs := h.1
  unfold total at hs
  rcases cases9 q with h|h|h|h|h|h|h|h|h <;> subst q <;> omega

/-- The unmodified lengths can be reused when evaluating the child's slot
count. Update only the contribution of the extended path. -/
def extensionCost (m : Nat) (lengths : List Nat) (x : Nat) : Nat :=
  (lengths.map (minSlots (m+1))).sum +
    minSlots (m+1) (x+(2*m+1)) - minSlots (m+1) x

private theorem extensionCost_eq (m : Nat) (w : Forest) (q : Fin 9) :
    extensionCost m (sortedLengths w) (w q) =
      total (fun i => minSlots (m+1) (extend m q w i)) := by
  unfold extensionCost
  rw [sortedLengths_total]
  rcases cases9 q with h|h|h|h|h|h|h|h|h <;> subst q <;>
    simp +decide only [total, extend, if_true, if_false, Nat.zero_add, Nat.add_comm (2*m+1)] <;> omega

/-- Check that every extension of an obstructed parent in this layer
is also obstructed. This specialized check suffices when there are no
partitioned children, as at parent round 25. -/
def checkNoExtensions (m : Nat) : Bool :=
  (enumerateGoals (m*m) 9 68 (m*m)).all (fun lengths =>
    (lengths.map (minSlots m)).sum ≤ m ||
    lengths.all (fun x => m+1 < extensionCost m lengths x))

theorem checkNoExtensions_sound {m : Nat} (hc : checkNoExtensions m = true) :
    ExtensionLayer m := by
  intro w q hd hp hchild
  have hs := sortedLengths_spec hd.1 (fun i => ⟨hd.2 i, domain_upper hd i⟩)
  have h := List.all_eq_true.mp hc (sortedLengths w) hs.mem_enumerate
  have hbad : ¬ (List.map (minSlots m) (sortedLengths w)).sum ≤ m := by
    rw [sortedLengths_total]
    exact hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, hbad, false_or] at h
  have hm : w q ∈ sortedLengths w := by
    apply ((sortForest_perm w).map Prod.snd).mem_iff.mpr
    rcases cases9 q with h|h|h|h|h|h|h|h|h <;> subst q <;> simp [labelledForest]
  have he : m+1 < extensionCost m (sortedLengths w) (w q) := of_decide_eq_true
    (List.all_eq_true.mp h (w q) hm)
  rw [extensionCost_eq] at he
  exact (Nat.not_le_of_lt he hchild).elim

private def raiseOne (delta : Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: xs => ((delta+x) :: xs) :: (raiseOne delta xs).map (List.cons x)

private theorem raiseOne_at_label {q : Fin 9} {ts : List (Fin 9 × Nat)}
    (d : Nat) (hn : (ts.map Prod.fst).Nodup) (hq : q ∈ ts.map Prod.fst) :
    (ts.map (fun (i, x) => (if i = q then d else 0)+x)) ∈ raiseOne d (ts.map Prod.snd) := by
  induction ts with
  | nil => simp at hq
  | cons entry ts ih =>
    obtain ⟨i, x⟩ := entry
    have hn' := List.nodup_cons.mp hn
    by_cases he : i = q
    · subst i
      have hmap : ts.map (fun (i, x) => (if i = q then d else 0)+x) =
          ts.map Prod.snd := by
        apply List.map_congr_left
        rintro ⟨i, y⟩ hy
        have hm : i ∈ ts.map Prod.fst := List.mem_map_of_mem hy
        have hi : i ≠ q := fun he => hn'.1 (he ▸ hm)
        simp [hi]
      simp [raiseOne, hmap]
    · have hqt : q ∈ ts.map Prod.fst := by simpa [Ne.symm he] using hq
      have hm := ih hn'.2 hqt
      simp only [List.map_cons, he, if_false, Nat.zero_add, raiseOne, List.mem_cons]
      exact Or.inr (List.mem_map_of_mem hm)

-- Structural recursion keeps these small sorts reducible by the Lean kernel.
private def insertLength (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: insertLength a xs

private def sortLengths : List Nat → List Nat
  | [] => []
  | x :: xs => insertLength x (sortLengths xs)

private theorem insertLength_perm (a : Nat) (xs : List Nat) :
    (insertLength a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold insertLength
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap a x xs)

private theorem sortLengths_perm (xs : List Nat) : (sortLengths xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insertLength_perm x (sortLengths xs)).trans (ih.cons x)

private theorem insertLength_ordered {a : Nat} {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    (insertLength a xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertLength]
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    unfold insertLength
    split
    · rename_i ha
      apply List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact Nat.le_trans ha (hx _ hy)
    · rename_i ha
      apply List.pairwise_cons.mpr ⟨?_, ih hxs⟩
      intro y hy
      rcases List.mem_cons.mp ((insertLength_perm a xs).mem_iff.mp hy) with rfl | hy
      · omega
      · exact hx _ hy

private theorem sortLengths_ordered (xs : List Nat) : (sortLengths xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insertLength_ordered ih

private theorem sorted_child (m : Nat) (w : Forest) (q : Fin 9) :
    ∃ ls ∈ raiseOne (2*m+1) (sortedLengths w),
      sortLengths ls = sortedLengths (extend m q w) := by
  let parent := sortForest w
  let move (p : Fin 9 × Nat) := (p.1, (if p.1 = q then 2*m+1 else 0) + p.2)
  let ls := (parent.map move).map Prod.snd
  have hp := (sortForest_perm w).map Prod.fst
  have hn : (parent.map Prod.fst).Nodup := hp.symm.nodup (by
    change ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).Nodup
    decide)
  have hq : q ∈ parent.map Prod.fst := by
    apply hp.mem_iff.mpr
    rcases cases9 q with h|h|h|h|h|h|h|h|h <;> subst q <;> simp [labelledForest]
  have hm : ls ∈ raiseOne (2*m+1) (sortedLengths w) := by
    simpa [ls, move, List.map_map, Function.comp_def] using raiseOne_at_label (2*m+1) hn hq
  refine ⟨ls, hm, ?_⟩
  have hperm : ls.Perm (sortedLengths (extend m q w)) :=
    (((sortForest_perm w).map move).map Prod.snd).trans
      (((sortForest_perm (extend m q w)).map Prod.snd).symm)
  exact List.Perm.eq_of_sorted (fun _ _ _ _ => Nat.le_antisymm) (sortLengths_ordered ls)
    (sortedLengths_ordered _) ((sortLengths_perm ls).trans hperm)

/- At m = 26, each path needs at most three slots, with one possible
additional slot for a length of at least 102. The excess over 68 per path
therefore gives a cheap upper bound on any remaining prefix's slot count. -/
private def cost26 (x : Nat) : Nat :=
  if x % 2 = 1 then 3 else if 102 ≤ x then 4 else 2

private theorem cost26_eq (x : Nat) (hl : 68 ≤ x) (hu : x ≤ 132) :
    minSlots 26 x = cost26 x := by
  have ht : ∀ n : Fin 65, minSlots 26 (68+n.val) = cost26 (68+n.val) := by decide +kernel
  let n : Fin 65 := ⟨x-68, by omega⟩
  have he : 68+n.val = x := by dsimp [n]; omega
  simpa [he] using ht n

private theorem cost26_parity (ls : List Nat) : (ls.map cost26).sum % 2 = ls.sum % 2 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have hx : cost26 x % 2 = x % 2 := by
      unfold cost26
      split
      · omega
      · split <;> omega
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod (cost26 x), Nat.add_mod x, hx, ih]

private theorem cost26_sum_bound (ls : List Nat) (h : ∀ x ∈ ls, 68 ≤ x) :
    34*(ls.map cost26).sum + 68*ls.length ≤ 102*ls.length + ls.sum := by
  induction ls with
  | nil => decide
  | cons x xs ih =>
    have hl := h x (by simp)
    have hx : 34 * cost26 x ≤ x + 34 := by
      unfold cost26
      split
      · omega
      · split <;> omega
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons, List.map_cons]
    omega

private def obstructed26 : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, _, mass, cost => if mass = 0 ∧ 28 ≤ cost then [[]] else []
  | k+1, lo, mass, cost =>
    if cost + 3*(k+1) + (mass-68*(k+1))/34 < 28 then []
    else (firstChoices (k+1) lo 132 mass).flatMap (fun x =>
      (obstructed26 k x (mass-x) (cost+cost26 x)).map (List.cons x))

private theorem mem_obstructed26 {k lo mass cost : Nat} {ls : List Nat}
    (hg : SortedGoals k lo 132 mass ls) (hlo : 68 ≤ lo)
    (hc : 28 ≤ cost + (ls.map cost26).sum) : ls ∈ obstructed26 k lo mass cost := by
  induction k generalizing lo mass cost ls with
  | zero =>
    have he := List.length_eq_zero_iff.mp hg.length_eq
    subst ls
    have hm : mass = 0 := hg.sum_eq.symm
    simpa [obstructed26, hm] using hc
  | succ k ih =>
    cases ls with
    | nil => have hl := hg.length_eq; simp at hl
    | cons x xs =>
      have hb := cost26_sum_bound (x :: xs) (fun y hy => Nat.le_trans hlo (hg.bounds y hy).1)
      rw [hg.length_eq, hg.sum_eq] at hb
      have hn : ¬ cost + 3*(k+1) + (mass-68*(k+1))/34 < 28 := by omega
      simp only [obstructed26, if_neg hn, List.mem_flatMap, List.mem_map]
      refine ⟨x, hg.head_mem, xs, ih hg.tail (Nat.le_trans hlo (hg.bounds x (by simp)).1) ?_, rfl⟩
      simpa [Nat.add_assoc] using hc

private theorem obstructed26_complete (w : Forest) (hd : Domain 26 w)
    (hc : ¬ Compatible 26 w) : sortedLengths w ∈ obstructed26 9 68 676 0 := by
  have hu (i : Fin 9) : w i ≤ 132 := by
    have hs := hd.1
    have h0 := hd.2 0
    have h1 := hd.2 1
    have h2 := hd.2 2
    have h3 := hd.2 3
    have h4 := hd.2 4
    have h5 := hd.2 5
    have h6 := hd.2 6
    have h7 := hd.2 7
    have h8 := hd.2 8
    unfold total at hs
    rcases cases9 i with h|h|h|h|h|h|h|h|h <;> subst i <;> omega
  have hg := sortedLengths_spec hd.1 (fun i => ⟨hd.2 i, hu i⟩)
  apply mem_obstructed26 hg (by decide)
  have he : (List.map cost26 (sortedLengths w)).sum =
      (List.map (minSlots 26) (sortedLengths w)).sum := by
    congr 1
    apply List.map_congr_left
    intro x hx
    exact (cost26_eq x (hg.bounds x hx).1 (hg.bounds x hx).2).symm
  have hp := cost26_parity (sortedLengths w)
  rw [hg.sum_eq] at hp
  rw [he, sortedLengths_total] at hp ⊢
  unfold Compatible at hc
  omega

-- A kernel-reducible shortcut for the round-27 lengths reachable from
-- this parent domain. Outside the table it uses the original definition.
private def cost27 (x : Nat) : Nat :=
  if 68 ≤ x ∧ x ≤ 185 then
    if x % 2 = 1 then (if x ≤ 153 then 3 else 5)
    else (if x ≤ 104 then 2 else 4)
  else minSlots 27 x

private theorem cost27_eq (x : Nat) : cost27 x = minSlots 27 x := by
  by_cases hx : 68 ≤ x ∧ x ≤ 185
  · obtain ⟨hl, hu⟩ := hx
    have ht : ∀ n : Fin 118, cost27 (68+n.val) = minSlots 27 (68+n.val) := by decide +kernel
    let n : Fin 118 := ⟨x-68, by omega⟩
    have he : 68+n.val = x := by dsimp [n]; omega
    simpa [he] using ht n
  · simp [cost27, hx]

-- Search the sorted witness keys with bounded recursion. A matched key
-- is checked for equality; soundness does not assume the input is sorted.
private def findChild : Nat → List (List Nat) → List Nat → Bool
  | 0, _, _ => false
  | fuel+1, rows, key =>
    let middle := rows.length / 2
    match rows[middle]? with
    | none => false
    | some pivot =>
      if key == pivot then true
      else if compare key pivot = .lt then findChild fuel (rows.take middle) key
      else findChild fuel (rows.drop (middle+1)) key

private theorem findChild_sound {fuel : Nat} {rows : List (List Nat)} {key : List Nat}
    (h : findChild fuel rows key = true) : key ∈ rows := by
  induction fuel generalizing rows with
  | zero => simp [findChild] at h
  | succ fuel ih =>
    dsimp only [findChild] at h
    split at h
    · contradiction
    · rename_i pivot hp
      split at h
      · rename_i he
        have heq : key = pivot := beq_iff_eq.mp he
        rw [heq]
        exact List.mem_iff_getElem?.mpr ⟨_, hp⟩
      · split at h
        · exact List.mem_of_mem_take (ih h)
        · exact List.mem_of_mem_drop (ih h)

def extension26ParentCount : Nat := (obstructed26 9 68 676 0).length

/-- Check coverage of compatible children in one block of eight parents.
Small blocks bound kernel memory when replaying the complete parent layer. -/
def checkExtensionCoverage26Block (covered : List (List Nat)) (block : Nat) : Bool :=
  (((obstructed26 9 68 676 0).drop (8*block)).take 8).all (fun parent =>
    (raiseOne 53 parent).all (fun child =>
      27 < (child.map cost27).sum || findChild 10 covered (sortLengths child)))

theorem checkExtensionCoverage26_sound {covered : List (List Nat)} {blocks : Nat}
    (hn : extension26ParentCount ≤ 8*blocks)
    (h : ∀ i : Fin blocks, checkExtensionCoverage26Block covered i.val = true)
    {w : Forest} {q : Fin 9} (hd : Domain 26 w) (hp : ¬ Compatible 26 w)
    (hc : Compatible 27 (extend 26 q w)) :
    sortedLengths (extend 26 q w) ∈ covered := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (obstructed26_complete w hd hp)
  have hbound : j < extension26ParentCount := (List.getElem?_eq_some_iff.mp hj).1
  let block : Fin blocks := ⟨j/8, by omega⟩
  have hm : sortedLengths w ∈ ((obstructed26 9 68 676 0).drop (8*block.val)).take 8 := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨j % 8, ?_⟩
    rw [List.getElem?_take, if_pos (Nat.mod_lt _ (by decide)), List.getElem?_drop]
    simpa [block, Nat.div_add_mod] using hj
  have hparent := List.all_eq_true.mp (h block) _ hm
  obtain ⟨child, hchild, he⟩ := sorted_child 26 w q
  have hchecked := List.all_eq_true.mp hparent child hchild
  have hmap : child.map cost27 = child.map (minSlots 27) :=
    List.map_congr_left (fun x _ => cost27_eq x)
  rw [hmap] at hchecked
  have hcost : (child.map (minSlots 27)).sum =
      total (fun i => minSlots 27 (extend 26 q w i)) := by
    rw [← sortedLengths_total]
    rw [← he]
    exact sum_perm (((sortLengths_perm child).map (minSlots 27)).symm)
  have hle : (child.map (minSlots 27)).sum ≤ 27 := by
    rw [hcost]
    exact hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr hle, false_or, he] at hchecked
  exact findChild_sound hchecked

end NinePathInduction

#print axioms NinePathInduction.checkCriticalLayer_sound
#print axioms NinePathInduction.checkNoExtensions_sound
#print axioms NinePathInduction.checkExtensionCoverage26_sound
