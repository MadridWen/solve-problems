import NinePathFinite
import NinePathPilotData

/-! Kernel-checked coverage for two complete finite slices and a shared
region of critical forests at round 30. -/
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace NinePathInduction

theorem criticalAt25 : CriticalLayer 25 :=
  checkCriticalLayer_sound (rows := critical25Masks) (by decide +kernel)

theorem extensionsFrom25 : ExtensionLayer 25 :=
  checkNoExtensions_sound (by decide +kernel)

def region30Prefix : List Nat := [70, 70, 72, 84, 112]

private def region30PrefixMasks : List Nat := [536870944, 8390656, 1081344, 2359299, 656640]

private def region30Rest : List Nat :=
  (cutMask (capacities 30) 524382940).1

theorem criticalRegionAt30 (v : Forest) (hd : Domain 30 v) (hu : ∀ i, v i ≤ 126)
    (hpre : (sortedLengths v).take 5 = region30Prefix) : SplitAt 30 v :=
  checkPrefixedRegion_sound (pre := region30Prefix) (masks := region30PrefixMasks)
    (rest := region30Rest) (cert := region30Data) (k := 4)
    (by decide) hd hu hpre (by decide +kernel) (by decide +kernel)

theorem extensionChildAt27 (v : Forest)
    (hv : sortedLengths v ∈ extension27Rows.map Prod.fst) : SplitAt 27 v :=
  checkSortedBatch_sound (by decide +kernel) hv

private theorem extensionCoverageBlocks (i : Fin 24) :
    checkExtensionCoverage26Block (extension27Rows.map Prod.fst) i.val = true := by
  have hb := i.isLt
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨
      i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 := by
    omega
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    rw [h] <;> decide +kernel

theorem extensionsFrom26 : ExtensionLayer 26 := by
  intro w q hd hp hc
  exact extensionChildAt27 _
    (checkExtensionCoverage26_sound (by decide +kernel) extensionCoverageBlocks hd hp hc)

-- Invalid masks can preserve an apparent target sum while spending a slot twice
-- or referring to capacities that were never available.
example : checkPartition [5, 3, 1] [5, 4] [4, 7] = false := by decide +kernel
example : checkPartition [5, 3, 1] [5, 4] [12, 3] = false := by decide +kernel
example : checkRegion 126 4 112 region30Rest (.branch []) = false := by decide +kernel

/-- The remaining critical cases: rounds 26–34, excluding the certified
sorted prefix at round 30. -/
def RemainingCriticalCases : Prop :=
  ∀ m (v : Forest), 26 ≤ m → m ≤ 34 → Domain m v →
    (∀ i, v i ≤ 2*m+66) → Compatible m v →
    (m = 30 → (sortedLengths v).take 5 ≠ region30Prefix) → SplitAt m v

/-- Extension cases still to be discharged, indexed by parent round. -/
def RemainingExtensions : Prop :=
  ∀ m, 27 ≤ m → m+1 ≤ 36 → ExtensionLayer m

theorem criticalCases_of_remaining (remaining : RemainingCriticalCases) : CriticalCases := by
  intro m v hm hd hu hc
  have hge := rounds_ge_25 hd
  by_cases h25 : m = 25
  · subst m
    exact criticalAt25 v hd hu hc
  by_cases h35 : 35 ≤ m
  · exact noCriticalAt35Or36 h35 hm v hd hu hc
  by_cases hregion : m = 30 ∧ (sortedLengths v).take 5 = region30Prefix
  · obtain ⟨rfl, hpre⟩ := hregion
    exact criticalRegionAt30 v hd hu hpre
  · exact remaining m v (by omega) (by omega) hd hu hc (fun he hp => hregion ⟨he, hp⟩)

theorem extensions_of_remaining (remaining : RemainingExtensions) : ObstructedParentExtensions := by
  intro m w q hm hd hp hc
  have hge := rounds_ge_25 hd
  by_cases h25 : m = 25
  · subst m
    exact extensionsFrom25 w q hd hp hc
  by_cases h26 : m = 26
  · subst m
    exact extensionsFrom26 w q hd hp hc
  · exact remaining m (by omega) hm w q hd hp hc

/-- The same sufficient direction as all_rounds, with smaller finite inputs. -/
theorem all_rounds_of_remaining (critical : RemainingCriticalCases)
    (extensions : RemainingExtensions) (m : Nat) (v : Forest)
    (hd : Domain m v) (hc : Compatible m v) : SplitAt m v :=
  all_rounds (criticalCases_of_remaining critical) (extensions_of_remaining extensions) m v hd hc

end NinePathInduction

#print axioms NinePathInduction.criticalAt25
#print axioms NinePathInduction.extensionsFrom25
#print axioms NinePathInduction.criticalRegionAt30
#print axioms NinePathInduction.extensionChildAt27
#print axioms NinePathInduction.extensionsFrom26
#print axioms NinePathInduction.all_rounds_of_remaining
