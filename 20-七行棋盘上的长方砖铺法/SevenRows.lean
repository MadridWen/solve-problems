import Std

/-! The four rectangle symmetries on ternary slab words.
A word is peeled from both ends, leaving either an empty or a one-letter centre.
This representation makes reflection and its fixed words visible in the types. -/

namespace SevenRows

inductive Slab where
  | top | middle | bottom
  deriving DecidableEq

open Slab

def flip : Slab → Slab
  | top => bottom | middle => middle | bottom => top

private def digit : Slab → Nat
  | top => 0 | middle => 1 | bottom => 2

@[simp] theorem flip_flip (a : Slab) : flip (flip a) = a := by cases a <;> rfl

inductive Word where
  | empty | one (a : Slab) | wrap (left : Slab) (inside : Word) (right : Slab)
  deriving DecidableEq

open Word

/-- Read a word as the ordinary left-to-right list of slab types. -/
def toList : Word → List Slab
  | empty => []
  | one a => [a]
  | wrap a w b => a :: (toList w ++ [b])

theorem toList_surjective : (xs : List Slab) → ∃ w, toList w = xs
  | [] => ⟨empty, rfl⟩
  | [a] => ⟨one a, rfl⟩
  | a :: b :: xs => by
    obtain ⟨w, hw⟩ := toList_surjective (b :: xs).dropLast
    exact ⟨wrap a w ((b :: xs).getLast (by simp)), by
      simp only [toList, hw, List.dropLast_concat_getLast]⟩
termination_by xs => xs.length
decreasing_by simp <;> omega

theorem toList_injective (w v : Word) (h : toList w = toList v) : w = v := by
  induction w generalizing v with
  | empty => cases v <;> simp_all [toList]
  | one a => cases v <;> simp_all [toList]
  | wrap a w b ih => cases v with
    | empty => simp [toList] at h
    | one _ => simp [toList] at h
    | wrap c v d =>
      have he : a = c ∧ toList w ++ [b] = toList v ++ [d] := List.cons.inj h
      have hv := ih v (List.append_inj_left' he.2 (by simp))
      have hd : [b] = [d] := List.append_inj_right' he.2 (by simp)
      simp_all

def reverse : Word → Word
  | empty => empty | one a => one a | wrap a w b => wrap b (reverse w) a

def complement : Word → Word
  | empty => empty | one a => one (flip a)
  | wrap a w b => wrap (flip a) (complement w) (flip b)

theorem toList_reverse (w : Word) : toList (reverse w) = (toList w).reverse := by
  induction w <;> simp_all [toList, reverse, List.reverse_cons, List.reverse_append]

theorem toList_complement (w : Word) : toList (complement w) = (toList w).map flip := by
  induction w <;> simp_all [toList, complement]

@[simp] theorem reverse_reverse (w : Word) : reverse (reverse w) = w := by
  induction w <;> simp_all [reverse]

@[simp] theorem complement_complement (w : Word) : complement (complement w) = w := by
  induction w <;> simp_all [complement]

@[simp] theorem reverse_complement (w : Word) :
    reverse (complement w) = complement (reverse w) := by
  induction w <;> simp_all [complement, reverse]

/-- The base-nine outside-pair encoding orders all words, including different lengths. -/
private def key : Word → Nat
  | empty => 0 | one a => 1 + digit a
  | wrap a w b => 4 + digit a + 3 * digit b + 9 * key w

private theorem key_injective (w v : Word) (h : key w = key v) : w = v := by
  induction w generalizing v with
  | empty => cases v with
    | empty => rfl
    | one _ => simp [key] at h <;> omega
    | wrap _ _ _ => simp [key] at h <;> omega
  | one a => cases v with
    | empty => simp [key] at h <;> omega
    | one b => cases a <;> cases b <;> simp_all [key, digit]
    | wrap _ _ _ => cases a <;> simp [key, digit] at h <;> omega
  | wrap a w b ih => cases v with
    | empty => simp [key] at h <;> omega
    | one c => cases c <;> simp [key, digit] at h <;> omega
    | wrap c v d =>
      have he : w = v := by
        apply ih
        cases a <;> cases b <;> cases c <;> cases d <;> simp [key, digit] at h <;> omega
      subst v
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [key, digit]

private def three (f : Slab → Nat) := f top + f middle + f bottom

private theorem three_flip (f : Slab → Nat) : three (fun a => f (flip a)) = three f := by
  unfold three
  simp [flip]
  omega

/-- Sum a weight over all length 2m (odd=false) or 2m+1 (odd=true) words.
Every outside pair and each admissible centre are selected exactly once. -/
def sumWords (odd : Bool) : Nat → (Word → Nat) → Nat
  | 0, f => if odd then three (fun a => f (one a)) else f empty
  | m+1, f => three (fun a => three (fun b => sumWords odd m (fun w => f (wrap a w b))))

private theorem sum_reverse (o : Bool) (m : Nat) (f : Word → Nat) :
    sumWords o m (fun w => f (reverse w)) = sumWords o m f := by
  induction m generalizing f with
  | zero => cases o <;> rfl
  | succ m ih =>
    have hh (a b : Slab) :
        sumWords o m (fun w => f (wrap a (reverse w) b)) =
        sumWords o m (fun w => f (wrap a w b)) := ih (fun w => f (wrap a w b))
    simp only [sumWords, reverse, hh, three]
    omega

private theorem sum_complement (o : Bool) (m : Nat) (f : Word → Nat) :
    sumWords o m (fun w => f (complement w)) = sumWords o m f := by
  induction m generalizing f with
  | zero =>
    cases o
    · rfl
    · exact three_flip (fun a => f (one a))
  | succ m ih =>
    have hh (a b : Slab) :
        sumWords o m (fun w => f (wrap a (complement w) b)) =
        sumWords o m (fun w => f (wrap a w b)) := ih (fun w => f (wrap a w b))
    simp only [sumWords, complement, hh, three, flip]
    omega

private theorem sum_add (o : Bool) (m : Nat) (f g : Word → Nat) :
    sumWords o m (fun w => f w + g w) = sumWords o m f + sumWords o m g := by
  induction m generalizing f g with
  | zero => cases o <;> simp [sumWords, three] <;> omega
  | succ m ih => simp [sumWords, three, ih] <;> omega

private theorem sum_zero (o : Bool) (m : Nat) : sumWords o m (fun _ => 0) = 0 := by
  induction m with
  | zero => cases o <;> rfl
  | succ m ih => simp [sumWords, three, ih]

/-- Each ordinary word occurs with multiplicity one at its own length and zero elsewhere. -/
theorem word_multiplicity (o : Bool) (m : Nat) (w : Word) :
    sumWords o m (fun v => if v = w then 1 else 0) =
      (if (toList w).length = 2*m + (if o then 1 else 0) then 1 else 0) := by
  induction m generalizing w with
  | zero =>
    cases o <;> cases w with
    | empty => rfl
    | one a => cases a <;> rfl
    | wrap a w b => simp [sumWords, three, toList]
  | succ m ih =>
    cases w with
    | empty => cases o <;> simp [sumWords, three, toList, sum_zero] <;> split <;> omega
    | one a => cases o <;> simp [sumWords, three, toList, sum_zero] <;> split <;> omega
    | wrap a w b =>
      have width : (toList w).length + 1 + 1 = 2 * (m+1) + (if o then 1 else 0) ↔
          (toList w).length = 2*m + (if o then 1 else 0) := by omega
      cases a <;> cases b <;> simp [sumWords, three, sum_zero, toList, ih, width]

/-- Counts in the order identity, top-bottom reflection, reversal, half-turn. -/
theorem fixed_counts (o : Bool) (m : Nat) :
    sumWords o m (fun _ => 1) = (if o then 3 else 1) * 9^m ∧
    sumWords o m (fun w => if w = complement w then 1 else 0) = 1 ∧
    sumWords o m (fun w => if w = reverse w then 1 else 0) = (if o then 3 else 1) * 3^m ∧
    sumWords o m (fun w => if w = complement (reverse w) then 1 else 0) = 3^m := by
  induction m with
  | zero => cases o <;> decide
  | succ m ih =>
    obtain ⟨hi, hc, hr, hrc⟩ := ih
    simp [sumWords, three, complement, reverse, flip, sum_zero, hi, hc, hr, hrc,
      Nat.pow_succ, ← Nat.mul_assoc] <;> omega

private def eqWeight (a b : Nat) : Nat := if a = b then 1 else 0

private def minimum (w : Word) : Nat := min (min (key w) (key (complement w)))
  (min (key (reverse w)) (key (complement (reverse w))))

@[simp] private theorem minimum_reverse (w : Word) : minimum (reverse w) = minimum w := by
  simp only [minimum, reverse_reverse]
  exact Nat.min_comm _ _

@[simp] private theorem minimum_complement (w : Word) : minimum (complement w) = minimum w := by
  simp only [minimum, reverse_complement, complement_complement]
  omega

/-- The unique word of least key in each symmetry class carries weight one. -/
def representative (w : Word) : Nat := eqWeight (key w) (minimum w)

/-- Membership in the four-image symmetry class. -/
def InOrbit (w v : Word) : Prop :=
  v = w ∨ v = complement w ∨ v = reverse w ∨ v = complement (reverse w)

private theorem same_minimum (w v : Word) (h : InOrbit w v) : minimum v = minimum w := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem unique_representative (w : Word) :
    ∃ r, InOrbit w r ∧ representative r = 1 ∧
      ∀ v, InOrbit w v → representative v = 1 → v = r := by
  have hm : key w = minimum w ∨ key (complement w) = minimum w ∨
      key (reverse w) = minimum w ∨ key (complement (reverse w)) = minimum w := by
    unfold minimum
    omega
  have build (r : Word) (hr : InOrbit w r) (hk : key r = minimum w) :
      InOrbit w r ∧ representative r = 1 ∧
        ∀ v, InOrbit w v → representative v = 1 → v = r := by
    refine ⟨hr, ?_, ?_⟩
    · simp [representative, eqWeight, same_minimum w r hr, hk]
    · intro v hv hh
      apply key_injective
      simpa [representative, eqWeight, same_minimum w v hv, hk] using hh
  rcases hm with h | h | h | h
  · exact ⟨w, build _ (Or.inl rfl) h⟩
  · exact ⟨_, build _ (Or.inr (Or.inl rfl)) h⟩
  · exact ⟨_, build _ (Or.inr (Or.inr (Or.inl rfl))) h⟩
  · exact ⟨_, build _ (Or.inr (Or.inr (Or.inr rfl))) h⟩

private theorem min_balance (a b c d : Nat)
    (hab : a = b ↔ c = d) (hac : a = c ↔ b = d) (had : a = d ↔ b = c) :
    let z := min (min a b) (min c d)
    eqWeight a z + eqWeight b z + eqWeight c z + eqWeight d z =
      1 + eqWeight a b + eqWeight a c + eqWeight a d := by
  dsimp only
  generalize hz : min (min a b) (min c d) = z
  have hz' : z = a ∨ z = b ∨ z = c ∨ z = d := by omega
  have eqs (x : Nat) : eqWeight x x = 1 := by simp [eqWeight]
  have swap (x y : Nat) : eqWeight x y = eqWeight y x := by simp [eqWeight, eq_comm]
  have paired {u v x y : Nat} (h : u = v ↔ x = y) : eqWeight u v = eqWeight x y := by
    simp only [eqWeight, h]
  rcases hz' with h | h | h | h <;> rw [h]
  · rw [eqs, swap b a, swap c a, swap d a]
  · rw [eqs, swap c b, swap d b, ← paired had, ← paired hac]
    omega
  · rw [eqs, swap d c, ← paired had, ← paired hab]
    omega
  · rw [eqs, ← paired hac, ← paired hab]
    omega

private theorem keys_equal (v w : Word) : key v = key w ↔ v = w :=
  ⟨key_injective v w, fun h => congrArg key h⟩

private theorem c_pair (w : Word) :
    w = complement w ↔ reverse w = complement (reverse w) := by
  constructor <;> intro h
  · simpa using congrArg reverse h
  · simpa using congrArg reverse h

private theorem r_pair (w : Word) :
    w = reverse w ↔ complement w = complement (reverse w) := by
  constructor <;> intro h
  · exact congrArg complement h
  · simpa using congrArg complement h

private theorem rc_pair (w : Word) :
    w = complement (reverse w) ↔ complement w = reverse w := by
  constructor <;> intro h <;> simpa using congrArg complement h

private theorem balance (w : Word) :
    representative w + representative (complement w) + representative (reverse w) +
      representative (complement (reverse w)) =
    1 + (if w = complement w then 1 else 0) + (if w = reverse w then 1 else 0) +
      (if w = complement (reverse w) then 1 else 0) := by
  simp only [representative, minimum_complement, minimum_reverse]
  exact (min_balance (key w) (key (complement w)) (key (reverse w))
    (key (complement (reverse w))) (by simpa only [keys_equal] using c_pair w)
      (by simpa only [keys_equal] using r_pair w)
      (by simpa only [keys_equal] using rc_pair w)).trans (by simp [eqWeight, keys_equal])

/-- Exact orbit count on 2m or 2m+1 slabs, counting one least-key word per orbit. -/
theorem orbit_count (o : Bool) (m : Nat) :
    4 * sumWords o m representative =
    (if o then 3 else 1) * 9^m + 1 + (if o then 3 else 1) * 3^m + 3^m := by
  have h := congrArg (sumWords o m) (funext balance)
  simp only [sum_add] at h
  have hm := sum_reverse o m (fun w => representative (complement w))
  rw [hm, sum_complement, sum_reverse] at h
  obtain ⟨hi, hc, hr, hrc⟩ := fixed_counts o m
  omega

def orbitCount (k : Nat) : Nat := sumWords (k % 2 == 1) (k / 2) representative

theorem four_orbit_count (k : Nat) :
    4 * orbitCount k = 3^k + 1 + 3^((k+1)/2) + 3^(k/2) := by
  let m := k/2
  change 4 * sumWords (k % 2 == 1) m representative = _
  by_cases h : k % 2 = 0
  · have hk : k = 2*m := by dsimp [m]; omega
    have hp : (k+1)/2 = m := by dsimp [m]; omega
    have hw : 3^k = 9^m := by rw [hk, Nat.pow_mul]
    have hc := orbit_count false m
    simp only [Bool.false_eq_true, if_false, Nat.one_mul] at hc
    simp only [h, hw, hp, show (0 == 1) = false from rfl]
    change 4 * sumWords false m representative = 9^m + 1 + 3^m + 3^m
    omega
  · have hk : k = 2*m+1 := by dsimp [m]; omega
    have hp : (k+1)/2 = m+1 := by dsimp [m]; omega
    have hw : 3^k = 9^m * 3 := by rw [hk, Nat.pow_succ, Nat.pow_mul]
    have hc := orbit_count true m
    simp only [if_true] at hc
    simp only [show k % 2 = 1 by omega, hw, hp, Nat.pow_succ]
    change 4 * sumWords true m representative = 9^m * 3 + 1 + 3^m * 3 + 3^m
    omega

theorem orbit_count_by_length (k : Nat) :
    orbitCount k = (3^k + 1 + 3^((k+1)/2) + 3^(k/2)) / 4 := by
  have h := four_orbit_count k
  omega

/-- The coefficient identity for the denominator
(1-x)(1-3x)(1-3x²) = 1-4x+12x³-9x⁴, with x recording six columns. -/
theorem generating_function_coefficients :
    orbitCount 0 = 1 ∧ orbitCount 1 = 2 ∧ orbitCount 2 = 4 ∧ orbitCount 3 = 10 ∧
    ∀ k, orbitCount (k+4) + 12 * orbitCount (k+1) =
         4 * orbitCount (k+3) + 9 * orbitCount k := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro k
  have h0 := four_orbit_count k
  have h1 := four_orbit_count (k+1)
  have h3 := four_orbit_count (k+3)
  have h4 := four_orbit_count (k+4)
  have h2half : (k+2)/2 = k/2+1 := by omega
  have h3half : (k+3)/2 = (k+1)/2+1 := by omega
  have h4half : (k+4)/2 = k/2+2 := by omega
  have h5half : (k+5)/2 = (k+1)/2+2 := by omega
  simp only [Nat.add_assoc, Nat.reduceAdd, h2half, h3half, h4half, h5half] at h1 h3 h4
  simp only [Nat.pow_succ] at h1 h3 h4
  omega

end SevenRows
