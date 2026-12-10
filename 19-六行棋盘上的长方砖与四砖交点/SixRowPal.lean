import SixRowWords

namespace SixRowWords
open Slab

def join (x y : Option Slab) : Int :=
  match y with
  | none => 0
  | some b => weight x b

theorem join_symm (x y : Option Slab) : join x y = join y x := by
  cases x with
  | none => cases y with
    | none => rfl
    | some b => cases b <;> rfl
  | some a => cases y with
    | none => cases a <;> rfl
    | some b => cases a <;> cases b <;> rfl

@[simp] private theorem join_none (x : Option Slab) : join none x = 0 := by
  rw [join_symm]; rfl

private theorem cons_score (x : Slab) (w : Word) :
    score none (x::w) = score none w + join (some x) w.head? := by
  cases w with
  | nil => cases x <;> rfl
  | cons y ys => cases x <;> cases y <;> simp [score, weight, join] <;> omega

theorem append_score (x y : Word) :
    score none (x++y) = score none x + score none y + join x.getLast? y.head? := by
  induction x with
  | nil => simp [score]
  | cons a xs ih =>
    cases xs with
    | nil =>
      rw [List.cons_append, List.nil_append, cons_score]
      simp [score, weight]
    | cons b bs =>
      rw [List.cons_append, cons_score a, ih, cons_score a (b::bs)]
      simp
      omega

theorem reverse_score (w : Word) : score none w.reverse = score none w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, append_score, ih, cons_score x xs]
    have hx : score none [x] = 0 := by cases x <;> rfl
    simp [hx, join_symm xs.head? (some x)]

theorem append_width (x y : Word) : width (x++y) = width x + width y := by
  induction x with
  | nil => simp [width]
  | cons x xs ih => cases x <;> simp [width, ih] <;> omega

theorem reverse_width (w : Word) : width w.reverse = width w := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [append_width, width, ih] <;> omega

/-- The left half is stored in reading order; the optional slab fills the center. -/
def mirror (c : Option Slab) (h : Word) : Word := (h ++ c.toList) ++ h.reverse

theorem mirror_fixed (c : Option Slab) (h : Word) : (mirror c h).reverse = mirror c h := by
  cases c <;> simp [mirror, List.append_assoc]

theorem mirror_width (c : Option Slab) (h : Word) :
    width (mirror c h) = 2*width h + width c.toList := by
  simp [mirror, append_width, reverse_width]
  omega

def centerScore : Option Slab → Option Slab → Int
  | none, edge => join edge edge
  | some x, edge => 2*join edge (some x)

theorem mirror_score (c : Option Slab) (h : Word) :
    score none (mirror c h) = 2*score none h + centerScore c h.getLast? := by
  cases c with
  | none =>
    simp [mirror, centerScore, append_score, reverse_score] <;> omega
  | some a =>
    rw [mirror, append_score, append_score, reverse_score]
    have ha : score none [a] = 0 := by cases a <;> rfl
    simp [centerScore, ha, join_symm (some a) h.getLast?] <;> omega

/-- Exactly the six central weights in the generating-function decomposition. -/
theorem center_table :
    [centerScore none (some A), centerScore (some A) (some A), centerScore (some B) (some A),
     centerScore none (some B), centerScore (some A) (some B), centerScore (some B) (some B)]
    = [1,2,0,2,0,4] := by decide

private theorem center_toList {s : Word} (hs : s.length ≤ 1) : s.head?.toList = s := by
  cases s with
  | nil => rfl
  | cons a xs => cases xs <;> simp_all

/-- Every word fixed by reversal has a halfword and an optional middle slab. -/
theorem fixed_iff_mirror (w : Word) :
    w.reverse = w ↔ ∃ c h, w = mirror c h := by
  constructor
  · intro hw
    let k := w.length / 2
    let d := w.length % 2
    let h := w.take k
    let middle := (w.drop k).take d
    have hm : middle.length ≤ 1 := by
      simp [middle, d]
      omega
    refine ⟨middle.head?, h, ?_⟩
    rw [mirror, center_toList hm]
    have ht : h.reverse = (w.drop k).drop d := by
      simp only [h, List.reverse_take, hw, List.drop_drop]
      congr 1
      dsimp [k,d]
      omega
    rw [ht, List.append_assoc]
    change w = w.take k ++ ((w.drop k).take d ++ (w.drop k).drop d)
    rw [List.take_append_drop, List.take_append_drop]
  · rintro ⟨c,h,rfl⟩
    exact mirror_fixed c h

private theorem recover_half (c : Option Slab) (h : Word) :
    (mirror c h).take ((mirror c h).length / 2) = h := by
  have hh : (mirror c h).length / 2 = h.length := by
    cases c <;> simp [mirror] <;> omega
  rw [hh, mirror, List.append_assoc, List.take_left]

theorem mirror_injective {c c' : Option Slab} {h h' : Word}
    (eq : mirror c h = mirror c' h') : c = c' ∧ h = h' := by
  have hh := congrArg (fun xs : Word => xs.take (xs.length/2)) eq
  simp only [recover_half] at hh
  subst h'
  simp only [mirror, List.append_cancel_right_eq, List.append_cancel_left_eq] at eq
  cases c <;> cases c' <;> simp_all


/-- A binary ranking only selects one of w and its reversal. It does not
identify any two distinct words. -/
def rank : Word → Nat
  | [] => 1
  | A::xs => 2*rank xs
  | B::xs => 2*rank xs+1

private theorem rank_pos (w : Word) : 0 < rank w := by
  induction w with
  | nil => decide
  | cons x xs ih => cases x <;> simp [rank] <;> omega

theorem rank_injective (w v : Word) (h : rank w = rank v) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x xs => have hx := rank_pos xs; cases x <;> simp [rank] at h <;> omega
  | cons a xs ih =>
    cases v with
    | nil => have hx := rank_pos xs; cases a <;> simp [rank] at h <;> omega
    | cons b ys => cases a <;> cases b <;> simp [rank] at h ⊢ <;> try omega
                   all_goals apply ih; omega

def keeps (w : Word) : Bool := decide (rank w ≤ rank w.reverse)
def fixed (w : Word) : Bool := decide (w.reverse = w)

/-- Every orbit has one representative as a word; the two candidates coincide
for a palindrome. -/
theorem unique_representative (w : Word) :
    ∃ r, (r = w ∨ r = w.reverse) ∧ keeps r ∧
      ∀ v, (v = w ∨ v = w.reverse) → keeps v → v = r := by
  by_cases h : rank w ≤ rank w.reverse
  · refine ⟨w, Or.inl rfl, by simp [keeps,h], ?_⟩
    rintro v (rfl | rfl) hv
    · rfl
    · simp [keeps] at hv
      exact rank_injective _ _ (by omega)
  · refine ⟨w.reverse, Or.inr rfl, by simp [keeps]; omega, ?_⟩
    rintro v (rfl | rfl) hv
    · simp [keeps,h] at hv
    · rfl

/-- Actual finite set of words for fixed width and crossing count. -/
def selected (n : Nat) (t : Int) : List Word :=
  (words n).filter (fun w => decide (score none w = t))

theorem nodup_count {l : List Word} (h : l.Nodup) (w : Word) :
    @List.count Word (@instBEqOfDecidableEq Word inferInstance) w l =
      if w ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    by_cases eq : x = w
    · subst x
      simp [List.count_cons, ih h.2, h.1]
    · simp [List.count_cons, eq, Ne.symm eq, ih h.2]

private theorem reverse_selected (n : Nat) (t : Int) :
    List.Perm ((selected n t).map List.reverse) (selected n t) := by
  have nd : (selected n t).Nodup := (words_nodup n).filter _
  have rd : ((selected n t).map List.reverse).Nodup := by
    simpa [List.Nodup, List.pairwise_map] using nd
  apply List.perm_iff_count.mpr
  intro w
  rw [nodup_count rd w, nodup_count nd w]
  have mem : w ∈ (selected n t).map List.reverse ↔ w ∈ selected n t := by
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      simpa [selected, words_spec, reverse_width, reverse_score] using hx
    · intro hw
      exact List.mem_map.mpr ⟨w.reverse,
        by simpa [selected, words_spec, reverse_width, reverse_score] using hw, by simp⟩
  simp [mem]

theorem pair_sum (l : List Word) :
    l.countP keeps + l.countP (fun w => keeps w.reverse) = l.length + l.countP fixed := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hf : x.reverse = x
    · simp [List.countP_cons, keeps, fixed, hf] at *; omega
    · have ne : rank x ≠ rank x.reverse := fun h => hf (rank_injective _ _ h).symm
      by_cases hl : rank x ≤ rank x.reverse
      · have hl' : ¬rank x.reverse ≤ rank x := by omega
        simp [List.countP_cons, keeps, fixed, hf, hl, hl'] at *; omega
      · have hl' : rank x.reverse ≤ rank x := by omega
        simp [List.countP_cons, keeps, fixed, hf, hl, hl'] at *; omega

/-- Twice the reversal-orbit count equals the word count plus the fixed count,
independently in every width and every crossing degree. -/
theorem reversal_orbits (n : Nat) (t : Int) :
    2*(selected n t).countP keeps = (selected n t).length + (selected n t).countP fixed := by
  have h := (reverse_selected n t).countP_eq keeps
  simp only [List.countP_map, Function.comp_def] at h
  have k := pair_sum (selected n t)
  rw [h] at k
  omega

#print axioms fixed_iff_mirror
#print axioms mirror_injective
#print axioms mirror_score
#print axioms unique_representative
#print axioms reversal_orbits

end SixRowWords
