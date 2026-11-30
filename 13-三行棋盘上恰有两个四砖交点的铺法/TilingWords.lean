import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! Three-row bar tilings, at the level of the block-word encoding in §1.
A letter is horizontal (true) or vertical (false). Tokens have width four
(true) or one (false). The two token lists encode the sides of the unique HH. -/

namespace TilingWords

def joins (previous : Bool) : List Bool → ℕ
  | [] => 0
  | b :: w => (if previous && b then 1 else 0) + joins b w

def leftSide : List Bool → List Bool
  | [] => []
  | false :: t => false :: leftSide t
  | true :: t => true :: false :: leftSide t

def rightSide : List Bool → List Bool
  | [] => []
  | false :: t => false :: rightSide t
  | true :: t => false :: true :: rightSide t

def assemble (p q : List Bool) : List Bool :=
  leftSide p ++ true :: true :: rightSide q

private theorem joins_right (p : List Bool) : joins true (rightSide p) = 0 ∧
    joins false (rightSide p) = 0 := by
  induction p with
  | nil => simp [rightSide, joins]
  | cons b p ih => cases b <;> simp [rightSide, joins, ih.1, ih.2]

theorem assemble_one (p q : List Bool) : joins false (assemble p q) = 1 := by
  induction p with
  | nil => simp [assemble, leftSide, joins, (joins_right q).1]
  | cons b p ih =>
    cases b <;> simpa [assemble, leftSide, joins] using ih

private def readRight : List Bool → Option (List Bool)
  | [] => some []
  | true :: _ => none
  | [false] => some [false]
  | false :: true :: w => (readRight w).map (true :: ·)
  | false :: false :: w => (readRight (false :: w)).map (false :: ·)

private theorem readRight_inverse (p : List Bool) : readRight (rightSide p) = some p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b
    · cases p with
      | nil => rfl
      | cons a p => cases a <;> simpa [rightSide, readRight, ih] using congrArg (Option.map (false :: ·)) ih
    · simp [rightSide, readRight, ih]

private theorem right_exists : ∀ w : List Bool, joins true w = 0 → ∃ q, w = rightSide q
  | [], _ => ⟨[],rfl⟩
  | true :: w, h => by simp [joins] at h
  | [false], _ => ⟨[false],rfl⟩
  | false :: true :: w, h => by
    obtain ⟨q,hq⟩ := right_exists w (by simpa [joins] using h)
    exact ⟨true::q,by simp [rightSide,hq]⟩
  | false :: false :: w, h => by
    obtain ⟨q,hq⟩ := right_exists (false::w) (by simpa [joins] using h)
    exact ⟨false::q,by simp only [rightSide]; rw [← hq]⟩

private def parse : List Bool → Option (List Bool × List Bool)
  | [] => none
  | [true] => none
  | true :: true :: w => (readRight w).map (fun q => ([],q))
  | false :: w => (parse w).map (fun (p,q) => (false::p,q))
  | true :: false :: w => (parse w).map (fun (p,q) => (true::p,q))

private theorem parse_inverse (p q : List Bool) : parse (assemble p q) = some (p,q) := by
  induction p with
  | nil => simp [assemble,leftSide,parse,readRight_inverse]
  | cons b p ih =>
    cases b <;> simpa [assemble,leftSide,parse] using ih

private theorem assemble_exists : ∀ w : List Bool, joins false w = 1 → ∃ p q, w = assemble p q
  | [], h => by simp [joins] at h
  | [true], h => by simp [joins] at h
  | false :: w, h => by
    obtain ⟨p,q,hq⟩ := assemble_exists w (by simpa [joins] using h)
    exact ⟨false::p,q,by simp [assemble,leftSide] at *; rw [hq]⟩
  | true :: false :: w, h => by
    obtain ⟨p,q,hq⟩ := assemble_exists w (by simpa [joins] using h)
    exact ⟨true::p,q,by simp [assemble,leftSide] at *; rw [hq]⟩
  | true :: true :: w, h => by
    obtain ⟨q,hq⟩ := right_exists w (by simp [joins] at h; omega)
    exact ⟨[],q,by simp [assemble,leftSide,hq]⟩

/-- Every one-seam word has exactly one encoding by two token lists. -/
theorem unique_sides (w : List Bool) :
    joins false w = 1 ↔ ∃! p : List Bool × List Bool, w = assemble p.1 p.2 := by
  constructor
  · intro h
    obtain ⟨l,r,hw⟩ := assemble_exists w h
    refine ⟨(l,r),hw,?_⟩
    rintro ⟨l',r'⟩ hw'
    change w = assemble l' r' at hw'
    rw [hw] at hw'
    have hh := congrArg parse hw'
    simpa only [parse_inverse, Option.some.injEq] using hh.symm
  · rintro ⟨⟨p,q⟩,h,_⟩
    exact h ▸ assemble_one p q

private theorem left_append (p q : List Bool) : leftSide (p++q) = leftSide p ++ leftSide q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [leftSide,ih]

private theorem right_append (p q : List Bool) : rightSide (p++q) = rightSide p ++ rightSide q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [rightSide,ih]

private theorem left_reverse (p : List Bool) : (leftSide p).reverse = rightSide p.reverse := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [leftSide,List.reverse_cons,right_append,rightSide,ih]

private theorem right_reverse (p : List Bool) : (rightSide p).reverse = leftSide p.reverse := by
  simpa using (congrArg List.reverse (left_reverse p.reverse)).symm

theorem reverse_assemble (p q : List Bool) :
    (assemble p q).reverse = assemble q.reverse p.reverse := by
  simp [assemble,List.reverse_cons,right_reverse,left_reverse,List.append_assoc]

theorem fixed_iff (p q : List Bool) :
    (assemble p q).reverse = assemble p q ↔ p = q.reverse := by
  rw [reverse_assemble]
  constructor
  · intro h
    have hh := congrArg parse h
    simp only [parse_inverse, Option.some.injEq, Prod.mk.injEq] at hh
    exact hh.1.symm
  · rintro rfl
    simp

def width : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 3 else 1) + width w

def tokenWidth : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 4 else 1) + tokenWidth w

private theorem width_left (p : List Bool) : width (leftSide p) = tokenWidth p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp [leftSide,width,tokenWidth,ih]; omega

private theorem width_right (p : List Bool) : width (rightSide p) = tokenWidth p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp [rightSide,width,tokenWidth,ih]; omega

private theorem width_append (p q : List Bool) : width (p++q) = width p + width q := by
  induction p with
  | nil => simp [width]
  | cons b p ih => simp [width,ih,Nat.add_assoc]

theorem width_assemble (p q : List Bool) :
    width (assemble p q) = 6 + tokenWidth p + tokenWidth q := by
  simp [assemble,width_append,width,width_left,width_right]
  omega

theorem no_two_crossings_below_six (w : List Bool) (hw : width w < 6) : joins false w ≠ 1 := by
  intro h
  obtain ⟨⟨p,q⟩,he,_⟩ := (unique_sides w).1 h
  change w = assemble p q at he
  rw [he,width_assemble] at hw
  omega

open Finset

/-- The finite universe of all binary words of length at most n. -/
private def bounded (n : ℕ) : Finset (List Bool) :=
  (range (n+1)).biUnion (fun k => (univ : Finset (Fin k → Bool)).image List.ofFn)

private theorem mem_bounded (w : List Bool) (n : ℕ) :
    w ∈ bounded n ↔ w.length ≤ n := by
  simp only [bounded, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k,hk,f,rfl⟩
    simp
    omega
  · intro h
    exact ⟨w.length,by omega,w.get,List.ofFn_get w⟩

private theorem length_le_width (w : List Bool) : w.length ≤ width w ∧ w.length ≤ tokenWidth w := by
  induction w with
  | nil => simp [width,tokenWidth]
  | cons a w ih => cases a <;> simp [width,tokenWidth] <;> omega

def tokens (n : ℕ) := (bounded n).filter (fun p => tokenWidth p = n)
def words (n : ℕ) := (bounded n).filter (fun w => width w = n ∧ joins false w = 1)
def reps (n : ℕ) := (words n).filter (fun w => w ≤ w.reverse)
def fixedWords (n : ℕ) := (words n).filter (fun w => w.reverse = w)

@[simp] private theorem mem_tokens (p : List Bool) (n : ℕ) :
    p ∈ tokens n ↔ tokenWidth p = n := by
  simp only [tokens, mem_filter, mem_bounded]
  exact ⟨And.right,fun e => ⟨e ▸ (length_le_width p).2,e⟩⟩

@[simp] private theorem mem_words (w : List Bool) (n : ℕ) :
    w ∈ words n ↔ width w = n ∧ joins false w = 1 := by
  simp only [words, mem_filter, mem_bounded]
  exact ⟨And.right,fun h => ⟨h.1 ▸ (length_le_width w).1,h⟩⟩

private theorem tokenWidth_append (p q : List Bool) :
    tokenWidth (p++q) = tokenWidth p + tokenWidth q := by
  induction p with
  | nil => simp [tokenWidth]
  | cons b p ih => simp [tokenWidth,ih,Nat.add_assoc]

@[simp] private theorem tokenWidth_reverse (p : List Bool) :
    tokenWidth p.reverse = tokenWidth p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [List.reverse_cons,tokenWidth_append,tokenWidth,ih,Nat.add_comm]

private theorem reverse_mem (n : ℕ) {w : List Bool} (hw : w ∈ words n) : w.reverse ∈ words n := by
  obtain ⟨hw,hj⟩ := (mem_words w n).mp hw
  obtain ⟨p,q,rfl⟩ := assemble_exists w hj
  rw [width_assemble] at hw
  simp only [reverse_assemble,mem_words,width_assemble,tokenWidth_reverse,assemble_one,and_true]
  omega

/-- The smaller of a word and its reversal is the canonical orbit representative. -/
theorem representative (n : ℕ) {w : List Bool} (hw : w ∈ words n) :
    min w w.reverse ∈ reps n ∧
      (∀ v ∈ reps n, v = w ∨ v = w.reverse → v = min w w.reverse) := by
  rcases le_total w w.reverse with h | h
  · rw [min_eq_left h]
    refine ⟨mem_filter.mpr ⟨hw,h⟩,?_⟩
    intro v hv hv'
    obtain hv' | hv' := hv'
    · exact hv'
    · subst v
      have hr := (mem_filter.mp hv).2
      exact le_antisymm (by simpa using hr) h
  · rw [min_eq_right h]
    refine ⟨mem_filter.mpr ⟨reverse_mem n hw,by simpa using h⟩,?_⟩
    intro v hv hv'
    rcases hv' with rfl | rfl
    · exact le_antisymm (mem_filter.mp hv).2 h
    · rfl

theorem token_count_zero : (tokens 0).card = 1 := by
  have h : tokens 0 = {[]} := by
    ext w
    cases w with
    | nil => simp [tokenWidth]
    | cons a w => cases a <;> simp [tokenWidth]
  simp [h]

/-- A token list starts with a width-one token or a width-four token.
Together with token_count_zero, this is the coefficient recurrence for 1/(1-z-z^4). -/
theorem token_count_succ (n : ℕ) :
    (tokens (n+1)).card = (tokens n).card + (if 3 ≤ n then (tokens (n-3)).card else 0) := by
  let B := if 3 ≤ n then tokens (n-3) else ∅
  let E := (tokens n).image (false :: ·)
  let F := B.image (true :: ·)
  have hmem (w : List Bool) : w ∈ B ↔ 3 ≤ n ∧ tokenWidth w = n-3 := by
    by_cases h : 3 ≤ n <;> simp [B,h]
  have hf : tokens (n+1) = E ∪ F := by
    ext w
    cases w with
    | nil => simp [E,F,tokenWidth]
    | cons a w =>
      cases a <;> simp [E,F,tokenWidth,hmem] <;> omega
  have hd : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    obtain ⟨p,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨q,_,hq⟩ := mem_image.mp h₂
    simp at hq
  rw [hf,card_union_of_disjoint hd]
  have hinj (b : Bool) : Function.Injective (fun (l : List Bool) => b::l) := by
    intro x y h
    simpa using h
  simp only [E,F,card_image_of_injective _ (hinj _)]
  by_cases h : 3 ≤ n <;> simp [B,h]

private theorem oriented_count (n : ℕ) :
    (words (n+6)).card = ∑ i ∈ range (n+1), (tokens i).card * (tokens (n-i)).card := by
  let pieces (i : ℕ) := (tokens i) ×ˢ (tokens (n-i))
  let S := (range (n+1)).sigma pieces
  have eq : S.card = (words (n+6)).card := by
    apply card_bij (fun a _ => assemble a.2.1 a.2.2)
    · rintro ⟨i,p,q⟩ h
      simp only [S,pieces,mem_sigma,mem_range,mem_product,mem_tokens] at h
      simp only [mem_words,width_assemble,assemble_one,and_true]
      omega
    · rintro ⟨i,p,q⟩ h₁ ⟨j,p',q'⟩ h₂ e
      simp only [S,pieces,mem_sigma,mem_range,mem_product,mem_tokens] at h₁ h₂
      have hp := congrArg parse e
      simp only [parse_inverse, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      simp_all
    · intro w hw
      obtain ⟨hw,hj⟩ := (mem_words _ _).mp hw
      obtain ⟨p,q,rfl⟩ := assemble_exists w hj
      rw [width_assemble] at hw
      refine ⟨⟨tokenWidth p,p,q⟩,?_,rfl⟩
      simp only [S,pieces,mem_sigma,mem_range,mem_product,mem_tokens]
      exact ⟨by omega,trivial,by omega⟩
  simpa only [S,pieces,card_sigma,card_product] using eq.symm

private theorem fixed_count (n : ℕ) :
    (fixedWords (n+6)).card = if n%2=0 then (tokens (n/2)).card else 0 := by
  by_cases he : n%2=0
  · rw [ite_eq_left he]
    symm
    apply card_bij (fun p _ => assemble p p.reverse)
    · intro p hp
      have := (mem_tokens _ _).mp hp
      simp only [fixedWords,mem_filter,mem_words,width_assemble,tokenWidth_reverse,
        assemble_one, and_true, fixed_iff, List.reverse_reverse, and_true]
      omega
    · intro p hp q hq h
      have hh := congrArg parse h
      simpa only [parse_inverse,Option.some.injEq,Prod.mk.injEq,List.reverse_inj, and_self] using hh
    · intro w hw
      obtain ⟨hm,hfix⟩ := mem_filter.mp hw
      obtain ⟨hwid,hj⟩ := (mem_words _ _).mp hm
      obtain ⟨p,q,rfl⟩ := assemble_exists w hj
      have hp := (fixed_iff _ _).mp hfix
      subst p
      simp only [width_assemble,tokenWidth_reverse] at hwid
      refine ⟨q.reverse,?_,by simp⟩
      simp only [mem_tokens,tokenWidth_reverse]
      omega
  · rw [ite_eq_right he,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hm,hfix⟩ := mem_filter.mp hw
    obtain ⟨hwid,hj⟩ := (mem_words _ _).mp hm
    obtain ⟨p,q,rfl⟩ := assemble_exists w hj
    have hp := (fixed_iff _ _).mp hfix
    subst p
    simp only [width_assemble,tokenWidth_reverse] at hwid
    omega

private theorem orbit_count (n : ℕ) :
    2*(reps n).card = (words n).card+(fixedWords n).card := by
  let high := (words n).filter (fun w => w.reverse ≤ w)
  have hcard : (reps n).card = high.card := by
    apply card_bij (fun w _ => w.reverse)
    · intro w hw
      obtain ⟨hm,ho⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨reverse_mem n hm,by simpa using ho⟩
    · intro x _ y _ h
      exact List.reverse_inj.mp h
    · intro w hw
      obtain ⟨hm,ho⟩ := mem_filter.mp hw
      exact ⟨w.reverse,mem_filter.mpr ⟨reverse_mem n hm,by simpa using ho⟩,by simp⟩
  rw [two_mul, hcard]
  change high.card+high.card = _
  conv_lhs => lhs; rw [← hcard]
  have h : (reps n).card + high.card = ∑ w ∈ words n, (1 + if w.reverse = w then 1 else 0) := by
    simp only [reps,high,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rcases lt_trichotomy w w.reverse with h | h | h
    · simp [h.le,not_le.mpr h,h.ne']
    · simp only [ite_eq_left h.le, ite_eq_left h.ge, ite_eq_left h.symm]
    · simp [h.le,not_le.mpr h,h.ne]
  rw [h,sum_add_distrib]
  simp [fixedWords,card_filter]

/-- For every width n+6, twice the number of reversal classes equals the
convolution of the 1/4-width token counts plus the palindromic correction. -/
theorem width_orbit_formula (n : ℕ) :
    2*(reps (n+6)).card =
      (∑ i ∈ range (n+1), (tokens i).card*(tokens (n-i)).card) +
      (if n%2=0 then (tokens (n/2)).card else 0) := by
  rw [orbit_count,oriented_count,fixed_count]

/-- Generating functions as field identities at every nonpole. -/
theorem printed_minus_corrected {K : Type*} [Field K] (z : K)
    (two : (2:K) ≠ 0) (hd : 1-z-z^4 ≠ 0) (hq : 1-z^2-z^8 ≠ 0) :
    z^2 / 2 * ((1-z)/(1-z-z^4)^2 + 1/(1-z-z^4) + z^4/(1-z^2-z^8)) -
    z^6 / 2 * (1/(1-z-z^4)^2 + 1/(1-z^2-z^8)) = z^2/(1-z-z^4) := by
  field_simp
  ring

#print axioms token_count_succ
#print axioms width_orbit_formula
#print axioms unique_sides
#print axioms fixed_iff
#print axioms width_assemble
#print axioms no_two_crossings_below_six
#print axioms printed_minus_corrected
end TilingWords
