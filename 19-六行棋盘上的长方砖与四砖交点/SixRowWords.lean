import Std

/-! Word counts use the slab widths 2,3 and join weights AA=1, BB=2.
The generated lists contain each word of the target width exactly once. -/
namespace SixRowWords

inductive Slab | A | B deriving DecidableEq
open Slab
abbrev Word := List Slab

def width : Word → Nat
  | [] => 0
  | A::rest => 2 + width rest
  | B::rest => 3 + width rest

def words : Nat → List Word
  | 0 => [[]]
  | 1 => []
  | 2 => [[A]]
  | n+3 => (words (n+1)).map (A :: ·) ++ (words n).map (B :: ·)

theorem words_spec (n : Nat) (w : Word) : w ∈ words n ↔ width w = n := by
  match n with
  | 0 | 1 | 2 =>
    cases w with
    | nil => simp [words, width]
    | cons x xs =>
      cases x <;> cases xs with
      | nil => decide
      | cons y ys => cases y <;> simp [words, width] <;> omega
  | k+3 =>
    cases w with
    | nil => simp [words, width]
    | cons x xs =>
      cases x <;> simp [words, width, words_spec (k+1) xs, words_spec k xs] <;> omega
termination_by n

theorem words_nodup (n : Nat) : (words n).Nodup := by
  match n with
  | 0 | 1 | 2 => decide
  | k+3 =>
    simp only [words, List.Nodup, List.pairwise_append, List.pairwise_map,
      List.mem_map, forall_exists_index, and_imp]
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.Nodup] using words_nodup (k+1)
    · simpa [List.Nodup] using words_nodup k
    · intro x v _ hx y u _ hy
      subst x; subst y; simp
termination_by n

def weight : Option Slab → Slab → Int
  | some A,A => 1
  | some B,B => 2
  | _,_ => 0

/-- Starting a word with no previous slab adds no boundary crossing. -/
def score (prev : Option Slab) : Word → Int
  | [] => 0
  | x::xs => weight prev x + score (some x) xs

theorem score_nonneg (prev : Option Slab) (w : Word) : 0 ≤ score prev w := by
  induction w generalizing prev with
  | nil => simp [score]
  | cons x xs ih =>
    have h := ih (some x)
    cases prev with
    | none => cases x <;> simp [score, weight] <;> omega
    | some y => cases x <;> cases y <;> simp [score, weight] <;> omega

/-- A genuine count of distinct words, with the target written as an integer
so that a negative target harmlessly counts zero words. -/
def count (prev : Option Slab) (n : Nat) (t : Int) : Int :=
  ((words n).countP (fun w => decide (score prev w = t)) : Nat)

theorem negative (prev : Option Slab) (n : Nat) (t : Int) (ht : t < 0) :
    count prev n t = 0 := by
  have h (w : Word) : score prev w ≠ t := by have := score_nonneg prev w; omega
  simp [count, h]

theorem append_recurrence (prev : Option Slab) (n : Nat) (t : Int) :
    count prev (n+3) t = count (some A) (n+1) (t-weight prev A)
      + count (some B) n (t-weight prev B) := by
  simp only [count, words, List.countP_append, List.countP_map, Int.natCast_add]
  congr 1 <;> congr 1 <;> apply List.countP_congr <;>
    intro w _ <;> simp [Function.comp_def, score] <;> omega

private abbrev ca := count (some A)
private abbrev cb := count (some B)
abbrev oriented := count none

private theorem step_a (n : Nat) (t : Int) :
    ca (n+3) t = ca (n+1) (t-1) + cb n t := by
  simpa [weight] using append_recurrence (some A) n t

private theorem step_b (n : Nat) (t : Int) :
    cb (n+3) t = ca (n+1) t + cb n (t-2) := by
  simpa [weight] using append_recurrence (some B) n t

theorem step_words (n : Nat) (t : Int) :
    oriented (n+3) t = ca (n+1) t + cb n t := by
  simpa [weight] using append_recurrence none n t

private theorem shift_a (n : Nat) (t : Int) :
    ca (n+6) t - ca (n+1) t = ca (n+4) (t-1) + cb n (t-2) := by
  rw [step_a (n+3) t, step_b n t]
  simp [Nat.add_assoc] <;> omega

private theorem shift_b (n : Nat) (t : Int) :
    cb (n+6) t - cb (n+1) t = ca (n+2) (t-1) + cb (n+3) (t-2) := by
  rw [step_b (n+3) t, step_a (n+1) t]
  simp [Nat.add_assoc] <;> omega


private theorem ca0 (n : Nat) : ca (n+6) 0 = ca (n+1) 0 := by
  have h := shift_a n 0
  have h1 := negative (some A) (n+4) (0-1) (by decide)
  have h2 := negative (some B) n (0-2) (by decide)
  simp only [ca, cb, Int.reduceSub] at *
  omega

private theorem cb0 (n : Nat) : cb (n+6) 0 = cb (n+1) 0 := by
  have h := shift_b n 0
  have h1 := negative (some A) (n+2) (0-1) (by decide)
  have h2 := negative (some B) (n+3) (0-2) (by decide)
  simp only [ca, cb, Int.reduceSub] at *
  omega

private theorem ca1 (n : Nat) : ca (n+6) 1 - ca (n+1) 1 = ca (n+4) 0 := by
  have h := shift_a n 1
  have h2 := negative (some B) n (1-2) (by decide)
  simp only [ca, cb, Int.reduceSub] at *
  omega

private theorem cb1 (n : Nat) : cb (n+6) 1 - cb (n+1) 1 = ca (n+2) 0 := by
  have h := shift_b n 1
  have h2 := negative (some B) (n+3) (1-2) (by decide)
  simp only [ca, cb, Int.reduceSub] at *
  omega

private theorem ca2 (n : Nat) :
    ca (n+11) 1 - 2*ca (n+6) 1 + ca (n+1) 1 = 0 := by
  have h1 := ca1 (n+5)
  have h2 := ca1 n
  have h3 := ca0 (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem cb2 (n : Nat) :
    cb (n+11) 1 - 2*cb (n+6) 1 + cb (n+1) 1 = 0 := by
  have h1 := cb1 (n+5)
  have h2 := cb1 n
  have h3 := ca0 (n+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem ca3 (n : Nat) :
    ca (n+17) 2 - 3*ca (n+12) 2 + 3*ca (n+7) 2 - ca (n+2) 2 = 0 := by
  have h0 := shift_a (n+1) 2
  have h1 := shift_a (n+6) 2
  have h2 := shift_a (n+11) 2
  have h3 := ca2 (n+4)
  have h4 := cb0 n
  have h5 := cb0 (n+5)
  simp only [Nat.add_assoc, Nat.reduceAdd, Int.reduceSub] at *
  omega

private theorem cb3 (n : Nat) :
    cb (n+17) 2 - 3*cb (n+12) 2 + 3*cb (n+7) 2 - cb (n+2) 2 = 0 := by
  have h0 := shift_b (n+1) 2
  have h1 := shift_b (n+6) 2
  have h2 := shift_b (n+11) 2
  have h3 := ca2 (n+2)
  have h4 := cb0 (n+3)
  have h5 := cb0 (n+8)
  simp only [Nat.add_assoc, Nat.reduceAdd, Int.reduceSub] at *
  omega

theorem word_one_tail (n : Nat) :
    oriented (n+14) 1 - 2*oriented (n+9) 1 + oriented (n+4) 1 = 0 := by
  rw [step_words (n+11), step_words (n+6), step_words (n+1)]
  have h := ca2 (n+1)
  have k := cb2 n
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

theorem word_two_tail (n : Nat) :
    oriented (n+20) 2 - 3*oriented (n+15) 2 + 3*oriented (n+10) 2 -
        oriented (n+5) 2 = 0 := by
  rw [step_words (n+17), step_words (n+12), step_words (n+7), step_words (n+2)]
  have h := ca3 (n+1)
  have k := cb3 n
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega


/-- Multiplication by z^k delays the coefficient sequence by k places. -/
def delayed (t : Int) (k n : Nat) : Int :=
  if k ≤ n then oriented (n-k) t else 0

/-- Coefficients of z^4 (1+z)^2 (z²-z+1)^2 = z^4 (1+z³)^2. -/
def numerator_one : Nat → Int
  | 4 | 10 => 1
  | 7 => 2
  | _ => 0

/-- Coefficients of the numerator of Mathar (48), expanded in z. -/
def numerator_two : Nat → Int
  | 6 | 8 | 9 => 2
  | 10 | 12 => 1
  | 11 | 15 => -1
  | 13 => -2
  | _ => 0

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

/-- Every coefficient of (1-z^5)^2 times the actual one-crossing count
is the coefficient of the stated numerator (47). -/
theorem conjecture21_from_words (n : Nat) :
    oriented n 1 - 2*delayed 1 5 n + delayed 1 10 n = numerator_one n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => decide +kernel
  | k+14 =>
    simpa [delayed, numerator_one] using word_one_tail k

/-- Every coefficient of (1-z^5)^3 times the actual two-crossing count
is the coefficient of the stated numerator (48). -/
theorem conjecture22_from_words (n : Nat) :
    oriented n 2 - 3*delayed 2 5 n + 3*delayed 2 10 n - delayed 2 15 n =
      numerator_two n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 => decide +kernel
  | k+20 =>
    simpa [delayed, numerator_two] using word_two_tail k

#print axioms words_spec
#print axioms words_nodup
#print axioms append_recurrence
#print axioms conjecture21_from_words
#print axioms conjecture22_from_words

end SixRowWords
