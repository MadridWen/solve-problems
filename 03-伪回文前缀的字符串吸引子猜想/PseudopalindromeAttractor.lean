import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-! A generated binary palindrome of length 36 with minimum string attractor size five. -/
namespace PseudopalindromeAttractor

abbrev Word := List Bool

private def bits (s : String) : Word := s.toList.map (· == '1')

def W : Word := bits "010110010101100101101001101010011010"

/-- Ordinary reversal or reversal followed by bit complementation. -/
def mirror (exchange : Bool) (w : Word) : Word :=
  if exchange then w.reverse.map Bool.not else w.reverse

private theorem mirror_append (e : Bool) (x y : Word) :
    mirror e (x ++ y) = mirror e y ++ mirror e x := by cases e <;> simp [mirror]

private theorem mirror_length (e : Bool) (x : Word) :
    (mirror e x).length = x.length := by cases e <;> simp [mirror]

private theorem mirror_twice (e : Bool) (x : Word) : mirror e (mirror e x) = x := by
  cases e <;> simp [mirror, ← List.map_reverse, List.map_map, Function.comp_def]

/-- A fixed word extending the input by the minimum possible number of bits. -/
def IsClosure (e : Bool) (input result : Word) : Prop :=
  (∃ tail, result = input ++ tail) ∧ mirror e result = result ∧
    ∀ tail, mirror e (input ++ tail) = input ++ tail → result.length ≤ input.length + tail.length

private theorem tail_forced {e : Bool} {x t : Word} (h : t.length ≤ x.length)
    (hf : mirror e (x ++ t) = x ++ t) : t = mirror e (x.take t.length) := by
  have h' := congrArg (List.take t.length) hf
  rw [mirror_append, List.take_append_of_le_length h] at h'
  have hh : List.take t.length (mirror e t ++ mirror e x) = mirror e t := by
    simpa only [mirror_length] using (List.take_left (l₁ := mirror e t) (l₂ := mirror e x))
  rw [hh] at h'
  simpa only [mirror_twice] using congrArg (mirror e) h'

private theorem certifyClosure (e : Bool) (x : Word) (d : Nat) (result : Word)
    (hd : d ≤ x.length) (hr : result = x ++ mirror e (x.take d))
    (hf : mirror e result = result)
    (hshort : ∀ j : Fin d, mirror e (x ++ mirror e (x.take j.val)) ≠ x ++ mirror e (x.take j.val)) :
    IsClosure e x result := by
  refine ⟨⟨_, hr⟩, hf, ?_⟩
  intro t ht
  have hlen : result.length = x.length + d := by
    simp [hr, mirror_length, List.length_take, Nat.min_eq_left hd]
  by_contra! hlt
  have htd : t.length < d := by omega
  have h := tail_forced (e := e) (x := x) (t := t) (by omega) ht
  exact hshort ⟨t.length, htd⟩ (by simpa only [← h] using ht)

private def w1 := bits "01"
private def w2 := bits "0101"
private def w3 := bits "0101100101"
private def w4 := bits "010110010101100101"

/-- Actual shortest closures, in the five rounds specified by 00101 / EEEER. -/
theorem directive :
    IsClosure true [false] w1 ∧ IsClosure true (w1 ++ [false]) w2 ∧
    IsClosure true (w2 ++ [true]) w3 ∧ IsClosure true (w3 ++ [false]) w4 ∧
    IsClosure false (w4 ++ [true]) W := by
  refine ⟨certifyClosure _ _ 1 _ ?_ ?_ ?_ ?_, certifyClosure _ _ 1 _ ?_ ?_ ?_ ?_,
    certifyClosure _ _ 5 _ ?_ ?_ ?_ ?_, certifyClosure _ _ 7 _ ?_ ?_ ?_ ?_,
    certifyClosure _ _ 17 _ ?_ ?_ ?_ ?_⟩ <;> decide

def window (w : Word) (s k : Nat) : Word := (w.drop s).take k

/-- Every nonempty window has an equal occurrence containing a selected position.
All positions are zero-based; endpoints of occurrence intervals are half-open. -/
def IsAttractor (w : Word) (A : Finset Nat) : Prop :=
  ∀ s k : Nat, 0 < k → s + k ≤ w.length →
    ∃ t : Nat, t + k ≤ w.length ∧ window w t k = window w s k ∧
      ∃ p ∈ A, t ≤ p ∧ p < t + k

def five : Finset Nat := {5,10,17,23,29}

private def covered (w : Word) (A : List Nat) (s k : Nat) : Bool :=
  (List.range (w.length + 1 - k)).any fun t =>
    window w t k == window w s k && A.any fun p => t ≤ p && p < t+k

private theorem cover_sound {w : Word} {A : List Nat} (h :
    (List.range (w.length+1)).all (fun k =>
      k == 0 || (List.range (w.length+1-k)).all (fun s => covered w A s k)) = true) :
    IsAttractor w A.toFinset := by
  intro s k hk hsk
  have hw := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  have hc := List.all_eq_true.mp (hw.resolve_left (by omega)) s (List.mem_range.mpr (by omega))
  obtain ⟨t, ht, hh⟩ := List.any_eq_true.mp hc
  obtain ⟨he, hp⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨p, hpa, hpt⟩ := List.any_eq_true.mp hp
  have ht' := List.mem_range.mp ht
  have hp' := Bool.and_eq_true_iff.mp hpt
  exact ⟨t, by omega, beq_iff_eq.mp he, p, List.mem_toFinset.mpr hpa,
    of_decide_eq_true hp'.1, of_decide_eq_true hp'.2⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem upper : IsAttractor W five := by
  apply cover_sound (A := [5,10,17,23,29])
  decide

private theorem witness_hit (A : Finset Nat) (hA : IsAttractor W A) (s k : Nat)
    (locs : List Nat) (hk : 0 < k) (hsk : s+k ≤ W.length)
    (hlookup : ∀ t : Fin (W.length+1-k), window W t k = window W s k → t.val ∈ locs) :
    ∃ p ∈ A, ∃ t ∈ locs, t ≤ p ∧ p < t+k := by
  obtain ⟨t, ht, he, p, hp, hlo, hhi⟩ := hA s k hk hsk
  exact ⟨p,hp,t,hlookup ⟨t, by omega⟩ he,hlo,hhi⟩

private theorem pair_in_zone {A : Finset Nat} {x y z l r : Nat}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (bounds : l ≤ x ∧ x ≤ r ∧ l ≤ y ∧ y ≤ r ∧ l ≤ z ∧ z ≤ r)
    (different : x ≠ y ∨ x ≠ z) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ l ≤ a ∧ a ≤ r ∧ l ≤ b ∧ b ≤ r := by
  rcases different with h | h
  · exact ⟨x,hx,y,hy,h,by omega,by omega,by omega,by omega⟩
  · exact ⟨x,hx,z,hz,h,by omega,by omega,by omega,by omega⟩

theorem lower (A : Finset Nat) (hA : IsAttractor W A) : 5 ≤ A.card := by
  obtain ⟨p₁,h₁,t₁,ht₁,a₁,b₁⟩ := witness_hit A hA 7 6 [7] (by decide) (by decide) (by decide)
  obtain ⟨p₂,h₂,t₂,ht₂,a₂,b₂⟩ := witness_hit A hA 5 6 [5] (by decide) (by decide) (by decide)
  obtain ⟨p₃,h₃,t₃,ht₃,a₃,b₃⟩ := witness_hit A hA 3 4 [3,11] (by decide) (by decide) (by decide)
  obtain ⟨c,hc,tc,htc,ac,bc⟩ := witness_hit A hA 15 6 [15] (by decide) (by decide) (by decide)
  obtain ⟨p₄,h₄,t₄,ht₄,a₄,b₄⟩ := witness_hit A hA 25 6 [25] (by decide) (by decide) (by decide)
  obtain ⟨p₅,h₅,t₅,ht₅,a₅,b₅⟩ := witness_hit A hA 23 6 [23] (by decide) (by decide) (by decide)
  obtain ⟨p₆,h₆,t₆,ht₆,a₆,b₆⟩ := witness_hit A hA 21 4 [21,29] (by decide) (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂ ht₃ htc ht₄ ht₅ ht₆
  obtain ⟨a,ha,b,hb,hab,h1,h2,h3,h4⟩ :=
    pair_in_zone (l:=3) (r:=14) h₁ h₂ h₃ (by omega) (by omega)
  obtain ⟨d,hd,e,he,hde,h5,h6,h7,h8⟩ :=
    pair_in_zone (l:=21) (r:=32) h₄ h₅ h₆ (by omega) (by omega)
  have hsub : ({a,b,c,d,e} : Finset Nat) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have hcard : ({a,b,c,d,e} : Finset Nat).card = 5 := by
    simp [hab, hde, show a ≠ c by omega, show a ≠ d by omega, show a ≠ e by omega,
      show b ≠ c by omega, show b ≠ d by omega, show b ≠ e by omega,
      show c ≠ d by omega, show c ≠ e by omega]
  exact hcard ▸ Finset.card_le_card hsub

/-- The exhibited length-36 word has optimum exactly five: an upper witness
and a lower bound against every selection of positions. -/
theorem optimum : W.length = 36 ∧ IsAttractor W five ∧ five.card = 5 ∧
    ∀ A, IsAttractor W A → five.card ≤ A.card :=
  ⟨by decide, upper, by decide, fun A h => (show five.card = 5 by decide) ▸ lower A h⟩

#print axioms directive
#print axioms optimum
end PseudopalindromeAttractor
