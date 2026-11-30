import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Nodup

/-! Direct Horner automata on binary words: start independence and collisions. -/
namespace HornerCollision

abbrev Word := List Bool

private def bit (a : Bool) : Nat := if a then 1 else 0

/-- The input is processed left to right, reducing after every transition. -/
def run (m b : Nat) (s : Nat) : Word → Nat
  | [] => s % m
  | a :: tail => run m b ((s*b + bit a) % m) tail

def value (b : Nat) : Word → Nat
  | [] => 0
  | a :: tail => bit a * b^tail.length + value b tail

theorem affine (m b s : Nat) (w : Word) :
    run m b s w = (s*b^w.length + value b w) % m := by
  induction w generalizing s with
  | nil => simp [run, value]
  | cons a tail ih =>
    rw [run, ih]
    simp only [List.length_cons, value, pow_succ]
    have h := ((Nat.mod_modEq (s*b + bit a) m).mul_right (b^tail.length)).add_right (value b tail)
    change _ = _ at h
    exact h.trans (congrArg (· % m) (by ring))

/-- For equal-length words, collision at zero is equivalent to collision
from every state. A raw starting value is allowed to represent any residue. -/
theorem all_starts_iff (m b : Nat) {u v : Word} (hlen : u.length = v.length) :
    (∀ s, run m b s u = run m b s v) ↔ run m b 0 u = run m b 0 v := by
  refine ⟨fun h => h 0, ?_⟩
  intro h s
  simp only [affine, Nat.zero_mul, Nat.zero_add] at h
  rw [affine, affine, hlen]
  exact (show Nat.ModEq m (value b u) (value b v) from h).add_left _

def collisionsUpTo (M : Nat) (u v : Word) : Prop :=
  u ≠ v ∧ u.length = v.length ∧
    ∀ m, 2 ≤ m → m ≤ M → ∀ b, b < m → ∀ s, run m b s u = run m b s v

private def bits (s : String) : Word := s.toList.map (· == '1')

private def check (M : Nat) (u v : Word) : Bool :=
  (List.range (M+1)).all fun m =>
    m < 2 || (List.range m).all fun b => run m b 0 u == run m b 0 v

private theorem check_sound {M : Nat} {u v : Word} (hd : u ≠ v)
    (hl : u.length = v.length) (h : check M u v = true) : collisionsUpTo M u v := by
  refine ⟨hd, hl, ?_⟩
  intro m hm hM b hb
  apply (all_starts_iff m b hl).mpr
  have h' := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  exact beq_iff_eq.mp (List.all_eq_true.mp (h'.resolve_left (by omega)) b (List.mem_range.mpr hb))

/-- There exists a collision of the indicated length. -/
def HasCollision (M n : Nat) : Prop :=
  ∃ u v : Word, u.length = n ∧ collisionsUpTo M u v

private theorem certify {M n : Nat} (u v : Word) (h₁ : u.length = n) (h₂ : v.length = n)
    (hd : u ≠ v) (h : check M u v = true) : HasCollision M n :=
  ⟨u, v, h₁, check_sound hd (h₁.trans h₂.symm) h⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem witness_2 : HasCollision 2 3 := by
  apply certify (bits "010") (bits "100") <;> decide

theorem witness_3 : HasCollision 3 4 := by
  apply certify (bits "0010") (bits "1000") <;> decide

theorem witness_4 : HasCollision 4 5 := by
  apply certify (bits "00100") (bits "10000") <;> decide

theorem witness_6 : HasCollision 6 7 := by
  apply certify (bits "0000100") (bits "1000000") <;> decide

theorem witness_7 : HasCollision 7 11 := by
  apply certify (bits "00000010100") (bits "10100000000") <;> decide

theorem witness_10 : HasCollision 10 12 := by
  apply certify (bits "000000101000") (bits "101000000000") <;> decide

theorem witness_12 : HasCollision 12 22 := by
  apply certify (bits "1010000000000000101000") (bits "0000001010101000000000") <;> decide

theorem witness_15 : HasCollision 15 24 := by
  apply certify (bits "000000000000101010101000") (bits "101010101000000000000000") <;> decide

theorem witness_16 : HasCollision 16 25 := by
  apply certify (bits "0000000000001010101010000") (bits "1010101010000000000000000") <;> decide

theorem witness_18 : HasCollision 18 39 := by
  apply certify (bits "100010001000000000000000001000100010000") (bits "000000000010001010101000100000000000000") <;> decide

theorem witness_22 : HasCollision 22 53 := by
  apply certify (bits "00100000001000101000001000000000000010000000100010000") (bits "10001000000010000000000000100000101000100000001000000") <;> decide

theorem witness_24 : HasCollision 24 85 := by
  apply certify (bits "0000000000001000101010101000000000000000000000100010000000000000000000000010001010000") (bits "1010001000000000000000000000001000100000000000000000000010101010100010000000000000000") <;> decide

private def allWords : Nat → List Word
  | 0 => [[]]
  | n+1 => ((allWords n).map (false :: ·)) ++ ((allWords n).map (true :: ·))

private theorem listed (w : Word) : w ∈ allWords w.length := by
  induction w with
  | nil => simp [allWords]
  | cons a v ih =>
    cases a <;> simp [allWords, ih]

/-- Values at zero for each legal modulus/base pair. -/
private def sigs (M : Nat) (w : Word) : List (List Nat) :=
  (List.range (M+1)).map fun m =>
    if m < 2 then [] else (List.range m).map fun b => run m b 0 w

private theorem sigs_eq {M : Nat} {u v : Word} (h : collisionsUpTo M u v) :
    sigs M u = sigs M v := by
  apply List.map_congr_left
  intro m hm
  split
  · rfl
  next hm' =>
    apply List.map_congr_left
    intro b hb
    have := List.mem_range.mp hm
    exact h.2.2 m (by omega) (by omega) b (List.mem_range.mp hb) 0

private theorem run_padding (m b k : Nat) (w : Word) :
    run m b 0 (List.replicate k false ++ w) = run m b 0 w := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, run, bit] using ih

theorem pad_collision {M n N : Nat} (hn : n ≤ N) :
    HasCollision M n → HasCollision M N := by
  rintro ⟨u,v,hu,hd,hl,h⟩
  let pre := List.replicate (N-n) false
  have len : (pre ++ u).length = (pre ++ v).length := by simp [hl]
  refine ⟨pre ++ u, pre ++ v, by simp [pre, hu, Nat.sub_add_cancel hn],
    ?_, len, ?_⟩
  · simpa using hd
  · intro m hm hM b hb
    apply (all_starts_iff m b len).mpr
    simpa only [pre, run_padding] using h m hm hM b hb 0

private theorem exclude_shorter (M N : Nat)
    (hj : ((allWords N).map (sigs M)).Nodup) {n : Nat} (h : n ≤ N) : ¬ HasCollision M n := by
  intro hc
  obtain ⟨u,v,hu,hcol⟩ := pad_collision h hc
  have hv := hcol.2.1.symm.trans hu
  exact hcol.1 (List.inj_on_of_nodup_map hj (hu ▸ listed u) (hv ▸ listed v) (sigs_eq hcol))

/-- N is the first length admitting a collision for state bound M. -/
def FirstCollision (M N : Nat) : Prop :=
  HasCollision M N ∧ ∀ n, n < N → ¬ HasCollision M n

theorem first_2 : FirstCollision 2 3 :=
  ⟨witness_2, fun _ hn => exclude_shorter 2 2 (by decide) (by omega)⟩
theorem first_3 : FirstCollision 3 4 :=
  ⟨witness_3, fun _ hn => exclude_shorter 3 3 (by decide) (by omega)⟩
theorem first_4 : FirstCollision 4 5 :=
  ⟨witness_4, fun _ hn => exclude_shorter 4 4 (by decide) (by omega)⟩

theorem collisions_mono {M K n : Nat} (h : K ≤ M) :
    HasCollision M n → HasCollision K n := by
  rintro ⟨u,v,hu,hd,hl,hc⟩
  exact ⟨u,v,hu,hd,hl,fun m hm hK => hc m hm (by omega)⟩

theorem first_5 : FirstCollision 5 7 :=
  ⟨collisions_mono (by decide : 5 ≤ 6) witness_6,
    fun _ hn => exclude_shorter 5 6 (by decide) (by omega)⟩
theorem first_6 : FirstCollision 6 7 :=
  ⟨witness_6, fun n hn hc => first_5.2 n hn (collisions_mono (by decide : 5 ≤ 6) hc)⟩

#print axioms affine
#print axioms all_starts_iff
#print axioms first_6
#print axioms witness_24
end HornerCollision
