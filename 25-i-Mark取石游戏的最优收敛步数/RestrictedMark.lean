import Std

/-!
Arithmetic core of the 23-step bound for i-Mark({1,3},{2,3}).
The accompanying proof derives Local from mex and shows why disagreement at offset 24
would imply Obstruction. This file excludes Obstruction for every k ≥ 10.
Lean 4.36.0, no Mathlib required.
-/
namespace RestrictedMark

set_option maxHeartbeats 2000000

/-- Consequences of mex for the true sequence, split by residue mod 6.
    The rules for 0, 3 and 4 use explicit witnesses for the quotients. -/
structure Local (g : Nat → Nat) : Prop where
  zero : ∀ n, 6 ≤ n → (n % 6 = 1 ∨ n % 6 = 5) → g n = 0
  two : ∀ n a, 6 ≤ n → n % 6 = 2 → n = 2*a →
    (g n = 1 ↔ g a ≠ 1) ∧ (g n = 2 ↔ g a = 1)
  four : ∀ n a b, 6 ≤ n → n % 6 = 4 → n = 2*a → n = b+1 →
    (g n = 1 ↔ g a ≠ 1 ∧ g b ≠ 1)
  fourTwo : ∀ n a b, 6 ≤ n → n % 6 = 4 → n = 2*a → n = b+1 →
    g a = 1 → g b = 0 → g n = 2
  adj : ∀ n b, 6 ≤ n → n = b+1 → g n ≠ g b
  six : ∀ n a b c, 12 ≤ n → n % 6 = 0 → n = 2*a → n = 3*b → n = c+3 →
    (g n = 1 ↔ g a ≠ 1 ∧ g b ≠ 1 ∧ g c ≠ 1)
  three : ∀ n a b c, 9 ≤ n → n % 6 = 3 → n = 3*a → n = b+1 → n = c+3 →
    (g n = 0 ↔ g a ≠ 0) ∧
    (g a = 0 → ((g n = 1 ↔ g b ≠ 1 ∧ g c ≠ 1) ∧
      (g n = 2 ↔ (g b = 1 ∨ g c = 1) ∧ g b ≠ 2 ∧ g c ≠ 2)))

/-- Necessary conditions for two guesses to disagree at all four middle
    entries X_k,...,X_(k+3) and at the following A_(k+4). -/
structure Obstruction (g : Nat → Nat) (k : Nat) : Prop where
  zeros : ∀ n, 2*k+1 ≤ n → n ≤ 2*k+7 → n % 2 = 1 → g n = 0
  link : ∀ u, k+1 ≤ u → u ≤ k+3 →
    (g (3*u+1) ≠ 1 → g (3*u) ≠ 2 ∧ g (2*u) ≠ 2) ∧
    (g (3*u+1) = 1 → g (3*u) ≠ 1 ∧ g (2*u) ≠ 1) ∧
    (g (3*u+1) ≠ 1 → g (3*u+3) = 0 → g (2*u+2) = 1)

variable {g : Nat → Nat} {k : Nat}

/-- Four consecutive odd zeros must straddle a multiple of 9. -/
theorem center (L : Local g) (H : Obstruction g k) (hk : 10 ≤ k) :
    ∃ m, (m = 2*k+3 ∨ m = 2*k+5) ∧ m % 18 = 9 := by
  have bad (a : Nat) (ha : 2*k+1 ≤ 3*a) (hb : 3*a ≤ 2*k+7)
      (hc : a % 6 = 1 ∨ a % 6 = 5) : False := by
    have hz := H.zeros (3*a) ha hb (by omega)
    have hh := L.three (3*a) a (3*a-1) (3*a-3) (by omega) (by omega)
      rfl (by omega) (by omega)
    exact (hh.1.mp hz) (L.zero a (by omega) hc)
  by_cases h : (2*k+3) % 18 = 9
  · exact ⟨_, Or.inl rfl, h⟩
  by_cases j : (2*k+5) % 18 = 9
  · exact ⟨_, Or.inr rfl, j⟩
  have e : ∃ a, 2*k+1 ≤ 3*a ∧ 3*a ≤ 2*k+7 ∧ (a%6 = 1 ∨ a%6 = 5) := by
    have := Nat.mod_lt k (by decide : 0 < 9)
    by_cases t : k%9 ≤ 1
    · exact ⟨6*(k/9)+1, by omega⟩
    by_cases v : k%9 ≤ 7
    · exact ⟨6*(k/9)+5, by omega⟩
    exact ⟨6*(k/9)+7, by omega⟩
  obtain ⟨a,ha,hb,hc⟩ := e
  exact False.elim (bad a ha hb hc)

/-- m = 2r+1. Examine the transitions into and out of the central block. -/
theorem left (L : Local g) (H : Obstruction g k) (r : Nat)
    (hr : 10 ≤ r) (res : r%36 = 4 ∨ r%36 = 22)
    (lo : k+1 ≤ r) (hi : r+1 ≤ k+3) : False := by
  have l := H.link r lo (by omega)
  have h := H.link (r+1) (by omega) hi
  rw [show 3*(r+1)+1 = 3*r+4 by omega, show 3*(r+1) = 3*r+3 by omega,
      show 2*(r+1) = 2*r+2 by omega] at h
  have z := L.zero (3*r+1) (by omega) (by omega)
  obtain ⟨hc, hd⟩ := l.1 (by omega)
  have d := L.two (2*r) r (by omega) (by omega) rfl
  have nr : g r ≠ 1 := fun e => hd (d.2.mpr e)
  have z' := L.zero (r+1) (by omega) (by omega)
  have d' := L.four (2*r+2) (r+1) (2*r+1) (by omega) (by omega) (by omega) rfl
  have zm := H.zeros (2*r+1) (by omega) (by omega) (by omega)
  have one := d'.mpr ⟨by omega, by omega⟩
  have nb : g (3*r+4) ≠ 1 := fun e => (h.2.1 e).2 one
  have nc := (h.1 nb).1
  have mid := (L.three (3*r+3) (r+1) (3*r+2) (3*r)
    (by omega) (by omega) (by omega) rfl rfl).2 z'
  have p := L.two (3*r+2) (3*(r/2)+1) (by omega) (by omega) (by omega)
  have hp : g (3*(r/2)+1) = 1 := by
    apply Classical.byContradiction
    intro e
    have eq := p.1.mpr e
    exact nc (mid.2.mpr ⟨Or.inl eq, by omega, hc⟩)
  rcases res with ha | ha
  · have hz := L.zero (3*(r/2)+1) (by omega) (by omega)
    omega
  have zz := L.zero (r/2) (by omega) (by omega)
  have prev := L.four r (r/2) (r-1) (by omega) (by omega) (by omega) (by omega)
  have pr : g (r-1) ≠ 0 := by omega
  have zz' := (L.three (3*r-3) (r-1) (3*r-4) (3*r-6)
    (by omega) (by omega) (by omega) (by omega) (by omega)).1.mpr pr
  have next := L.four (3*(r/2)+1) ((3*(r/2)+1)/2) (3*(r/2))
    (by omega) (by omega) (by omega) rfl
  have base := (L.six (3*r) (3*(r/2)) r (3*r-3)
    (by omega) (by omega) (by omega) rfl (by omega)).mpr
      ⟨(next.mp hp).2, nr, by omega⟩
  have nz : g (3*r+3) ≠ 1 := fun e => (mid.1.mp e).2 base
  have last := L.zero (3*(r/2)+2) (by omega) (by omega)
  exact nb ((L.four (3*r+4) (3*(r/2)+2) (3*r+3)
    (by omega) (by omega) (by omega) rfl).mpr ⟨by omega, nz⟩)

/-- m = 2r-1. Examine the two transitions after the central block. -/
theorem right (L : Local g) (H : Obstruction g k) (r : Nat)
    (hr : 10 ≤ r) (res : r%36 = 14 ∨ r%36 = 32)
    (lo : k+1 ≤ r) (hi : r ≤ k+3) : False := by
  have l := H.link r lo hi
  have hz := L.zero (3*r+1) (by omega) (by omega)
  have nb : g (3*r+1) ≠ 1 := by omega
  have nd := (l.1 nb).2
  have dm := H.zeros (2*r-1) (by omega) (by omega) (by omega)
  have d := L.four (2*r) r (2*r-1) (by omega) (by omega) rfl (by omega)
  -- When g(r)=1 the options at 2r are exactly 0 and 1.
  have nr : g r ≠ 1 := by
    intro e
    exact nd (L.fourTwo (2*r) r (2*r-1) (by omega) (by omega) rfl (by omega) e dm)
  have rt := L.two r (r/2) (by omega) (by omega) (by omega)
  have eq : g (r/2) = 1 := by omega
  rcases res with ha | ha
  · have z := L.zero (r/2) (by omega) (by omega)
    omega
  let w := (2*r+2)/3
  have z := L.zero (w/2) (by unfold w; omega) (by unfold w; omega)
  have pos := L.three (r+1) (w/2) r (r-2)
    (by omega) (by omega) (by unfold w; omega) rfl (by omega)
  have pp : g (r+1) ≠ 0 := fun e => (pos.1.mp e) z
  have c := (L.three (3*r+3) (r+1) (3*r+2) (3*r)
    (by omega) (by omega) (by omega) rfl rfl).1.mpr pp
  have next := (L.six (2*r+2) (r+1) w (2*r-1)
    (by omega) (by omega) (by omega) (by unfold w; omega) (by omega)).mp (l.2.2 nb c)
  have v := (pos.2 z).1
  have u := L.four w (w/2) (w-1) (by unfold w; omega) (by unfold w; omega)
    (by unfold w; omega) (by unfold w; omega)
  have a : g (r-2) = 1 := by omega
  have b : g (w-1) = 1 := by omega
  have pre := (L.six (r-2) ((r-2)/2) ((w-2)/2) (r-5)
    (by omega) (by omega) (by omega) (by unfold w; omega) (by omega)).mp a
  have prev := (L.two (w-2) ((w-2)/2)
    (by unfold w; omega) (by unfold w; omega) (by unfold w; omega)).1.mpr pre.2.1
  exact L.adj (w-1) (w-2) (by unfold w; omega) (by unfold w; omega) (b.trans prev.symm)

theorem no_obstruction (L : Local g) (hk : 10 ≤ k) : ¬ Obstruction g k := by
  intro H
  obtain ⟨m,hm,hm'⟩ := center L H hk
  have casesM : m%72 = 9 ∨ m%72 = 27 ∨ m%72 = 45 ∨ m%72 = 63 := by omega
  by_cases h : m%72 = 9 ∨ m%72 = 45
  · exact left L H (m/2) (by omega) (by omega) (by omega) (by omega)
  exact right L H (m/2+1) (by omega) (by omega) (by omega) (by omega)

#print axioms no_obstruction
end RestrictedMark
