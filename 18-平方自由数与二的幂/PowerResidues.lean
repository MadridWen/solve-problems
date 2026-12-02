import Std

set_option warningAsError true

namespace SquarefreePlusPower

def powerResidue (modulus exponent : Nat) : Nat :=
  2 ^ exponent % modulus

private theorem powerResidue_add (modulus e f : Nat) :
    powerResidue modulus (e + f) =
      (powerResidue modulus e * powerResidue modulus f) % modulus := by
  unfold powerResidue
  rw [Nat.pow_add, Nat.mul_mod]

private theorem powerResidue_period {modulus period : Nat}
    (hm : 1 < modulus) (h : powerResidue modulus period = 1) (e : Nat) :
    powerResidue modulus e = powerResidue modulus (e % period) := by
  have multiple (q : Nat) : powerResidue modulus (period * q) = 1 := by
    induction q with
    | zero => simpa [powerResidue] using Nat.mod_eq_of_lt hm
    | succ q ih =>
      rw [Nat.mul_succ, powerResidue_add, ih, h, Nat.one_mul, Nat.mod_eq_of_lt hm]
  calc
    powerResidue modulus e = powerResidue modulus (e % period + period * (e / period)) :=
      congrArg (powerResidue modulus) (Nat.mod_add_div e period).symm
    _ = powerResidue modulus (e % period) := by
      rw [powerResidue_add, multiple, Nat.mul_one]
      exact Nat.mod_mod _ _

private theorem samePower_iff_sameExponent {modulus period : Nat}
    (hm : 1 < modulus) (hp : 0 < period)
    (hperiod : powerResidue modulus period = 1)
    (hfirst : ∀ r : Fin period, powerResidue modulus r.val = 1 → r.val = 0)
    (e f : Nat) :
    powerResidue modulus e = powerResidue modulus f ↔ e % period = f % period := by
  constructor
  · intro h
    let shift := period - f % period
    have hshift : f % period + shift = period :=
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt f hp))
    have hf : (f + shift) % period = 0 := by
      rw [← Nat.mod_add_mod, hshift, Nat.mod_self]
    have hboth : powerResidue modulus (e + shift) = powerResidue modulus (f + shift) := by
      rw [powerResidue_add, powerResidue_add, h]
    have hreturn : powerResidue modulus ((e + shift) % period) = 1 := by
      rw [← powerResidue_period hm hperiod, hboth, powerResidue_period hm hperiod, hf]
      exact Nat.mod_eq_of_lt hm
    have he := hfirst ⟨(e + shift) % period, Nat.mod_lt _ hp⟩ hreturn
    change (e + shift) % period = 0 at he
    have hsum : f % period + (e + shift) = e + period := by
      rw [Nat.add_left_comm, hshift]
    exact calc
      e % period = (e + period) % period := (Nat.add_mod_right _ _).symm
      _ = (f % period + (e + shift)) % period := congrArg (· % period) hsum.symm
      _ = f % period := by rw [← Nat.add_mod_mod, he, Nat.add_zero, Nat.mod_mod]
  · intro h
    rw [powerResidue_period hm hperiod e, powerResidue_period hm hperiod f, h]

private theorem checks13 :
    powerResidue (13 ^ 2) 156 = 1 ∧
      ∀ r : Fin 156, powerResidue (13 ^ 2) r.val = 1 → r.val = 0 := by
  decide +kernel

private theorem checks1093 :
    powerResidue (1093 ^ 2) 364 = 1 ∧
      ∀ r : Fin 364, powerResidue (1093 ^ 2) r.val = 1 → r.val = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checks3511 :
    powerResidue (3511 ^ 2) 1755 = 1 ∧
      ∀ r : Fin 1755, powerResidue (3511 ^ 2) r.val = 1 → r.val = 0 := by
  decide +kernel

/-- The exact periods are 156, 364, and 1755. -/
theorem exactPeriods (e f : Nat) :
    (powerResidue (13 ^ 2) e = powerResidue (13 ^ 2) f ↔ e % 156 = f % 156) ∧
    (powerResidue (1093 ^ 2) e = powerResidue (1093 ^ 2) f ↔ e % 364 = f % 364) ∧
    (powerResidue (3511 ^ 2) e = powerResidue (3511 ^ 2) f ↔ e % 1755 = f % 1755) :=
  ⟨samePower_iff_sameExponent (by decide) (by decide) checks13.1 checks13.2 e f,
   samePower_iff_sameExponent (by decide) (by decide) checks1093.1 checks1093.2 e f,
   samePower_iff_sameExponent (by decide) (by decide) checks3511.1 checks3511.2 e f⟩

private theorem oneBadResidue {modulus period : Nat} (a : Nat) (hd : 13 ∣ period)
    (hperiod : ∀ e f, powerResidue modulus e = powerResidue modulus f →
      e % period = f % period) :
    ∃ r : Nat, ∀ e, powerResidue modulus e = a % modulus → e % 13 = r := by
  by_cases h : ∃ f, powerResidue modulus f = a % modulus
  · obtain ⟨f, hf⟩ := h
    refine ⟨f % 13, fun e he => ?_⟩
    have hmod := congrArg (· % 13) (hperiod e f (he.trans hf.symm))
    simpa only [Nat.mod_mod_of_dvd _ hd] using hmod
  · exact ⟨0, fun e he => False.elim (h ⟨e, he⟩)⟩

private theorem threeResiduesLeaveRoom (x y z : Nat) :
    ∃ r : Nat, 0 < r ∧ r < 13 ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z := by
  by_cases h : ∃ r : Nat, 0 < r ∧ r < 13 ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z
  · exact h
  · exfalso
    have hit (r : Nat) (hpos : 0 < r) (hlt : r < 13) : r = x ∨ r = y ∨ r = z := by
      by_cases hx : r = x
      · exact Or.inl hx
      · by_cases hy : r = y
        · exact Or.inr (Or.inl hy)
        · by_cases hz : r = z
          · exact Or.inr (Or.inr hz)
          · exact False.elim (h ⟨r, hpos, hlt, hx, hy, hz⟩)
    have h1 := hit 1 (by decide) (by decide)
    have h2 := hit 2 (by decide) (by decide)
    have h3 := hit 3 (by decide) (by decide)
    have h4 := hit 4 (by decide) (by decide)
    omega

/-- For every target, a whole exponent class avoids these three prime squares. -/
theorem knownSquaresLeaveExponentClass (a : Nat) :
    ∃ r : Nat, 0 < r ∧ r < 13 ∧
      ∀ e : Nat, e % 13 = r →
        powerResidue (13 ^ 2) e ≠ a % (13 ^ 2) ∧
        powerResidue (1093 ^ 2) e ≠ a % (1093 ^ 2) ∧
        powerResidue (3511 ^ 2) e ≠ a % (3511 ^ 2) := by
  obtain ⟨x, hx⟩ := oneBadResidue a (by decide : 13 ∣ 156)
    (fun e f => (exactPeriods e f).1.mp)
  obtain ⟨y, hy⟩ := oneBadResidue a (by decide : 13 ∣ 364)
    (fun e f => (exactPeriods e f).2.1.mp)
  obtain ⟨z, hz⟩ := oneBadResidue a (by decide : 13 ∣ 1755)
    (fun e f => (exactPeriods e f).2.2.mp)
  obtain ⟨r, hpos, hlt, hrx, hry, hrz⟩ := threeResiduesLeaveRoom x y z
  exact ⟨r, hpos, hlt, fun e he =>
    ⟨fun h => hrx (he.symm.trans (hx e h)),
     fun h => hry (he.symm.trans (hy e h)),
     fun h => hrz (he.symm.trans (hz e h))⟩⟩

#print axioms exactPeriods
#print axioms knownSquaresLeaveExponentClass

end SquarefreePlusPower
