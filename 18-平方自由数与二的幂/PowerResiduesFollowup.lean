import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination
import PowerResidues

set_option warningAsError true

open scoped BigOperators

namespace SquarefreePlusPower

/-- The multiplicative order of 2 modulo m, when 2 is coprime to m. -/
noncomputable def orderTwo (m : ℕ) (h : Nat.Coprime 2 m) : ℕ :=
  orderOf (ZMod.unitOfCoprime 2 h)

theorem powerResidue_eq_iff {m : ℕ} (h : Nat.Coprime 2 m) (e f : ℕ) :
    powerResidue m e = powerResidue m f ↔ e ≡ f [MOD orderTwo m h] := by
  rw [orderTwo, ← pow_eq_pow_iff_modEq]
  let u := ZMod.unitOfCoprime 2 h
  have hcoe : ((↑(u ^ e) : ZMod m) = ↑(u ^ f)) ↔ u ^ e = u ^ f :=
    ⟨fun hu => Units.ext hu, congrArg (fun v : (ZMod m)ˣ => (v : ZMod m))⟩
  change _ ↔ u ^ e = u ^ f
  rw [← hcoe]
  dsimp only [u]
  have hcast :
      (((2 ^ e : ℕ) : ZMod m) = ((2 ^ f : ℕ) : ZMod m)) ↔
        powerResidue m e = powerResidue m f :=
    ZMod.natCast_eq_natCast_iff' (2 ^ e) (2 ^ f) m
  simpa only [Nat.cast_pow, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    using hcast.symm

theorem orderTwo_dvd_totient {m : ℕ} (h : Nat.Coprime 2 m) :
    orderTwo m h ∣ m.totient :=
  orderOf_dvd_of_pow_eq_one (ZMod.pow_totient _)

theorem oddPrime_coprime_two {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    Nat.Coprime 2 p :=
  (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)

theorem prime_dvd_orderTwo_square {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hn : powerResidue (p ^ 2) (p - 1) ≠ 1) :
    p ∣ orderTwo (p ^ 2) ((oddPrime_coprime_two hp hp2).pow_right 2) := by
  let h := (oddPrime_coprime_two hp hp2).pow_right 2
  let d := orderTwo (p ^ 2) h
  have hd : d ∣ p * (p - 1) := by
    simpa [Nat.totient_prime_pow_succ hp] using (orderTwo_dvd_totient h)
  have hsize : 1 < p ^ 2 := lt_of_lt_of_le (by omega : 1 < p)
    (Nat.le_self_pow (by decide) _)
  have hnd : ¬ d ∣ p - 1 := by
    intro hdiv
    have hmod : p - 1 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdiv
    have he := (powerResidue_eq_iff h (p - 1) 0).mpr hmod
    exact hn (he.trans (Nat.mod_eq_of_lt hsize))
  by_contra hpd
  have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
  exact hnd (hcop.dvd_of_dvd_mul_left hd)

theorem orderTwo_dvd_iff {m : ℕ} (h : Nat.Coprime 2 m) (e : ℕ) :
    orderTwo m h ∣ e ↔ 2 ^ e ≡ 1 [MOD m] := by
  rw [← Nat.modEq_zero_iff_dvd, ← powerResidue_eq_iff h e 0]
  rfl

private theorem one_add_pow_of_square_zero {R : Type*} [CommRing R] {x : R}
    (hx : x ^ 2 = 0) (k : ℕ) : (1 + x) ^ k = 1 + (k : R) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (k : R) * hx

/-- The order at an odd prime square is its order at the prime, multiplied by p
exactly in the non-Wieferich case. -/
theorem orderTwo_primeSquare {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    let h := oddPrime_coprime_two hp hp2
    orderTwo (p ^ 2) (h.pow_right 2) =
      if powerResidue (p ^ 2) (p - 1) = 1 then orderTwo p h else p * orderTwo p h := by
  dsimp only
  let h := oddPrime_coprime_two hp hp2
  let hsq := h.pow_right 2
  let d := orderTwo p h
  let D := orderTwo (p ^ 2) hsq
  change D = if powerResidue (p ^ 2) (p - 1) = 1 then d else p * d
  have hd : d ∣ p - 1 := by
    simpa [Nat.totient_prime hp] using orderTwo_dvd_totient h
  have hdD : d ∣ D := (orderTwo_dvd_iff h D).mpr
    (((orderTwo_dvd_iff hsq D).mp dvd_rfl).of_dvd (by simp [pow_two]))
  have hstep : D ∣ p * d := by
    have hret : 2 ^ d ≡ 1 [MOD p] := (orderTwo_dvd_iff h d).mp dvd_rfl
    have hpos : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_pow' d 1
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hpos).mp hret.symm
    have hpow : 2 ^ d = 1 + p * k := by omega
    let x : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))
    have hpzero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hzero : x ^ 2 = 0 := by simp [x, mul_pow, hpzero]
    have hpx : (p : ZMod (p ^ 2)) * x = 0 := by
      change (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) = 0
      rw [← mul_assoc, ← pow_two, hpzero, zero_mul]
    have hcast : (((2 ^ d : ℕ) : ZMod (p ^ 2))) = 1 + x := by
      simp only [hpow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, x]
    apply (orderTwo_dvd_iff hsq (p * d)).mpr
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.mul_comm p d, Nat.pow_mul, Nat.cast_pow, hcast,
      one_add_pow_of_square_zero hzero, hpx, add_zero, Nat.cast_one]
  have hppred : ¬p ∣ p - 1 :=
    fun hdiv => (by omega : ¬p ≤ p - 1) (Nat.le_of_dvd (by omega) hdiv)
  split_ifs with hw
  · have hsize : 1 < p ^ 2 := lt_of_lt_of_le (by omega : 1 < p)
      (Nat.le_self_pow (by decide) _)
    have hDpred : D ∣ p - 1 :=
      (orderTwo_dvd_iff hsq (p - 1)).mpr (hw.trans (Nat.mod_eq_of_lt hsize).symm)
    have hcop : D.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (fun hdiv => hppred (hdiv.trans hDpred))).symm
    exact Nat.dvd_antisymm (hcop.dvd_of_dvd_mul_left hstep) hdD
  · have hcop : p.Coprime d :=
      hp.coprime_iff_not_dvd.mpr (fun hdiv => hppred (hdiv.trans hd))
    exact Nat.dvd_antisymm hstep
      (hcop.mul_dvd_of_dvd_of_dvd (prime_dvd_orderTwo_square hp hp2 hw) hdD)

/-- Any target is hit at exponents in at most one class modulo a divisor of the order. -/
theorem badExponents_project {m d q : ℕ} (a : ℕ) (hq : q ∣ d)
    (hperiod : ∀ e f, powerResidue m e = powerResidue m f → e ≡ f [MOD d]) :
    ∃ r : ℕ, ∀ e, powerResidue m e = a % m → e % q = r := by
  by_cases h : ∃ f, powerResidue m f = a % m
  · obtain ⟨f, hf⟩ := h
    exact ⟨f % q, fun e he => (hperiod e f (he.trans hf.symm)).of_dvd hq⟩
  · exact ⟨0, fun e he => (h ⟨e, he⟩).elim⟩

/-- A class avoiding a finite set, with an option to forbid zero in that set. -/
theorem finiteBadResidues_leaveRoom (bad : Finset ℕ) {q : ℕ} (h : bad.card < q) :
    ∃ r < q, r ∉ bad := by
  by_contra! hall
  have hsub : Finset.range q ⊆ bad := fun r hr => hall r (Finset.mem_range.mp hr)
  exact (Nat.not_le_of_lt h) (by simpa using Finset.card_le_card hsub)

/-- CRT glues local choices into a whole class with a representative in [1, product]. -/
theorem boundedCRT (Q : Finset ℕ) (r : ℕ → ℕ)
    (hpos : ∀ q ∈ Q, q ≠ 0) (hcop : Set.Pairwise (↑Q : Set ℕ) Nat.Coprime) :
    ∃ e, 0 < e ∧ e ≤ ∏ q ∈ Q, q ∧ ∀ q ∈ Q, e ≡ r q [MOD q] := by
  let P := ∏ q ∈ Q, q
  let s := Nat.chineseRemainderOfFinset r id Q hpos hcop
  have hs : s.val < P := Nat.chineseRemainderOfFinset_lt_prod r id hpos hcop
  by_cases he : s.val = 0
  · refine ⟨P, by omega, le_rfl, fun q hq => ?_⟩
    have hdiv : q ∣ P := Finset.dvd_prod_of_mem id hq
    exact (Nat.modEq_zero_iff_dvd.mpr hdiv).trans (by simpa [he] using s.property q hq)
  · exact ⟨s.val, Nat.pos_of_ne_zero he, hs.le, s.property⟩

/-- Cardinality-controlled local exclusions for finitely many coprime moduli. -/
theorem finiteAvoidanceCRT (Q : Finset ℕ) (bad : ℕ → Finset ℕ)
    (hcard : ∀ q ∈ Q, (bad q).card < q)
    (hcop : Set.Pairwise (↑Q : Set ℕ) Nat.Coprime) :
    ∃ e, 0 < e ∧ e ≤ ∏ q ∈ Q, q ∧ ∀ q ∈ Q, e % q ∉ bad q := by
  classical
  have hlocal : ∀ q ∈ Q, ∃ r < q, r ∉ bad q :=
    fun q hq => finiteBadResidues_leaveRoom (bad q) (hcard q hq)
  let r (q : ℕ) := if hq : q ∈ Q then Classical.choose (hlocal q hq) else 0
  obtain ⟨e, he, hbound, hmod⟩ :=
    boundedCRT Q r (fun q hq => Nat.ne_of_gt (Nat.zero_lt_of_lt (hcard q hq))) hcop
  refine ⟨e, he, hbound, fun q hq => ?_⟩
  have hr : r q < q ∧ r q ∉ bad q := by
    simpa [r, hq] using Classical.choose_spec (hlocal q hq)
  have hm := hmod q hq
  change e % q = r q % q at hm
  rw [hm, Nat.mod_eq_of_lt hr.1]
  exact hr.2

/-- All positive exponents in the chosen CRT class avoid S and the three special squares.
S consists of non-Wieferich odd primes and may itself contain 13. -/
theorem safeExponentCRT (S : Finset ℕ) (a : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 2 < p ∧ powerResidue (p ^ 2) (p - 1) ≠ 1) :
    ∃ e, 0 < e ∧ e < ∏ q ∈ insert 13 S, q ∧
      ∀ f, f ≡ e [MOD ∏ q ∈ insert 13 S, q] →
        (∀ p ∈ S, powerResidue (p ^ 2) f ≠ a % (p ^ 2)) ∧
        powerResidue (13 ^ 2) f ≠ a % (13 ^ 2) ∧
        powerResidue (1093 ^ 2) f ≠ a % (1093 ^ 2) ∧
        powerResidue (3511 ^ 2) f ≠ a % (3511 ^ 2) := by
  classical
  let Q := insert 13 S
  let P := ∏ q ∈ Q, q
  obtain ⟨r13, hr13pos, hr13lt, hr13⟩ := knownSquaresLeaveExponentClass a
  have hlocal (p : ℕ) (hp : p ∈ S) :
      ∃ r < p, ∀ f, f % p = r → powerResidue (p ^ 2) f ≠ a % (p ^ 2) := by
    obtain ⟨prime, hgt, hnon⟩ := hS p hp
    have hc := (oddPrime_coprime_two prime hgt).pow_right 2
    obtain ⟨bad, hbad⟩ := badExponents_project a
      (prime_dvd_orderTwo_square prime hgt hnon)
      (fun e f => (powerResidue_eq_iff hc e f).mp)
    obtain ⟨r, hlt, hr⟩ := finiteBadResidues_leaveRoom {bad}
      (by simpa using (show 1 < p by omega))
    exact ⟨r, hlt, fun f hf he => hr (Finset.mem_singleton.mpr (hf.symm.trans (hbad f he)))⟩
  let r (p : ℕ) := if p = 13 then r13 else
    if hp : p ∈ S then Classical.choose (hlocal p hp) else 0
  have hQprime (q : ℕ) (hq : q ∈ Q) : Nat.Prime q := by
    rcases Finset.mem_insert.mp hq with hq | hq
    · simpa [hq] using (by decide : Nat.Prime 13)
    · exact (hS q hq).1
  have hcop : Set.Pairwise (↑Q : Set ℕ) Nat.Coprime :=
    fun x hx y hy hxy => (Nat.coprime_primes (hQprime x hx) (hQprime y hy)).mpr hxy
  have hdvd (q : ℕ) (hq : q ∈ Q) : q ∣ P := Finset.dvd_prod_of_mem id hq
  have h13 : 13 ∈ Q := Finset.mem_insert_self _ _
  obtain ⟨e, hpos, hle, hmod⟩ := boundedCRT Q r (fun q hq => (hQprime q hq).ne_zero) hcop
  have hmod13 : e % 13 = r13 := by
    simpa [r, Nat.ModEq, Nat.mod_eq_of_lt hr13lt] using hmod 13 h13
  have hne : e ≠ P := by
    intro he
    have : e % 13 = 0 := Nat.modEq_zero_iff_dvd.mpr (he ▸ hdvd 13 h13)
    omega
  refine ⟨e, hpos, lt_of_le_of_ne hle hne, fun f hf => ?_⟩
  have hf13' : f % 13 = e % 13 := hf.of_dvd (hdvd 13 h13)
  have hf13 : f % 13 = r13 := hf13'.trans hmod13
  refine ⟨fun p hp => ?_, hr13 f hf13⟩
  by_cases heq : p = 13
  · exact heq ▸ (hr13 f hf13).1
  · have hr : r p < p ∧
        ∀ g, g % p = r p → powerResidue (p ^ 2) g ≠ a % (p ^ 2) := by
      simpa [r, heq, hp] using Classical.choose_spec (hlocal p hp)
    have hpQ : p ∈ Q := Finset.mem_insert_of_mem hp
    have hm : f % p = r p % p := (hf.of_dvd (hdvd p hpQ)).trans (hmod p hpQ)
    exact hr.2 f (hm.trans (Nat.mod_eq_of_lt hr.1))

/-- The maximum hits a single residue class can have in a positive interval of H slots. -/
def intervalCapacity (H d : ℕ) : ℕ := (H - 1) / d + 1

theorem shortIntervalAvoidance (S : Finset ℕ) (a H : ℕ) (d : ℕ → ℕ)
    (hperiod : ∀ p ∈ S, ∀ e f,
      powerResidue (p ^ 2) e = powerResidue (p ^ 2) f → e ≡ f [MOD d p])
    (hbudget : (∑ p ∈ S, intervalCapacity H (d p)) < H) :
    ∃ e, 0 < e ∧ e ≤ H ∧ ∀ p ∈ S, powerResidue (p ^ 2) e ≠ a % (p ^ 2) := by
  let B (p : ℕ) := (Finset.range H).filter fun i =>
    powerResidue (p ^ 2) (i + 1) = a % (p ^ 2)
  have hcard (p : ℕ) (hp : p ∈ S) : (B p).card ≤ intervalCapacity H (d p) := by
    rw [← Finset.card_range (intervalCapacity H (d p))]
    apply Finset.card_le_card_of_injOn (fun i => i / d p)
    · intro i hi
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro i hi j hj hd
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hmod := (hperiod p hp (i + 1) (j + 1)
        (hi'.trans hj'.symm)).add_right_cancel' 1
      change i % d p = j % d p at hmod
      change i / d p = j / d p at hd
      calc
        i = i % d p + d p * (i / d p) := (Nat.mod_add_div _ _).symm
        _ = j % d p + d p * (j / d p) := by rw [hmod, hd]
        _ = j := Nat.mod_add_div _ _
  have hu : (S.biUnion B).card < H :=
    lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard)) hbudget
  obtain ⟨i, hi, hmiss⟩ := finiteBadResidues_leaveRoom (S.biUnion B) hu
  refine ⟨i + 1, by omega, by omega, fun p hp h => hmiss ?_⟩
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩⟩

/-- A reciprocal-period sum below one third gives the linear exponent bound. -/
theorem linearIntervalAvoidance (S : Finset ℕ) (a : ℕ) (d : ℕ → ℕ)
    (hd : ∀ p ∈ S, 0 < d p)
    (hperiod : ∀ p ∈ S, ∀ e f,
      powerResidue (p ^ 2) e = powerResidue (p ^ 2) f → e ≡ f [MOD d p])
    (hweight : (∑ p ∈ S, (1 : ℚ) / (d p : ℚ)) < 1 / 3) :
    ∃ e, 0 < e ∧ e ≤ max 1 ((3 * S.card + 1) / 2) ∧
      ∀ p ∈ S, powerResidue (p ^ 2) e ≠ a % (p ^ 2) := by
  let H := max 1 ((3 * S.card + 1) / 2)
  have hH : 0 < H := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hthree : 3 * S.card ≤ 2 * H := by
    have hceil : 3 * S.card ≤ 2 * ((3 * S.card + 1) / 2) := by omega
    exact hceil.trans (Nat.mul_le_mul_left 2 (le_max_right _ _))
  apply shortIntervalAvoidance S a H d hperiod
  have hcap (p : ℕ) (hp : p ∈ S) :
      (intervalCapacity H (d p) : ℚ) ≤ 1 + (H : ℚ) * (1 / (d p : ℚ)) := by
    have hden : 0 < (d p : ℚ) := by exact_mod_cast hd p hp
    have hprod : (H - 1) / d p * d p ≤ H :=
      (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hcast : (((H - 1) / d p : ℕ) : ℚ) * (d p : ℚ) ≤ (H : ℚ) := by
      exact_mod_cast hprod
    have hdiv := (le_div_iff₀ hden).mpr hcast
    simpa [intervalCapacity, add_comm, div_eq_mul_inv] using add_le_add_left hdiv 1
  have hcard : 3 * (S.card : ℚ) ≤ 2 * (H : ℚ) := by exact_mod_cast hthree
  have hHq : 0 < (H : ℚ) := by exact_mod_cast hH
  have hsum : ((∑ p ∈ S, intervalCapacity H (d p) : ℕ) : ℚ) < (H : ℚ) := calc
    ((∑ p ∈ S, intervalCapacity H (d p) : ℕ) : ℚ)
        ≤ ∑ p ∈ S, (1 + (H : ℚ) * (1 / (d p : ℚ))) := by
      simpa only [Nat.cast_sum] using Finset.sum_le_sum hcap
    _ = (S.card : ℚ) + (H : ℚ) * (∑ p ∈ S, (1 : ℚ) / (d p : ℚ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ < (S.card : ℚ) + (H : ℚ) * (1 / 3) :=
      add_lt_add_left (mul_lt_mul_of_pos_left hweight hHq) _
    _ ≤ (H : ℚ) := by linarith
  exact_mod_cast hsum

private theorem period_of_checked_return {m D : ℕ} (h : Nat.Coprime 2 m)
    (hD : 0 < D) (hreturn : powerResidue m D = powerResidue m 0)
    (hfirst : ∀ r : Fin D, powerResidue m r.val = powerResidue m 0 → r.val = 0) :
    orderTwo m h = D := by
  let d := orderTwo m h
  have hdD : d ∣ D := (orderTwo_dvd_iff h D).mpr hreturn
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdD hD
  have hle : d ≤ D := Nat.le_of_dvd hD hdD
  by_contra hne
  have hlt : d < D := lt_of_le_of_ne hle hne
  have hret : powerResidue m d = powerResidue m 0 :=
    (orderTwo_dvd_iff h d).mp dvd_rfl
  exact (Nat.ne_of_gt hpos) (hfirst ⟨d, hlt⟩ hret)

private theorem checkedPeriod {m D : ℕ} (h : Nat.Coprime 2 m)
    (hD : 0 < D) (hreturn : powerResidue m D = powerResidue m 0)
    (hfirst : ∀ r : Fin D, powerResidue m r.val = powerResidue m 0 → r.val = 0)
    (e f : ℕ) :
    powerResidue m e = powerResidue m f → e ≡ f [MOD D] := by
  rw [← period_of_checked_return h hD hreturn hfirst]
  exact (powerResidue_eq_iff h e f).mp

/-- For the seven concrete primes, every target admits a safe exponent at most nine. -/
theorem sevenPrimes_shortBound (a : ℕ) :
    ∃ e, 0 < e ∧ e ≤ 9 ∧ ∀ p ∈ ({3, 5, 7, 11, 13, 1093, 3511} : Finset ℕ),
      powerResidue (p ^ 2) e ≠ a % (p ^ 2) := by
  let d (p : ℕ) :=
    if p = 3 then 6 else if p = 5 then 20 else if p = 7 then 21 else
    if p = 11 then 110 else if p = 13 then 156 else if p = 1093 then 364 else 1755
  apply shortIntervalAvoidance _ a 9 d
  · intro p hp e f
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkedPeriod (m := 3 ^ 2) (D := 6) (by decide) (by decide)
        (by decide) (by decide +kernel) e f
    · exact checkedPeriod (m := 5 ^ 2) (D := 20) (by decide) (by decide)
        (by decide) (by decide +kernel) e f
    · exact checkedPeriod (m := 7 ^ 2) (D := 21) (by decide) (by decide)
        (by decide) (by decide +kernel) e f
    · exact checkedPeriod (m := 11 ^ 2) (D := 110) (by decide) (by decide)
        (by decide) (by decide +kernel) e f
    · exact (exactPeriods e f).1.mp
    · exact (exactPeriods e f).2.1.mp
    · exact (exactPeriods e f).2.2.mp
  · decide +kernel

/-- The seven-prime bound cannot be reduced, even if the target is restricted to odd numbers. -/
theorem sevenPrimes_sharpWitness :
    ∃ a : ℕ, a % 2 = 1 ∧ 2 ^ 9 < a ∧
      ∀ i : Fin 8, ∃ p ∈ ({3, 5, 7, 11, 13, 1093, 3511} : Finset ℕ),
        powerResidue (p ^ 2) (i.val + 1) = a % (p ^ 2) := by
  refine ⟨6020639494541694981029, by decide, by decide, ?_⟩
  decide +kernel

/-- Positivity and avoidance of the only relevant odd prime squares imply squarefreeness. -/
theorem squarefree_sub_of_avoid (a e : ℕ) (ha : a % 2 = 1) (he : 0 < e)
    (hpositive : 2 ^ e < a)
    (havoid : ∀ p, Nat.Prime p → 2 < p → p ^ 2 ≤ a - 2 ^ e →
      powerResidue (p ^ 2) e ≠ a % (p ^ 2)) :
    Squarefree (a - 2 ^ e) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hd : p ^ 2 ∣ a - 2 ^ e := by simpa [pow_two] using hdiv
  rcases eq_or_lt_of_le hp.two_le with htwo | hodd
  · subst p
    have hd2 : 2 ∣ a - 2 ^ e := (by decide : 2 ∣ 2 ^ 2).trans hd
    have hpow : 2 ∣ (2 : ℕ) ^ e := dvd_pow_self _ he.ne'
    have hsum : 2 ∣ a := by
      rw [← Nat.sub_add_cancel hpositive.le]
      exact dvd_add hd2 hpow
    exact (by omega : a % 2 ≠ 0) (Nat.modEq_zero_iff_dvd.mpr hsum)
  · exact havoid p hp hodd (Nat.le_of_dvd (by omega) hd)
      ((Nat.modEq_iff_dvd' hpositive.le).mpr hd)

/-- A short-interval certificate gives a representation if its prime set covers
the possible square divisors and the interval lies below the positivity bound. -/
theorem squarefree_from_shortInterval (S : Finset ℕ) (a H : ℕ) (d : ℕ → ℕ)
    (ha : a % 2 = 1) (hpositive : 2 ^ H < a)
    (hS : ∀ p, Nat.Prime p → 2 < p → p ^ 2 ≤ a - 2 → p ∈ S)
    (hperiod : ∀ p ∈ S, ∀ e f,
      powerResidue (p ^ 2) e = powerResidue (p ^ 2) f → e ≡ f [MOD d p])
    (hbudget : (∑ p ∈ S, intervalCapacity H (d p)) < H) :
    ∃ e, 0 < e ∧ e ≤ H ∧ 2 ^ e < a ∧ Squarefree (a - 2 ^ e) := by
  obtain ⟨e, he, hle, havoid⟩ := shortIntervalAvoidance S a H d hperiod hbudget
  have hpow : 2 ^ e < a := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle).trans_lt hpositive
  have htwo : 2 ≤ 2 ^ e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he)
  exact ⟨e, he, hle, hpow, squarefree_sub_of_avoid a e ha he hpow
    (fun p hp hj hs => havoid p (hS p hp hj (by omega)))⟩

#print axioms powerResidue_eq_iff
#print axioms orderTwo_dvd_totient
#print axioms prime_dvd_orderTwo_square
#print axioms orderTwo_primeSquare
#print axioms badExponents_project
#print axioms finiteBadResidues_leaveRoom
#print axioms boundedCRT
#print axioms finiteAvoidanceCRT
#print axioms safeExponentCRT
#print axioms shortIntervalAvoidance
#print axioms linearIntervalAvoidance
#print axioms sevenPrimes_shortBound
#print axioms sevenPrimes_sharpWitness
#print axioms squarefree_sub_of_avoid
#print axioms squarefree_from_shortInterval

end SquarefreePlusPower
