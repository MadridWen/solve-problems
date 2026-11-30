import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.IntervalCases

/-! The denominator construction in section 1. Primality of the input is unnecessary. -/
namespace MersenneFractions

/-- An integer form of 4/p = 1/a + 1/b + 1/c with positive denominators. -/
def Decomposition (p a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 4 * a * b * c = p * (a*b + b*c + c*a)

/-- Any admissible modulus 4h-1 gives three explicit positive denominators. -/
theorem build {p h s t : ℕ} (hp : 0 < p) (hh : 0 < h)
    (hsd : s ∣ h) (htd : t ∣ h)
    (hcover : 4*h-1 ∣ p+4*s*t) : ∃ a b c, Decomposition p a b c := by
  obtain ⟨r, hr⟩ := hcover
  have he : 4*h*r = p + 4*(s*t) + r := by
    have he' : (4*h-1) + 1 = 4*h := by omega
    calc
      4*h*r = ((4*h-1)+1)*r := by rw [he']
      _ = p+4*(s*t)+r := by rw [Nat.add_mul, ← hr]; ring
  rw [Nat.mul_assoc] at he
  let a := h*r - s*t
  have ha : a + s*t = h*r := by dsimp [a]; omega
  have h4 : 4*a = p+r := by omega
  have hap : 0 < a := by omega
  have hbp : 0 < h*p := Nat.mul_pos hh hp
  have hd₀ : s*t ∣ h*h := Nat.mul_dvd_mul hsd htd
  have hd₁ : s*t ∣ h * (h*r) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left hd₀ _
  have hd₂ : s*t ∣ h*a := by
    rw [← ha, Nat.mul_add] at hd₁
    exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr hd₁
  have hd₃ : s*t ∣ a*(h*p) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a h]
    exact dvd_mul_of_dvd_left hd₂ _
  obtain ⟨c, hc⟩ := hd₃
  have hcp : 0 < c := by
    by_contra! hn
    have := Nat.mul_pos hap hbp
    simp [show c=0 by omega] at hc
    omega
  refine ⟨a,h*p,c,hap,hbp,hcp,?_⟩
  calc
    4*a*(h*p)*c = p*((4*a)*h*c) := by ring
    _ = p*((p+r)*h*c) := by rw [h4]
    _ = p*(a*(h*p)+(h*p)*c+c*a) := by
      congr 1
      calc
        (p+r)*h*c = (h*p)*c+(h*r)*c := by ring
        _ = a*(h*p)+(h*p)*c+c*a := by rw [← ha, hc]; ring

/-- The literal Egyptian-fraction equation over the rationals. -/
theorem unit_fractions {p h s t : ℕ} (hp : 0 < p) (hh : 0 < h)
    (hsd : s ∣ h) (htd : t ∣ h) (hcover : 4*h-1 ∣ p+4*s*t) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (4 : ℚ) / p = 1 / (a : ℚ) + 1 / (b : ℚ) + 1 / (c : ℚ) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := build hp hh hsd htd hcover
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  have ap : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have bp : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have cp : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have pp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_add_div _ _ ap bp, div_add_div _ _ (mul_ne_zero ap bp) cp,
    div_eq_div_iff pp (mul_ne_zero (mul_ne_zero ap bp) cp)]
  have rhs : (4:ℚ)*a*b*c = p*(a*b+b*c+c*a) := by exact_mod_cast he
  linarith only [rhs]

/-- Any hit in the reduced Mersenne residue list obeys the size cutoff.
This applies to all exponents rather than a bounded search. -/
theorem residue_cutoff {p m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    (hd : 2^m-1 ∣ p+2^j) : 2^(m-1)-1 ≤ p := by
  have hpow : 2^m = 2^(m-1)*2 := by
    rw [← pow_succ, show m-1+1=m by omega]
  have hpos : 0 < 2^j := Nat.two_pow_pos _
  have hle := Nat.le_of_dvd (show 0 < p+2^j by omega) hd
  have hbound : 2^j ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The original divisor-pair test, with h=2^(m-2). -/
def Hit (p m : ℕ) : Prop := 2 ≤ m ∧ ∃ s t : ℕ,
  s ∣ 2^(m-2) ∧ t ∣ 2^(m-2) ∧ (2^m-1) ∣ p+4*s*t

/-- The original Mersenne divisibility condition implies the actual equation. -/
theorem fractions_of_hit {p m : ℕ} (hp : 0 < p) (hit : Hit p m) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (4 : ℚ)/p = 1/(a : ℚ) + 1/(b : ℚ) + 1/(c : ℚ) := by
  obtain ⟨hm,s,t,hs,ht,hd⟩ := hit
  have he : 2^m = 4*2^(m-2) := by
    conv_lhs => rw [show m=2+(m-2) by omega, pow_add]
    rfl
  rw [he] at hd
  exact unit_fractions hp (Nat.two_pow_pos _) hs ht hd

private theorem power_residue (e m : ℕ) :
    2^e ≡ 2^(e%m) [MOD 2^m-1] := by
  have h := Nat.modEq_sub (show 1 ≤ 2^m by exact Nat.two_pow_pos _)
  have hpow := (h.pow (e/m)).mul_left (2^(e%m))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hpow
  exact hpow

theorem hit_two (p : ℕ) : Hit p 2 ↔ 3 ∣ p+4 := by
  simp [Hit]

/-- Exact equivalence to the short list of negative powers of two. -/
theorem hit_iff_residue (p m : ℕ) (hm : 3 ≤ m) :
    Hit p m ↔ ∃ j < m, 2^m-1 ∣ p+2^j := by
  constructor
  · rintro ⟨_,s,t,hs,ht,hd⟩
    obtain ⟨u,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
    obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht
    have hpow : 4 * 2^u * 2^v = 2^(2+u+v) := by rw [pow_add, pow_add]; rfl
    rw [hpow, ← Nat.modEq_zero_iff_dvd] at hd
    exact ⟨_, Nat.mod_lt _ (by omega), Nat.modEq_zero_iff_dvd.mp
      (((power_residue (2+u+v) m).add_left p).symm.trans hd)⟩
  · rintro ⟨j,hj,hd⟩
    let e := if 2≤j then j else m+j
    have he₁ : 2 ≤ e := by dsimp [e]; split <;> omega
    have he₂ : e ≤ 2*m-2 := by dsimp [e]; split <;> omega
    have heq : e%m = j := by
      dsimp [e]
      split
      · exact Nat.mod_eq_of_lt hj
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    let u := min (e-2) (m-2)
    let v := e-2-u
    have hu : u ≤ m-2 := Nat.min_le_right _ _
    have hv : v ≤ m-2 := by dsimp [v,u]; omega
    have hef : 2+u+v=e := by dsimp [v,u]; omega
    have hpow : 4 * 2^u * 2^v = 2^e := by rw [← hef, pow_add, pow_add]; rfl
    refine ⟨by omega,2^u,2^v,pow_dvd_pow _ hu,pow_dvd_pow _ hv,?_⟩
    rw [hpow, ← Nat.modEq_zero_iff_dvd]
    have hh := (power_residue e m).add_left p
    rw [heq] at hh
    exact hh.trans (Nat.modEq_zero_iff_dvd.mpr hd)

/-- A hit descends to any divisor of the exponent that is at least three. -/
theorem descend {p d m : ℕ} (hd : 3 ≤ d) (hdm : d ∣ m) (hm : 3 ≤ m)
    (h : Hit p m) : Hit p d := by
  obtain ⟨j,_,hj⟩ := (hit_iff_residue p m hm).mp h
  have hmod : 2^d-1 ∣ 2^m-1 := by
    obtain ⟨k,rfl⟩ := hdm
    have hcong := (Nat.modEq_sub (show 1 ≤ 2^d from Nat.two_pow_pos _)).pow k
    rw [one_pow, ← pow_mul] at hcong
    exact hcong.symm.dvd'
  apply (hit_iff_residue p d hd).mpr
  refine ⟨j%d, Nat.mod_lt _ (by omega),?_⟩
  apply Nat.modEq_zero_iff_dvd.mp
  exact ((power_residue j d).add_left p).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (hmod.trans hj))

/-- Checking exponents 2, 4 and odd primes gives precisely the same family. -/
theorem reduced_exponents (p : ℕ) :
    (∃ m, Hit p m) ↔ ∃ d, (d = 2 ∨ d = 4 ∨ (d.Prime ∧ Odd d)) ∧ Hit p d := by
  constructor
  · rintro ⟨m,h⟩
    by_cases he : m=2
    · exact ⟨m,Or.inl he,h⟩
    have hm : 3 ≤ m := by have := h.1; omega
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hm with h4 | ⟨d,hp,hd,ho⟩
    · exact ⟨4, Or.inr (Or.inl rfl),descend (by decide) h4 hm h⟩
    · obtain ⟨k,hk⟩ := ho
      have hp2 := hp.two_le
      exact ⟨d,Or.inr (Or.inr ⟨hp,k,hk⟩),descend (by omega) hd hm h⟩
  · rintro ⟨d,_,hd⟩
    exact ⟨d,hd⟩

/-- No member of the Mersenne family handles 79, including arbitrarily large exponents. -/
theorem misses_79 (m : ℕ) : ¬ Hit 79 m := by
  intro h
  have hm := h.1
  by_cases he : m=2
  · subst m
    exact (by decide : ¬ 3 ∣ 79+4) ((hit_two 79).mp h)
  obtain ⟨j,hj,hd⟩ := (hit_iff_residue 79 m (by omega)).mp h
  have cut := residue_cutoff hm hj hd
  have hlim : m < 8 := by
    by_contra! hn
    have hpow : 2^7 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases m <;> interval_cases j <;> norm_num at hd
  omega

/-- Every smaller prime is hit. Together with misses_79 this locates the first gap. -/
theorem smaller_prime_is_hit (p : ℕ) (hp : p.Prime) (hl : p<79) : ∃ m, Hit p m := by
  have checked : ∀ x : Fin 79, x.val.Prime → ∃ m : Fin 8,
      (m.val = 2 ∧ 3 ∣ x.val+4) ∨
      (3 ≤ m.val ∧ ∃ j : Fin m.val, 2^m.val-1 ∣ x.val+2^j.val) := by decide +kernel
  obtain ⟨m, h | h⟩ := checked ⟨p,hl⟩ hp
  · exact ⟨2,(hit_two p).mpr h.2⟩
  · obtain ⟨hm,j,hd⟩ := h
    exact ⟨m.val,(hit_iff_residue p m.val hm).mpr ⟨j.val,j.isLt,hd⟩⟩

#print axioms fractions_of_hit
#print axioms reduced_exponents
#print axioms smaller_prime_is_hit
#print axioms hit_iff_residue
#print axioms misses_79
#print axioms unit_fractions
#print axioms residue_cutoff
end MersenneFractions
