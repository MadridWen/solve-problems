import Std

/-! Coefficient certificates for the six-row tilings. All arithmetic is exact.
The variable of a polynomial is the width marker z. A Jet contains the first
three coefficients in the independent crossing marker u. -/
namespace SixRows

namespace Coeffs

-- Discard a trailing zero so algebraically equal outputs have identical lists.
def cons (a : Int) (p : List Int) : List Int :=
  if a = 0 ∧ p = [] then [] else a :: p

def eval (z : Int) : List Int → Int
  | [] => 0
  | a :: p => a + z * eval z p

theorem eval_cons (z a : Int) (p : List Int) :
    eval z (cons a p) = a + z * eval z p := by
  unfold cons
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    simp [eval]
  · rfl

def add : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => cons (a+b) (add p q)

theorem eval_add (z : Int) (p q : List Int) :
    eval z (add p q) = eval z p + eval z q := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q =>
      simp only [add,eval_cons,eval,ih,Int.mul_add]
      omega

def scaleAux (a : Int) : List Int → List Int
  | [] => []
  | b :: q => cons (a*b) (scaleAux a q)

theorem eval_scaleAux (z a : Int) (p : List Int) :
    eval z (scaleAux a p) = a * eval z p := by
  induction p with
  | nil => simp [scaleAux,eval]
  | cons b p ih =>
    simp only [scaleAux,eval_cons,eval,ih,Int.mul_add]
    simp [Int.mul_left_comm]

def scale (a : Int) (p : List Int) := if a = 0 then [] else scaleAux a p

theorem eval_scale (z a : Int) (p : List Int) :
    eval z (scale a p) = a * eval z p := by
  unfold scale
  split <;> simp_all [eval,eval_scaleAux]

def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => add (scale a q) (cons 0 (mul p q))

theorem eval_mul (z : Int) (p q : List Int) :
    eval z (mul p q) = eval z p * eval z q := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih =>
    simp [mul,eval,eval_add,eval_scale,eval_cons,ih,Int.add_mul,Int.mul_assoc]

end Coeffs

structure Poly where
  coeffs : List Int
  deriving DecidableEq

namespace Poly

def z : Poly := ⟨[0,1]⟩
def eval (x : Int) (p : Poly) := Coeffs.eval x p.coeffs
instance (n : Nat) : OfNat Poly n := ⟨⟨Coeffs.cons n []⟩⟩
instance : Add Poly := ⟨fun p q => ⟨Coeffs.add p.coeffs q.coeffs⟩⟩
instance : Mul Poly := ⟨fun p q => ⟨Coeffs.mul p.coeffs q.coeffs⟩⟩
instance : Sub Poly := ⟨fun p q => ⟨Coeffs.add p.coeffs (Coeffs.scale (-1) q.coeffs)⟩⟩

def power (p : Poly) : Nat → Poly
  | 0 => 1
  | n+1 => power p n * p

instance : HPow Poly Nat Poly := ⟨power⟩

theorem eval_z (x : Int) : eval x z = x := by simp [eval,z,Coeffs.eval]
theorem eval_add (x : Int) (p q : Poly) : eval x (p+q) = eval x p + eval x q :=
  Coeffs.eval_add _ _ _
theorem eval_mul (x : Int) (p q : Poly) : eval x (p*q) = eval x p * eval x q :=
  Coeffs.eval_mul _ _ _

end Poly

-- Multiplication is the Cauchy product through degree two.
structure Jet where
  c0 : Poly
  c1 : Poly
  c2 : Poly
  deriving DecidableEq

namespace Jet

def const (p : Poly) : Jet := ⟨p,0,0⟩
def u : Jet := ⟨0,1,0⟩
instance (n : Nat) : OfNat Jet n := ⟨const (OfNat.ofNat n)⟩
instance : Add Jet := ⟨fun p q => ⟨p.c0+q.c0,p.c1+q.c1,p.c2+q.c2⟩⟩
instance : Sub Jet := ⟨fun p q => ⟨p.c0-q.c0,p.c1-q.c1,p.c2-q.c2⟩⟩
instance : Mul Jet := ⟨fun p q =>
  ⟨p.c0*q.c0, p.c1*q.c0 + p.c0*q.c1, p.c2*q.c0 + p.c1*q.c1 + p.c0*q.c2⟩⟩
def power (p : Jet) : Nat → Jet
  | 0 => 1
  | n+1 => power p n * p
instance : HPow Jet Nat Jet := ⟨power⟩
end Jet

-- E and F, the nonempty words ending in A and B, share a denominator.
structure Endings where
  den : Jet
  endA : Jet
  endB : Jet

def endings (z u : Jet) : Endings :=
  let a := z^2
  let b := z^3
  ⟨(1-a*u)*(1-b*u^2)-a*b, a*(1-b*u^2+b), b*(1-a*u+a)⟩

structure QuotJet where
  num : Jet
  den : Jet

def words (z u : Jet) : QuotJet :=
  let v := endings z u
  ⟨v.den + v.endA + v.endB, v.den⟩

def classes (z u : Jet) : QuotJet :=
  let w := words z u
  let e := endings (z^2) (u^2)
  let a := z^2
  let b := z^3
  let pal := (1+a+b)*e.den + e.endA*(u+a*u^2+b) + e.endB*(u^2+a+b*u^4)
  let den := 2*w.den*e.den
  ⟨w.num*e.den + pal*w.den - z^6*u^2*den, den⟩

-- Pairs represent signed numerator / denominator. Equal means agreement
-- after cross multiplication, as polynomial identities before any numerical evaluation.
structure Frac where
  num : Poly
  den : Poly

def Frac.Eq (p q : Frac) := p.num*q.den = q.num*p.den
instance (p q : Frac) : Decidable (p.Eq q) := inferInstanceAs (Decidable (_ = _))

-- Solving Q*C=N to successive degrees gives the following three fractions.
def coeff0 (f : QuotJet) : Frac := ⟨f.num.c0, f.den.c0⟩

def coeff1 (f : QuotJet) : Frac :=
  let n := f.num
  let q := f.den
  ⟨n.c1*q.c0-n.c0*q.c1, q.c0^2⟩

def coeff2 (f : QuotJet) : Frac :=
  let n := f.num
  let q := f.den
  ⟨n.c2*q.c0^2-n.c1*q.c0*q.c1+n.c0*(q.c1^2-q.c0*q.c2), q.c0^3⟩

open Poly (z)
private def Z := Jet.const z
private def d := 1-z^5
private def e := 1+z^5

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- Reconstruct the numerator through degree two with common denominator q0^3.
-- These two certificates check coefficient division directly on the models.
def numeratorRecovered (f : QuotJet) : Prop :=
  let q := f.den.c0
  let scaled : Jet := ⟨f.num.c0*q^2, (coeff1 f).num*q, (coeff2 f).num⟩
  f.den * scaled = Jet.const (q^3) * f.num

theorem wordDivision : numeratorRecovered (words Z Jet.u) := by
  unfold numeratorRecovered
  decide +kernel

theorem classDivision : numeratorRecovered (classes Z Jet.u) := by
  unfold numeratorRecovered
  decide +kernel

-- Evaluating the constant-in-u denominators at z=0 gives nonzero integers.
theorem denominatorConstants :
    (words Z Jet.u).den.c0.eval 0 = 1 ∧
    (classes Z Jet.u).den.c0.eval 0 = 2 ∧
    (classes Z 1).den.c0.eval 0 = 2 := by decide +kernel

-- Mathar (47), (48), (58), (59) and the corrected (57).
theorem conjecture21 :
    (coeff1 (words Z Jet.u)).Eq ⟨z^4*(1+z)^2*(z^2-z+1)^2, d^2⟩ := by decide +kernel

theorem conjecture22 :
    (coeff2 (words Z Jet.u)).Eq
      ⟨z^6*(2+2*z^2+2*z^3+z^4-z^5+z^6-2*z^7-z^9), d^3⟩ := by decide +kernel

theorem conjecture32 :
    (coeff1 (classes Z Jet.u)).Eq
      ⟨z^4*(e*d^2)+z^7*(1+z^2+z^3+z^5+z^7-z^12), e*d^2⟩ := by decide +kernel

theorem conjecture33 :
    (coeff2 (classes Z Jet.u)).Eq
      ⟨z^6*(e*d^3)+z^8*(1+z+z^2+3*z^3+z^4+z^6-z^7-z^10-4*z^13+2*z^18), e*d^3⟩ := by decide +kernel

private def s := 1-z^2-z^3
private def t := 1-z^4-z^6

theorem conjecture31Corrected :
    (coeff0 (classes Z 1)).Eq
      ⟨t+(1+z^2+z^3)*s-z^6*(2*s*t), 2*s*t⟩ := by decide +kernel

#print axioms wordDivision
#print axioms classDivision
#print axioms denominatorConstants
#print axioms conjecture21
#print axioms conjecture22
#print axioms conjecture31Corrected
#print axioms conjecture32
#print axioms conjecture33

end SixRows
