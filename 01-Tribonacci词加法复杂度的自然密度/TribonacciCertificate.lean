import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact certificates for the 76-state quotient in verify_tribonacci.py.
The row order is the order returned by minimize(build_automaton()). The three
integer weights represent (a + b*u + c*u^2)/44. This file checks the reset word
and the eigenvector equations for the displayed table. -/

namespace TribonacciCertificate

structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq, Inhabited

def zero : Triple := ⟨0, 0, 0⟩
def plus (v w : Triple) : Triple := ⟨v.a + w.a, v.b + w.b, v.c + w.c⟩
def timesRoot (v : Triple) : Triple := ⟨v.c, v.a - v.c, v.b - v.c⟩
noncomputable def value (u : ℝ) (v : Triple) : ℝ := (v.a + v.b*u + v.c*u^2)/44

abbrev State := Fin 76

structure Row where
  onZero : State
  onOne : Option State
  output : ℕ
  weight : Triple
deriving Inhabited

def table : Array Row := #[
  ⟨0, some 1, 1, ⟨0, 0, 0⟩⟩,
  ⟨2, some 3, 3, ⟨0, 0, 0⟩⟩,
  ⟨4, some 5, 3, ⟨0, 0, 0⟩⟩,
  ⟨6, none, 3, ⟨0, 0, 0⟩⟩,
  ⟨7, some 8, 3, ⟨0, 0, 0⟩⟩,
  ⟨9, some 10, 4, ⟨10, 32, -86⟩⟩,
  ⟨11, some 5, 4, ⟨0, 0, 0⟩⟩,
  ⟨6, some 12, 3, ⟨0, 0, 0⟩⟩,
  ⟨13, some 14, 3, ⟨0, 0, 0⟩⟩,
  ⟨15, some 5, 4, ⟨-22, 10, 64⟩⟩,
  ⟨16, none, 3, ⟨13, -68, 87⟩⟩,
  ⟨17, some 18, 4, ⟨-36, 64, 8⟩⟩,
  ⟨6, some 3, 3, ⟨0, 0, 0⟩⟩,
  ⟨4, some 19, 3, ⟨0, 0, 0⟩⟩,
  ⟨20, none, 3, ⟨-85, 100, 111⟩⟩,
  ⟨21, some 22, 3, ⟨28, -28, -36⟩⟩,
  ⟨11, some 19, 4, ⟨28, -28, -36⟩⟩,
  ⟨20, some 23, 3, ⟨87, -74, -155⟩⟩,
  ⟨16, some 14, 3, ⟨-13, 60, -59⟩⟩,
  ⟨9, some 24, 4, ⟨-22, 10, 64⟩⟩,
  ⟨25, some 26, 4, ⟨-44, 46, 70⟩⟩,
  ⟨27, some 18, 4, ⟨-33, 56, 13⟩⟩,
  ⟨28, some 14, 4, ⟨-36, 64, 8⟩⟩,
  ⟨27, some 10, 4, ⟨11, -46, 51⟩⟩,
  ⟨29, none, 3, ⟨19, 30, -115⟩⟩,
  ⟨30, some 18, 5, ⟨116, -198, -24⟩⟩,
  ⟨28, some 31, 4, ⟨40, -84, 24⟩⟩,
  ⟨32, some 5, 5, ⟨64, -86, -54⟩⟩,
  ⟨15, some 19, 4, ⟨22, -18, -36⟩⟩,
  ⟨33, some 34, 4, ⟨-7, 14, 1⟩⟩,
  ⟨35, some 23, 4, ⟨-112, 126, 150⟩⟩,
  ⟨36, none, 3, ⟨-4, 6, 6⟩⟩,
  ⟨37, some 38, 4, ⟨-4, 6, 6⟩⟩,
  ⟨17, some 39, 4, ⟨49, -132, 79⟩⟩,
  ⟨40, some 41, 4, ⟨1, -8, 13⟩⟩,
  ⟨42, some 26, 4, ⟨6, -10, 0⟩⟩,
  ⟨25, some 43, 4, ⟨6, -10, 0⟩⟩,
  ⟨44, some 45, 4, ⟨6, -10, 0⟩⟩,
  ⟨46, some 14, 4, ⟨64, -98, -34⟩⟩,
  ⟨29, some 47, 3, ⟨-12, -36, 108⟩⟩,
  ⟨48, some 49, 5, ⟨38, -28, -76⟩⟩,
  ⟨50, none, 4, ⟨13, -12, -21⟩⟩,
  ⟨51, some 18, 5, ⟨0, 6, -10⟩⟩,
  ⟨28, some 52, 4, ⟨0, 6, -10⟩⟩,
  ⟨53, some 26, 5, ⟨0, 6, -10⟩⟩,
  ⟨46, some 31, 4, ⟨-38, 86, -28⟩⟩,
  ⟨32, some 19, 5, ⟨-62, 88, 50⟩⟩,
  ⟨35, none, 4, ⟨108, -120, -144⟩⟩,
  ⟨21, some 54, 3, ⟨-5, 8, 3⟩⟩,
  ⟨30, some 10, 5, ⟨-76, 114, 48⟩⟩,
  ⟨33, some 55, 4, ⟨-21, 34, 9⟩⟩,
  ⟨56, some 23, 5, ⟨-10, 10, 16⟩⟩,
  ⟨57, none, 3, ⟨-10, 10, 16⟩⟩,
  ⟨58, some 38, 5, ⟨-10, 10, 16⟩⟩,
  ⟨59, some 60, 4, ⟨3, -8, 5⟩⟩,
  ⟨40, some 61, 4, ⟨9, -30, 25⟩⟩,
  ⟨62, some 45, 4, ⟨16, -26, -6⟩⟩,
  ⟨63, some 64, 4, ⟨131, -188, -97⟩⟩,
  ⟨65, some 45, 4, ⟨16, -26, -6⟩⟩,
  ⟨48, some 66, 4, ⟨15, 34, -113⟩⟩,
  ⟨67, none, 4, ⟨5, -2, -13⟩⟩,
  ⟨68, none, 4, ⟨25, -16, -55⟩⟩,
  ⟨62, some 45, 5, ⟨10, -4, -26⟩⟩,
  ⟨30, some 39, 5, ⟨-97, 228, -91⟩⟩,
  ⟨69, some 70, 4, ⟨-58, 134, -50⟩⟩,
  ⟨71, some 26, 5, ⟨-6, 22, -20⟩⟩,
  ⟨30, some 24, 5, ⟨71, -106, -45⟩⟩,
  ⟨25, some 72, 4, ⟨-13, 18, 11⟩⟩,
  ⟨33, some 64, 4, ⟨-55, 80, 39⟩⟩,
  ⟨48, some 66, 5, ⟨-50, -8, 184⟩⟩,
  ⟨57, none, 4, ⟨-47, 24, 115⟩⟩,
  ⟨62, some 38, 5, ⟨-20, 14, 42⟩⟩,
  ⟨59, some 73, 4, ⟨11, -24, 7⟩⟩,
  ⟨74, none, 4, ⟨7, 4, -31⟩⟩,
  ⟨25, some 75, 4, ⟨-31, 38, 35⟩⟩,
  ⟨59, some 70, 4, ⟨35, -66, 3⟩⟩
]

def entry (q : State) : Row := table[q.val]!

theorem table_size : table.size = 76 := by decide

def step (q : State) (b : Bool) : Option State :=
  if b then (entry q).onOne else some (entry q).onZero

def run (q : State) : List Bool → Option State
  | [] => some q
  | b :: bs => (step q b).bind (fun p => run p bs)

def resetWord := [false, false, false, true, false, true, false]

set_option maxRecDepth 12000 in
theorem reset_all : ∀ q : State, run q resetWord = some 9 := by decide

def sumWeights (f : Row → Triple) : List Row → Triple
  | [] => zero
  | row :: rest => plus (f row) (sumWeights f rest)

def incomingFrom (q : State) (row : Row) : Triple :=
  plus (if row.onZero = q then row.weight else zero)
    (if row.onOne = some q then row.weight else zero)

def weightAtOutput (k : ℕ) :=
  sumWeights (fun row => if row.output = k then row.weight else zero) table.toList

def incoming (q : State) := sumWeights (incomingFrom q) table.toList

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem eigenvector_certificate : ∀ q : State,
    (entry q).weight = timesRoot (incoming q) := by decide

theorem totals_certificate :
    sumWeights Row.weight table.toList = ⟨44, 0, 0⟩ ∧
    weightAtOutput 3 = ⟨18, 8, -34⟩ ∧
    weightAtOutput 4 = ⟨58, -76, 34⟩ ∧
    weightAtOutput 5 = ⟨-32, 68, 0⟩ := by decide

theorem value_plus (u : ℝ) (v w : Triple) :
    value u (plus v w) = value u v + value u w := by
  simp [value, plus]
  ring

theorem value_timesRoot (u : ℝ) (h : u^3 + u^2 + u = 1) (w : Triple) :
    value u (timesRoot w) = u * value u w := by
  calc
    _ = u * value u w - (w.c : ℝ)/44 * (u^3 + u^2 + u - 1) := by
      simp only [value, timesRoot, Int.cast_sub]
      ring
    _ = _ := by rw [h]; ring


/-- The usual row-vector eigen-equation in incoming-edge coordinates. -/
theorem stationary (u : ℝ) (h : u^3 + u^2 + u = 1) (q : State) :
    value u (entry q).weight = u * value u (incoming q) := by
  rw [eigenvector_certificate q, value_timesRoot u h]

theorem value_sum (u : ℝ) (f : Row → Triple) (rows : List Row) :
    value u (sumWeights f rows) = (rows.map (fun row => value u (f row))).sum := by
  induction rows with
  | nil => simp [sumWeights, zero, value]
  | cons row rows ih => simp [sumWeights, value_plus, ih]

/-- The exact three output masses of the displayed normalized eigenvector. -/
theorem output_masses (u : ℝ) :
    value u (sumWeights Row.weight table.toList) = 1 ∧
    value u (weightAtOutput 3) = (9+4*u-17*u^2)/22 ∧
    value u (weightAtOutput 4) = (29-38*u+17*u^2)/22 ∧
    value u (weightAtOutput 5) = (17*u-8)/11 := by
  obtain ⟨h, h3, h4, h5⟩ := totals_certificate
  rw [h, h3, h4, h5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [value] <;> ring

end TribonacciCertificate

#print axioms TribonacciCertificate.reset_all
#print axioms TribonacciCertificate.stationary
#print axioms TribonacciCertificate.output_masses
