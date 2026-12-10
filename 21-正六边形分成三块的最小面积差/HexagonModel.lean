import HexagonParallel
import HexagonCongruence

/-!
A convex grid polygon is the intersection of three closed axial strips.
Each genuine corner is the intersection of two nonparallel active bounds;
these intersections have integer coordinates (the normals are unimodular).
The vertex list records every such corner once in boundary order: consecutive
corners have to lie on the very same supporting line. The model uses all
elementary triangles of the infinite triangular grid as its cells.
-/
namespace HexagonModel
open HexagonGeometry HexagonOptimization HexagonCongruence

structure Piece where
  loU : Int
  hiU : Int
  loV : Int
  hiV : Int
  loS : Int
  hiS : Int
  vertices : List Point

/-- A boundary edge must join points on one common supporting line. -/
def commonFace (P : Piece) (p q : Point) : Bool := decide (
  (p.1 = P.loU ∧ q.1 = P.loU) ∨ (p.1 = P.hiU ∧ q.1 = P.hiU) ∨
  (p.2 = P.loV ∧ q.2 = P.loV) ∨ (p.2 = P.hiV ∧ q.2 = P.hiV) ∨
  (p.1+p.2 = P.loS ∧ q.1+q.2 = P.loS) ∨
  (p.1+p.2 = P.hiS ∧ q.1+q.2 = P.hiS))

def Piece.Valid (P : Piece) : Prop :=
  (∀ u v : Int, stripCorner P.loU P.hiU P.loV P.hiV P.loS P.hiS (u,v) ↔
    (u,v) ∈ P.vertices) ∧ P.vertices.Nodup ∧ 3 ≤ P.vertices.length ∧
    (cyclicEdges (commonFace P) P.vertices).all id = true

/-- Membership of a point given in tripled axial coordinates. Integer strip
boundaries do not cross the interior of any elementary triangle. -/
def Piece.cell (P : Piece) (q : Point) : Prop :=
  3*P.loU ≤ q.1 ∧ q.1 ≤ 3*P.hiU ∧ 3*P.loV ≤ q.2 ∧ q.2 ≤ 3*P.hiV ∧
    3*P.loS ≤ q.1+q.2 ∧ q.1+q.2 ≤ 3*P.hiS

/-- The two triangles in the axial unit parallelogram based at (u,v). -/
def triangleVertices (p : Point) (upper : Bool) : List Point :=
  if upper then [(p.1+1,p.2),(p.1,p.2+1),(p.1+1,p.2+1)]
  else [p,(p.1+1,p.2),(p.1,p.2+1)]

def Piece.containsVertex (P : Piece) (p : Point) : Prop :=
  P.loU ≤ p.1 ∧ p.1 ≤ P.hiU ∧ P.loV ≤ p.2 ∧ p.2 ≤ P.hiV ∧
  P.loS ≤ p.1+p.2 ∧ p.1+p.2 ≤ P.hiS

/-- For arbitrary integral strip bounds the centroid test is equivalent to
containment of all three vertices. As the strips are convex this is exactly
containment of the entire elementary triangle. -/
theorem cell_iff_vertices (P : Piece) (base : Point) (upper : Bool) :
    P.cell (HexagonParallel.centroid3 base upper) ↔
      ∀ p ∈ triangleVertices base upper, P.containsVertex p := by
  cases upper <;>
    simp [triangleVertices, Piece.cell, Piece.containsVertex, HexagonParallel.centroid3] <;>
    omega

def Covers (n : Int) (A B C : Piece) : Prop :=
  ∀ (cell : Point) (upper : Bool),
    let q := HexagonParallel.centroid3 cell upper
    (HexagonParallel.inStrips3 n (-n) n q ↔ A.cell q ∨ B.cell q ∨ C.cell q) ∧
      ¬(A.cell q ∧ B.cell q) ∧ ¬(A.cell q ∧ C.cell q) ∧ ¬(B.cell q ∧ C.cell q)

def Piece.area (P : Piece) : Int := magnitude (shoelace P.vertices)

/-- The gap is attainable by an actual triple of convex grid polygons. No
chord classification, special cut family, or predicted answer appears here. -/
def Feasible (n d : Int) : Prop :=
  ∃ A B C : Piece,
    A.Valid ∧ B.Valid ∧ C.Valid ∧ Covers n A B C ∧
    ¬Congruent A.vertices B.vertices ∧ ¬Congruent A.vertices C.vertices ∧
    ¬Congruent B.vertices C.vertices ∧ d = spread2 A.area B.area C.area

end HexagonModel
