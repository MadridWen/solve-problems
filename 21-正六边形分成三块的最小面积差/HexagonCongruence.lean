import HexagonGeometry

/-! Congruence in the triangular lattice. Polygons are presented by cyclic lists
of their genuine corner vertices. Every move is an actual affine transformation
of the lattice, and equality of boundaries compares unordered segments with
multiplicity. Thus the definition permits either traversal direction and any
starting corner. -/
namespace HexagonCongruence
open HexagonGeometry

/-- These generators give the translations and dihedral point symmetries of the
triangular lattice. For basis vectors at angles 0 and 60 degrees, the matrices
below are a 60-degree rotation and reflection in the bisector. -/
inductive Motion where
  | identity
  | rotate (previous : Motion)
  | reflect (previous : Motion)
  | translate (byVector : Point) (previous : Motion)

def Motion.act : Motion → Point → Point
  | .identity, p => p
  | .rotate m, p => let q := m.act p; (-q.2, q.1 + q.2)
  | .reflect m, p => let q := m.act p; (q.2, q.1)
  | .translate t m, p => let q := m.act p; (t.1 + q.1, t.2 + q.2)

theorem length_symmetric (p q : Point) : edgeLength p q = edgeLength q p := by
  simp only [edgeLength]
  omega

theorem motion_preserves_length (m : Motion) (p q : Point) :
    edgeLength (m.act p) (m.act q) = edgeLength p q := by
  induction m with
  | identity => rfl
  | rotate m ih =>
    rw [← ih]
    simp only [Motion.act, edgeLength]
    omega
  | reflect m ih =>
    rw [← ih]
    simp only [Motion.act, edgeLength]
    omega
  | translate t m ih =>
    rw [← ih]
    simp only [Motion.act, edgeLength]
    omega

/-- Store the endpoints in lexicographic order so either orientation determines
the same undirected segment. -/
def segment (p q : Point) : Point × Point :=
  if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then (p,q) else (q,p)

theorem segment_reverse (p q : Point) : segment p q = segment q p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  simp only [segment]
  split <;> split <;> simp_all <;> omega

def segmentLength (s : Point × Point) : Int := edgeLength s.1 s.2

private theorem read_segment (p q : Point) : segmentLength (segment p q) = edgeLength p q := by
  unfold segment
  split
  · rfl
  · exact length_symmetric q p

/-- Equality of the whole boundaries after a single lattice isometry; this
compares the actual endpoint pairs of all the segments. -/
def Congruent (P Q : List Point) : Prop :=
  ∃ m : Motion, List.Perm
    (cyclicEdges (fun p q => segment (m.act p) (m.act q)) P)
    (cyclicEdges segment Q)

theorem map_edges {α β : Type} (f : α → β) (g : Point → Point → α) (P : List Point) :
    (cyclicEdges g P).map f = cyclicEdges (fun p q => f (g p q)) P := by
  cases P with
  | nil => rfl
  | cons p ps => exact List.map_zipWith

theorem lengths_of_congruent {P Q : List Point} (h : Congruent P Q) :
    List.Perm (cyclicEdges edgeLength P) (cyclicEdges edgeLength Q) := by
  obtain ⟨m, same⟩ := h
  have perm := same.map segmentLength
  simpa only [map_edges, read_segment, motion_preserves_length] using perm

end HexagonCongruence
