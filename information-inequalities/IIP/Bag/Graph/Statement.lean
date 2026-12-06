module

public import Mathlib.Data.Fintype.Pi

/-!
# Statement: homomorphism domination of finite directed graphs

A graph code lists the edges on the vertices `0, ..., n - 1`, and homomorphisms are counted as
maps of vertices.
-/

@[expose] public section

namespace IIP.Bag.Graph

/-- A directed graph on `0, ..., n - 1` with a list of edges. Loops are allowed. Edges with an
endpoint outside the vertex range are ignored. -/
abbrev GraphCode := ℕ × List (ℕ × ℕ)

/-- Vertex maps sending every edge to an edge. -/
def IsHom (F T : GraphCode) (f : Fin F.1 → Fin T.1) : Prop :=
  ∀ x y : Fin F.1, ((x : ℕ), (y : ℕ)) ∈ F.2 → ((f x : ℕ), (f y : ℕ)) ∈ T.2

/-- Number of edge-preserving maps from the vertices of the source to those of the target. -/
noncomputable def homCount (F T : GraphCode) : ℕ := by
  classical exact (Finset.univ.filter (IsHom F T)).card

/-- `hom(F, T) ≥ hom(G, T)` for every finite directed graph `T`. -/
def HomDomination (p : GraphCode × GraphCode) : Prop := ∀ T, homCount p.2 T ≤ homCount p.1 T

end IIP.Bag.Graph
