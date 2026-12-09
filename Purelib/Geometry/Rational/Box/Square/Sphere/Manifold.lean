module

public import Purelib.Geometry.Rational.Box.Square.Sphere
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.Permutation -- shake: keep
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic

/-!
# Manifold structure of the closed square and fan

The retained face occurrences determine the original oriented edge-slot
bijection. The checked successor traversal gives the full link of each
of the original five vertices.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square.Sphere

open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- Each of the six original faces has three distinct vertex labels. -/
private theorem distinct_faces : Corner.DistinctFaces indexed.triangulation := by
  intro face
  exact (by decide : ∀ face : Fin triangles.length, Gluing.DistinctFace indexed.triangulation face) face

/-- The original square and fan retain their actual matching of corners and oriented slots. -/
def gluing : {actual : Gluing indexed.triangulation // Incidence actual} :=
  Gluing.ofTriangulation indexed.triangulation distinct_faces

/-- The original vertex-link words from the exact saved incidence successor. -/
@[expose] def linkOrders : Purelib.Data.Vector (LinkOrder indexed.triangulation) 5 :=
  vectorOfFn gluing.property.linkOrder

/-- The actual successor-generated orders satisfy every original corner-link check. -/
private theorem links_accepted : (Manifold.prepareFromIncidence gluing.property).Accepted := by
  change True
  exact True.intro

/-- All original vertices and edges of the saved square and fan form a finite manifold. -/
theorem manifold : Manifold gluing.val linkOrders :=
  (Manifold.prepareFromIncidence gluing.property).value links_accepted

/-- Every original vertex reads a closed link in the same successor orders. -/
theorem link_closed (vertex : Fin 5) : (linkOrders vertex).closed = true :=
  (by decide : ∀ vertex : Fin 5, (linkOrders vertex).closed = true) vertex

/-- Read the original indexed corner at one six-face side occurrence. -/
@[expose] def cornerAt (occurrence : Fin 6 × Fin 3) : Corner indexed.triangulation :=
  ⟨Fin.cast triangles_length.symm occurrence.1, occurrence.2⟩

/-- The manifold incidence pairs both original chart occurrences of each contact.

The computed occurrence matching and the chart decoder retain the same
two corners for the diagonal, all four radial sides and all four exterior
sides, including the closing radial occurrence.
-/
theorem pairOccurrence_mate (pair : SidePair) (reversed : Bool) :
    gluing.property.mate (cornerAt (pairOccurrence pair reversed)) =
      some (cornerAt (pairOccurrence pair (!reversed))) := by
  cases pair with
  | inl token =>
      cases token
      exact (by decide : ∀ reversed : Bool,
        gluing.property.mate (cornerAt (pairOccurrence (.inl ()) reversed)) =
          some (cornerAt (pairOccurrence (.inl ()) (!reversed)))) reversed
  | inr kind =>
      cases kind with
      | inl side =>
          exact (by decide : ∀ side : Fin 4, ∀ reversed : Bool,
            gluing.property.mate (cornerAt (pairOccurrence (.inr (.inl side)) reversed)) =
              some (cornerAt (pairOccurrence (.inr (.inl side)) (!reversed)))) side reversed
      | inr side =>
          exact (by decide : ∀ side : Fin 4, ∀ reversed : Bool,
            gluing.property.mate (cornerAt (pairOccurrence (.inr (.inr side)) reversed)) =
              some (cornerAt (pairOccurrence (.inr (.inr side)) (!reversed)))) side reversed

end Purelib.Geometry.Rational.Box.Square.Sphere
