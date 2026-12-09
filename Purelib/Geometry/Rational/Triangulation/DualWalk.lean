module

public import Purelib.Geometry.Rational.Triangulation
public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.Membership

/-! # Affine segments along actual shared edges of an indexed triangle walk -/

public section

namespace Purelib.Geometry.Rational.Triangulation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Geometry.Rational.Affine

variable {vertexCount faceCount : Nat}

/-- A finite segment word keeps each original face and its two affine endpoints.

Consecutive pieces meet exactly. Each unit reading of each piece belongs
to its own retained face of the supplied mesh and coordinate bank.
-/
@[expose] def SegmentWord (coordinates : Fin vertexCount → Canonical)
    (mesh : Triangulation vertexCount faceCount) (source target : Canonical) :=
  {word : List (Fin faceCount × Canonical × Canonical) //
    PathEndpoints (fun piece => piece.2.1) (fun piece => piece.2.2) word source target ∧
      ∀ piece ∈ word, ∀ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) →
        FaceContains coordinates mesh piece.1 (line piece.2.1 (piece.2.2 - piece.2.1) time)}

/-- The midpoint of an original edge is unchanged in its opposite occurrence. -/
private theorem midpoint_reverse (coordinates : Fin vertexCount → Canonical)
    (edge : OrientedEdge vertexCount) :
    line (coordinates edge.reverse.start) (coordinates edge.reverse.finish - coordinates edge.reverse.start) (1 / 2) =
      line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) (1 / 2) := by
  have complementary : (1 : Fraction.Rational) - 1 / 2 = 1 / 2 := by decide
  exact (congrArg (line (coordinates edge.finish) (coordinates edge.start - coordinates edge.finish))
    complementary.symm).trans (Segment.line_reverse _ _ _)

/-- Retained positive faces contain each segment between two of their own points. -/
private theorem contains_segment (coordinates : Fin vertexCount → Canonical)
    (mesh : Triangulation vertexCount faceCount) (face : Fin faceCount)
    (positive : 0 < Triangle.determinant (coordinates (mesh.faces face).first)
      (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    {first last : Canonical} (initial : FaceContains coordinates mesh face first)
    (final : FaceContains coordinates mesh face last) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) :
    FaceContains coordinates mesh face (line first (last - first) time) :=
  Triangle.contains_line _ _ _ first last positive initial final unit

/-- Place a rational path between two admitted face points along the same indexed dual walk.

Each step uses the midpoint of its actual directed shared edge. The opposite
occurrence has the same midpoint, so the two pieces join in their original
faces. A zero-step walk uses the segment between the supplied points.
-/
def segmentsAlong (coordinates : Fin vertexCount → Canonical) (mesh : Triangulation vertexCount faceCount)
    (positive : ∀ face, 0 < Triangle.determinant (coordinates (mesh.faces face).first)
      (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third)) :
    {first last : Fin faceCount} → DualWalk mesh.faces first last →
      (source target : Canonical) → FaceContains coordinates mesh first source →
      FaceContains coordinates mesh last target → SegmentWord coordinates mesh source target
  | _, _, .nil face, source, target, initial, final => by
    refine ⟨[(face, source, target)], ⟨.cons (.nil target), ?_⟩⟩
    intro piece member time unit
    have same := Membership.mem_singleton.mp member
    cases same
    exact contains_segment coordinates mesh face (positive face) initial final time unit
  | first, _, .cons (next := next) edge fromFirst atNext tail, source, target, initial, final => by
    let crossing := line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) (1 / 2)
    have halfUnit : (0 : Fraction.Rational) ≤ 1 / 2 ∧ (1 : Fraction.Rational) / 2 ≤ 1 := by decide
    have departing : FaceContains coordinates mesh first crossing :=
      face_contains_edge coordinates mesh first edge fromFirst halfUnit
    have entering : FaceContains coordinates mesh next crossing :=
      Eq.mp (congrArg (FaceContains coordinates mesh next) (midpoint_reverse coordinates edge))
        (face_contains_edge coordinates mesh next edge.reverse atNext halfUnit)
    let rest := segmentsAlong coordinates mesh positive tail crossing target entering final
    refine ⟨(first, source, crossing) :: rest.val, ⟨.cons rest.property.1, ?_⟩⟩
    intro piece member time unit
    rcases Membership.mem_cons.mp member with same | remaining
    · cases same
      exact contains_segment coordinates mesh first (positive first) initial departing time unit
    · exact rest.property.2 piece remaining time unit

end Purelib.Geometry.Rational.Triangulation

end
