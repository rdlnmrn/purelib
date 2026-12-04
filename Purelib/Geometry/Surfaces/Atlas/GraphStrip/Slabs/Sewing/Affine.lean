module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Directed seams of affine sewn strip charts -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational}

/-- A chart made from a rectangle maps each original directed edge to the affine segment between its labels.

The evaluation uses the same rational rectangle height and chart that
the sewn source uses. It applies to both boundary and paired interior
edge occurrences, including original diagonals.
-/
public theorem edgePoint_ofBoxes (layout : Sewing strips cuts points) (boxes : Fin bankCount → Box)
    (rectangles : ∀ bank, strips bank = GraphStrip.ofBox (boxes bank))
    (corner : Corner layout.triangulation) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    layout.edgePoint corner time =
      affineCombination (1 - time) (points corner.vertex) time (points corner.next.vertex) := by
  have chart (bank : Fin bankCount) (point : Point Rational) (inside : (strips bank).horizontal.Contains point.x) :
      (strips bank).forward.eval point =
        ⟨point.x, (boxes bank).yLower + point.y * ((boxes bank).yUpper - (boxes bank).yLower)⟩ := by
    rw [GraphStrip.forward_eval (layout.regular bank) point inside, rectangles bank, GraphStrip.ofBox_lowerAt,
      GraphStrip.ofBox_upperAt]
  let bank := (layout.source corner.face).1
  have first := (chart bank (layout.sourcePoint corner) (layout.sourcePoint_inside corner)).symm.trans
    (layout.sourcePoint_eval corner)
  have last := (chart bank (layout.sourcePoint corner.next) (layout.sourcePoint_inside corner.next)).symm.trans
    (layout.sourcePoint_eval corner.next)
  change (strips bank).forward.eval (layout.edgeParameter corner time) = _
  rw [chart bank _ (layout.edgeParameter_inside corner time lower upper), ← first, ← last]
  apply Point.ext
  · rfl
  · change (boxes bank).yLower + (layout.edgeParameter corner time).y *
        ((boxes bank).yUpper - (boxes bank).yLower) = _
    rw [Sewing.edgeParameter, affineCombination_y, affineCombination_y]
    dsimp only
    ring1

/-- Use the actual incidence mates of a layout whose directed curves are affine on their original clocks.

The mate table supplies the opposite ordered endpoints. The same complete
affine curves then agree at every reversed unit-clock parameter.
-/
public def Identifications.ofAffine (layout : Sewing strips cuts points)
    (affine : ∀ (corner : Corner layout.triangulation) (time : Rational), 0 ≤ time → time ≤ 1 →
      layout.edgePoint corner time =
        affineCombination (1 - time) (points corner.vertex) time (points corner.next.vertex)) :
    Identifications layout where
  mate := layout.incidence.property.mate
  reversed first last pair time lower upper := by
    have edges := layout.incidence.property.mate_edge first last pair
    have starts := congrArg (fun edge : Stokes.OrientedEdge vertexCount => edge.start) edges
    have finishes := congrArg (fun edge : Stokes.OrientedEdge vertexCount => edge.finish) edges
    change last.vertex = first.next.vertex at starts
    change last.next.vertex = first.vertex at finishes
    have reverseLower : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have reverseUpper : 1 - time ≤ 1 :=
      (Arithmetic.sub_le_sub_direct (Basic.le_refl (1 : Rational)) lower).trans_eq (by ring1)
    rw [affine first time lower upper, affine last _ reverseLower reverseUpper, starts, finishes]
    apply Point.ext
    · rw [affineCombination_x, affineCombination_x]
      ring1
    · rw [affineCombination_y, affineCombination_y]
      ring1

/-- The affine declaration uses the same retained original mate table. -/
public theorem Identifications.ofAffine_mate (layout : Sewing strips cuts points)
    (affine : ∀ (corner : Corner layout.triangulation) (time : Rational), 0 ≤ time → time ≤ 1 →
      layout.edgePoint corner time =
        affineCombination (1 - time) (points corner.vertex) time (points corner.next.vertex))
    (corner : Corner layout.triangulation) :
    (ofAffine layout affine).mate corner = layout.incidence.property.mate corner := (rfl)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
