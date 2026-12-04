module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola
public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Triangulation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Area
public import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The original upper envelope as a transported three-face disk -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open UpperCrossing (Cut)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The exact physical fibre height uses both original graphs. -/
@[expose] public def height (x : Rational) : Rational := UpperCrossing.upper line parabola x

/-- Both original graphs place the entire envelope strictly above the base and below the unit ceiling. -/
public theorem height_bounds {x : Rational} (inside : extent.Contains x) :
    (1 / 4 : Rational) ≤ height x ∧ height x ≤ 3 / 4 := by
  have bounded := original_heights x inside
  exact ⟨bounded.1.1.trans (Basic.le_max_left _ _), Basic.max_le bounded.1.2 bounded.2.2⟩

/-- Both vertical walls have the same original top endpoint height. -/
public theorem height_endpoints : height 0 = 3 / 4 ∧ height 1 = 3 / 4 := by
  unfold height UpperCrossing.upper
  rw [line_ordinate, line_ordinate, parabola_ordinate, parabola_ordinate]
  decide +kernel

/-- The original sign benchmarks and shrinking width keep the entire bracket strictly inside the unit extent.

This uses the original observations at three fifths and five eighths. It
therefore applies to any retained candidate inside the displayed bracket.
-/
public theorem bracket_interior (depth : Nat) :
    0 < (crossing.bracket depth).interval.lower ∧ (crossing.bracket depth).interval.upper < 1 := by
  let span := (crossing.bracket depth).interval
  have upper : (3 / 5 : Rational) ≤ span.upper := by
    apply Arithmetic.le_of_not_gt_direct
    intro after
    have read := crossing.second_above depth (by decide +kernel : extent.Contains (3 / 5)) after
    have negative : heightDifference line parabola (3 / 5) < 0 := initial_signs.1
    exact negative.2 (Arithmetic.sub_pos_direct read).le
  have lower : span.lower ≤ (5 / 8 : Rational) := by
    apply Arithmetic.le_of_not_gt_direct
    intro before
    have read := crossing.first_above depth (by decide +kernel : extent.Contains (5 / 8)) before
    have positive : 0 < heightDifference line parabola (5 / 8) := initial_signs.2
    exact positive.2 (Arithmetic.sub_neg_direct read).le
  have width : span.width ≤ (1 / 40 : Rational) := by
    change (crossing.bracket depth).interval.width ≤ _
    rw [bracket_width]
    have halved := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2)
      (by decide +kernel : (1 / 2 : Rational) ≤ 1) depth
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct halved
      (by decide +kernel : (0 : Rational) ≤ 1 / 40)).trans_eq (by
        rw [one_pow, Fraction.Field.one_mul])
  have left : (3 / 5 - 1 / 40 : Rational) ≤ span.lower :=
    (Arithmetic.sub_le_sub_direct upper width).trans_eq (by
      change span.upper - (span.upper - span.lower) = span.lower
      ring1)
  have right : span.upper ≤ (5 / 8 + 1 / 40 : Rational) :=
    (show span.upper = span.lower + span.width by
      change span.upper = span.lower + (span.upper - span.lower)
      ring1).trans_le (Arithmetic.add_le_add_direct lower width)
  exact ⟨(by decide +kernel : (0 : Rational) < 3 / 5 - 1 / 40).trans_le left,
    right.trans_lt (by decide +kernel)⟩

/-- The candidate that represents the original crossing vertex gives two nondegenerate horizontal intervals. -/
public theorem marker_interior (candidate : Cut crossing) : 0 < candidate.marker ∧ candidate.marker < 1 :=
  ⟨(bracket_interior candidate.depth).1.trans_le candidate.inside.1,
    candidate.inside.2.trans_lt (bracket_interior candidate.depth).2⟩

/-- Transport the checked reference disk to the exact original region.

The horizontal transport sends the reference split to the retained
candidate. The vertical transport scales by the original envelope height.
-/
@[expose] public def lift (candidate : Cut crossing) (point : Canonical) : Canonical :=
  let x := SplitTransport.map (UpperEnvelope.cut 0) candidate.marker point.re
  ⟨x, point.im * height x⟩

/-- Pull the original physical point back to the same checked reference disk. -/
@[expose] public def lower (candidate : Cut crossing) (point : Canonical) : Canonical :=
  ⟨SplitTransport.map candidate.marker (UpperEnvelope.cut 0) point.re, point.im / height point.re⟩

/-- Every reference point transports into the exact original upper-envelope region. -/
public theorem lift_inside (candidate : Cut crossing) {point : Canonical} (inside : Box.unit.Contains point) :
    Cut.Reference crossing Box.unit (lift candidate point) := by
  let x := SplitTransport.map (UpperEnvelope.cut 0) candidate.marker point.re
  have ref := UpperEnvelope.cut_interior 0
  have marker := marker_interior candidate
  have horizontal : extent.Contains x := SplitTransport.inside ref.1 ref.2 marker.1 marker.2 inside.1 inside.2.1
  have bounded := height_bounds horizontal
  have positive : 0 < height x := (by decide +kernel : (0 : Rational) < 1 / 4).trans_le bounded.1
  have vertical := (Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2.2.2 positive.le).trans_eq
    (Fraction.Field.one_mul _)
  exact ⟨⟨horizontal.1, horizontal.2, Arithmetic.mul_nonneg_direct inside.2.2.1 positive.le,
    vertical.trans (bounded.2.trans (by decide +kernel))⟩, vertical⟩

/-- The physical transport preserves the horizontal order of the original reference points. -/
public theorem horizontal_increasing (candidate : Cut crossing) {first last : Canonical}
    (ordered : first.re < last.re) : (lift candidate first).re < (lift candidate last).re := by
  have ref := UpperEnvelope.cut_interior 0
  have marker := marker_interior candidate
  exact SplitTransport.increasing ref.1 ref.2 marker.1 marker.2 ordered

/-- Along an original vertical fibre the transport preserves the strict vertical order. -/
public theorem vertical_increasing (candidate : Cut crossing) {first last : Canonical}
    (inside : Box.unit.Contains first) (same : first.re = last.re) (ordered : first.im < last.im) :
    (lift candidate first).im < (lift candidate last).im := by
  let x := SplitTransport.map (UpperEnvelope.cut 0) candidate.marker first.re
  have ref := UpperEnvelope.cut_interior 0
  have marker := marker_interior candidate
  have horizontal : extent.Contains x := SplitTransport.inside ref.1 ref.2 marker.1 marker.2 inside.1 inside.2.1
  have positive : 0 < height x := (by decide +kernel : (0 : Rational) < 1 / 4).trans_le (height_bounds horizontal).1
  change first.im * height x < last.im * height (SplitTransport.map (UpperEnvelope.cut 0) candidate.marker last.re)
  rw [← same]
  exact Arithmetic.mul_lt_mul_of_pos_right_direct ordered positive

/-- The original exact-region membership certifies the inverse reference point. -/
public theorem lower_inside (candidate : Cut crossing) {point : Canonical}
    (inside : Cut.Reference crossing Box.unit point) : Box.unit.Contains (lower candidate point) := by
  have ref := UpperEnvelope.cut_interior 0
  have marker := marker_interior candidate
  have horizontal := SplitTransport.inside marker.1 marker.2 ref.1 ref.2 inside.1.1 inside.1.2.1
  have bounded := height_bounds (x := point.re) ⟨inside.1.1, inside.1.2.1⟩
  have positive : 0 < height point.re := (by decide +kernel : (0 : Rational) < 1 / 4).trans_le bounded.1
  exact ⟨horizontal.1, horizontal.2, Field.div_nonneg_direct inside.1.2.2.1 positive.le,
    (Field.div_le_iff_pos positive).mpr (inside.2.trans_eq (Fraction.Field.one_mul _).symm)⟩

/-- On the reference square the inverse retains the original point exactly. -/
public theorem lower_lift (candidate : Cut crossing) {point : Canonical} (inside : Box.unit.Contains point) :
    lower candidate (lift candidate point) = point := by
  let x := SplitTransport.map (UpperEnvelope.cut 0) candidate.marker point.re
  have ref := UpperEnvelope.cut_interior 0
  have marker := marker_interior candidate
  have horizontal : extent.Contains x := SplitTransport.inside ref.1 ref.2 marker.1 marker.2 inside.1 inside.2.1
  have positive : 0 < height x := (by decide +kernel : (0 : Rational) < 1 / 4).trans_le
    (height_bounds horizontal).1
  apply Purelib.Data.Gaussian.Basic.ext
  · exact SplitTransport.reverse_map ref.1 ref.2 marker.1 marker.2
  · change (point.im * height x) / height x = point.im
    exact Fraction.Field.mul_right_cancel_of_ne positive.ne'
      (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')

/-- Any physical point horizontally inside the unit extent is retained by the round trip. -/
public theorem lift_lower (candidate : Cut crossing) {point : Canonical} (inside : extent.Contains point.re) :
    lift candidate (lower candidate point) = point := by
  have ref := UpperEnvelope.cut_interior 0
  have marker := marker_interior candidate
  have round : SplitTransport.map (UpperEnvelope.cut 0) candidate.marker
      (SplitTransport.map candidate.marker (UpperEnvelope.cut 0) point.re) = point.re :=
    SplitTransport.reverse_map marker.1 marker.2 ref.1 ref.2
  have positive : 0 < height point.re := (by decide +kernel : (0 : Rational) < 1 / 4).trans_le
    (height_bounds inside).1
  apply Purelib.Data.Gaussian.Basic.ext
  · exact round
  · change point.im / height point.re * height (SplitTransport.map (UpperEnvelope.cut 0) candidate.marker
      (SplitTransport.map candidate.marker (UpperEnvelope.cut 0) point.re)) = point.im
    rw [round, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']

/-- A transported face retains its actual checked reference triangle. -/
@[expose] public def InPhysicalFace (candidate : Cut crossing) (face : Fin 3) (point : Canonical) : Prop :=
  UpperEnvelope.InReferenceFace 0 face (lower candidate point)

/-- The original finite reference lookup selects a certified physical face of every original point. -/
public def locateFace (candidate : Cut crossing) (point : Canonical)
    (inside : Cut.Reference crossing Box.unit point) : {face : Fin 3 // InPhysicalFace candidate face point} :=
  ⟨UpperEnvelope.referenceFaceAt 0 (lower candidate point),
    UpperEnvelope.referenceFaceAt_contains 0 (lower candidate point) (lower_inside candidate inside)⟩

/-- The three transported checked faces cover exactly the original upper-envelope region. -/
public theorem face_cover (candidate : Cut crossing) (point : Canonical) :
    Cut.Reference crossing Box.unit point ↔ ∃ face : Fin 3, InPhysicalFace candidate face point := by
  constructor
  · intro inside
    let found := locateFace candidate point inside
    exact ⟨found.val, found.property⟩
  · rintro ⟨face, inside⟩
    have original := UpperEnvelope.referenceFace_inside (depth := 0) (face := face) inside
    have ref := UpperEnvelope.cut_interior 0
    have marker := marker_interior candidate
    have maps := SplitTransport.inside ref.1 ref.2 marker.1 marker.2 original.1 original.2.1
    have forward : SplitTransport.map (UpperEnvelope.cut 0) candidate.marker (lower candidate point).re = point.re :=
      SplitTransport.reverse_map marker.1 marker.2 ref.1 ref.2
    have horizontal : extent.Contains point.re := by
      rw [forward] at maps
      exact maps
    exact (lift_lower candidate horizontal) ▸ lift_inside candidate original

/-- An interior is the same original positive-barycentric reference interior under transport. -/
@[expose] public def InPhysicalInterior (candidate : Cut crossing) (face : Fin 3) (point : Canonical) : Prop :=
  UpperEnvelope.InPhysicalInterior 0 face (UpperEnvelope.lift (lower candidate point))

/-- Distinct transported faces have disjoint interiors. -/
public theorem disjoint_interiors {candidate : Cut crossing} {first last : Fin 3} (different : first ≠ last)
    {point : Canonical} (left : InPhysicalInterior candidate first point)
    (right : InPhysicalInterior candidate last point) : False :=
  UpperEnvelope.disjoint_physical_interiors different left right

/-- The original checked reference triangulation has Euler characteristic one. -/
public theorem euler : UpperEnvelope.triangulation.eulerCharacteristic = 1 := UpperEnvelope.topology.2

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology
