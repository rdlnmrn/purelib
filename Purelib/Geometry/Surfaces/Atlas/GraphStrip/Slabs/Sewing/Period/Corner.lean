module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Frame
public import Purelib.Geometry.Plane.Metric.Turning.Period
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The original exterior corner rays in the sampled metric frame -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted}

/-- The original vertex of the corner following an exterior occurrence. -/
@[expose] public def cornerPoint (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) : Point Rational :=
  let vertex := (saved.edges.get index).curve.point 1
  ⟨vertex.re, vertex.im⟩

/-- The retained incoming tangent at the end of the original exterior occurrence. -/
@[expose] public def incomingRay (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) : Point Rational :=
  let velocity := (saved.edges.get index).first.tangent 1
  ⟨velocity.re, velocity.im⟩

/-- The retained outgoing tangent at the start of the original exterior successor. -/
@[expose] public def outgoingRay (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) : Point Rational :=
  let velocity := (saved.edges.get (saved.boundary.traversal.forward index)).first.tangent 0
  ⟨velocity.re, velocity.im⟩

/-- The signed original corner coefficient uses these exact vertex and ray projections. -/
public theorem cornerCoefficient_original (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    let first := saved.incomingRay index
    let last := saved.outgoingRay index
    let form := metric.formAt (saved.cornerPoint index)
    let point := Point.Affine.affineCombination (1 - time) first time last
    let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
    saved.cornerCoefficient metric grid index time =
      grid.density form.determinant * form.turningForm point derivative := by
  rfl

/-- The polynomial segment between the same two adjacent rays in the fixed calibrated corner coframe. -/
@[expose] public def calibratedCorner (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) : RationalCurve :=
  let form := metric.formAt (saved.cornerPoint index)
  let first := form.calibratedDirection grid ⟨1, 0⟩ (saved.incomingRay index)
  let last := form.calibratedDirection grid ⟨1, 0⟩ (saved.outgoingRay index)
  Line.segment ⟨first.re, first.im⟩ ⟨last.re, last.im⟩

/-- Prepare the exact original corner's affine frame path on the common unit clock. -/
@[expose] public def calibratedCornerSource (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) :
    DirectionPreparation (saved.calibratedCorner metric grid index) 0 1 :=
  DirectionPreparation.ofCurve (saved.calibratedCorner metric grid index) 0 1

/-- The framed corner's exact position and derivative are the same linear coframe applied to the original rays. -/
public theorem calibratedCornerSource_jet (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    let first := saved.incomingRay index
    let last := saved.outgoingRay index
    let form := metric.formAt (saved.cornerPoint index)
    let source := saved.calibratedCornerSource metric grid index
    let point := Point.Affine.affineCombination (1 - time) first time last
    let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
    source.position 1 time = form.calibratedDirection grid ⟨1, 0⟩ point ∧
      source.tangent 1 time = form.calibratedDirection grid ⟨1, 0⟩ derivative := by
  let first := saved.incomingRay index
  let last := saved.outgoingRay index
  let form := metric.formAt (saved.cornerPoint index)
  let start := form.calibratedDirection grid ⟨1, 0⟩ first
  let finish := form.calibratedDirection grid ⟨1, 0⟩ last
  let startRay : Canonical := ⟨start.re, start.im⟩
  let finishRay : Canonical := ⟨finish.re, finish.im⟩
  let source := saved.calibratedCornerSource metric grid index
  let point := Point.Affine.affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  have derivative_eq : derivative = Point.Affine.affineCombination (-1) first 1 last := by
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]
      change last.x - first.x = _
      ring1
    · rw [Point.Affine.affineCombination_y]
      change last.y - first.y = _
      ring1
  have positionRead := Line.segment_point startRay finishRay time
  have tangentRead := Line.segment_tangent startRay finishRay source.differential time
  constructor
  · change source.position 1 time = form.calibratedDirection grid ⟨1, 0⟩ point
    rw [show point = Point.Affine.affineCombination (1 - time) first time last from rfl,
      form.calibratedDirection_affine]
    change ⟨((Line.segment startRay finishRay).point time).re,
      ((Line.segment startRay finishRay).point time).im⟩ = Pair.scale (1 - time) start + Pair.scale time finish
    rw [positionRead]
    apply Pair.ext <;> dsimp only [startRay, finishRay, Pair.scale, Pair.add_re, Pair.add_im,
      add_re, add_im, sub_re, sub_im, mul_re, mul_im] <;> ring1
  · change source.tangent 1 time = form.calibratedDirection grid ⟨1, 0⟩ derivative
    rw [derivative_eq, form.calibratedDirection_affine]
    change ⟨(source.differential.tangent time).re, (source.differential.tangent time).im⟩ =
      Pair.scale (-1) start + Pair.scale 1 finish
    apply Pair.ext
    · exact (congrArg Canonical.re tangentRead).trans (by
        dsimp only [startRay, finishRay, Pair.scale, Pair.add_re, sub_re]
        ring1)
    · exact (congrArg Canonical.im tangentRead).trans (by
        dsimp only [startRay, finishRay, Pair.scale, Pair.add_im, sub_im]
        ring1)

/-- The original sampled corner coefficient and its exact calibrated direction admit a common period bound. -/
public theorem calibratedCornerSource_error_le (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (covered : domain.Contains (metric.formAt (saved.cornerPoint index)).determinant)
    (nonzero : Point.Affine.affineCombination (1 - time) (saved.incomingRay index) time
      (saved.outgoingRay index) ≠ ⟨0, 0⟩) :
    let first := saved.incomingRay index
    let last := saved.outgoingRay index
    let form := metric.formAt (saved.cornerPoint index)
    let source := saved.calibratedCornerSource metric grid index
    let point := Point.Affine.affineCombination (1 - time) first time last
    let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
    let allowance := (1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower
    Fraction.abs ((source.turningCoefficient 1 time).re -
      saved.cornerCoefficient metric grid index time / grid.read 1) ≤
      Fraction.abs (form.turningForm point derivative) * allowance * (2 * (1 + domain.upper)) := by
  let first := saved.incomingRay index
  let last := saved.outgoingRay index
  let form := metric.formAt (saved.cornerPoint index)
  let source := saved.calibratedCornerSource metric grid index
  let point := Point.Affine.affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  have native : saved.cornerCoefficient metric grid index time / grid.read 1 =
      (grid.density form.determinant / grid.read 1) * form.turningForm point derivative := by
    rw [saved.cornerCoefficient_original metric grid index time]
    change grid.density form.determinant * form.turningForm point derivative / grid.read 1 = _
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have stored := saved.calibratedCornerSource_jet metric grid index time
  change Fraction.abs ((source.turningCoefficient 1 time).re - _) ≤ _
  rw [DirectionPreparation.turningCoefficient_unit, stored.1, stored.2, native]
  exact form.calibrated_turningForm_error_le grid domain domainPositive containsOne admitted.2 covered
    ⟨1, 0⟩ point derivative (by decide +kernel) nonzero

/-- The original corner and the successor's original curve meet at the same physical point. -/
public theorem cornerPoint_next (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) :
    let following := saved.edges.get (saved.boundary.traversal.forward index)
    saved.cornerPoint index = ⟨(following.curve.point 0).re, (following.curve.point 0).im⟩ := by
  let next := saved.boundary.traversal.forward index
  have first := EdgeJet.point layout (layout.incidence.property.boundaryCorner index)
    (saved.edges.get index) 1 (by decide +kernel) (by decide +kernel)
  have last := EdgeJet.point layout (layout.incidence.property.boundaryCorner next)
    (saved.edges.get next) 0 (by decide +kernel) (by decide +kernel)
  have joined : layout.boundaryCurve index 1 = layout.boundaryCurve next 0 :=
    (prepared.boundary_join accepted index).trans
      (congrArg (fun slot => layout.boundaryCurve slot 0) (saved.boundary.traversal_forward index).symm)
  exact (Point.ext (congrArg Canonical.re first) (congrArg Canonical.im first)).trans
    (joined.trans (Point.ext (congrArg Canonical.re last) (congrArg Canonical.im last)).symm)

/-- The original exterior side and its exact corner meet in the same selected first-axis coframe.

The side's two derivatives and the corner's fixed frame share the original
endpoint as checked by the boundary traversal, including at the final
slot of each component.
-/
public theorem calibratedSideCorner_joins (saved : BoundaryJets prepared accepted)
    {metric : Field} {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (index : Fin layout.triangulation.boundary.length)
    (admitted : metric.Admitted (saved.cornerPoint index)) :
    let next := saved.boundary.traversal.forward index
    let incoming := saved.edges.get index
    let outgoing := saved.edges.get next
    let density := calibratedDensity metric grid (grid.read 1)
    let source := saved.calibratedCornerSource metric grid index
    (incoming.frame metric density).direction.position 1 1 = source.position 1 0 ∧
      source.position 1 1 = (outgoing.frame metric density).direction.position 1 0 := by
  let next := saved.boundary.traversal.forward index
  let incoming := saved.edges.get index
  let outgoing := saved.edges.get next
  let density := calibratedDensity metric grid (grid.read 1)
  let source := saved.calibratedCornerSource metric grid index
  let point := saved.cornerPoint index
  let form := metric.formAt point
  have firstPoint := incoming.point_eq_map 1 (by decide +kernel) (by decide +kernel)
  change point = _ at firstPoint
  have lastPoint := (saved.cornerPoint_next index).trans
    (outgoing.point_eq_map 0 (by decide +kernel) (by decide +kernel))
  have first := incoming.calibratedFrame_position connection grid 1 (by decide +kernel) (by decide +kernel)
    (firstPoint ▸ admitted)
  have last := outgoing.calibratedFrame_position connection grid 0 (by decide +kernel) (by decide +kernel)
    (lastPoint ▸ admitted)
  have atStart := (saved.calibratedCornerSource_jet metric grid index 0).1
  have atFinish := (saved.calibratedCornerSource_jet metric grid index 1).1
  have start : Point.Affine.affineCombination ((1 : Rational) - 0) (saved.incomingRay index) 0
      (saved.outgoingRay index) = saved.incomingRay index := by
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]; ring1
    · rw [Point.Affine.affineCombination_y]; ring1
  have finish : Point.Affine.affineCombination ((1 : Rational) - 1) (saved.incomingRay index) 1
      (saved.outgoingRay index) = saved.outgoingRay index := by
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]; ring1
    · rw [Point.Affine.affineCombination_y]; ring1
  dsimp only at atStart atFinish first last firstPoint lastPoint
  rw [start] at atStart
  rw [finish] at atFinish
  rw [← firstPoint] at first
  rw [← lastPoint] at last
  exact ⟨first.trans atStart.symm, atFinish.trans last.symm⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets
