module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualCompletion
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualCompletion
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Uniform
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Integration
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Residual
import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Data.Fin.Cases
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Uniform
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Integration
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Residual
meta import Purelib.Geometry.Space.Sphere.Implicit
meta import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Clearance
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Clearance
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.SharedFace
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Cell
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Cell
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Geodesic
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Geodesic
import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
meta import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
meta import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.DirectionFieldGradient
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.DirectionFieldGradient
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
import Purelib.Geometry.Triangles.SignedArea

/-! # Exact opposing face signs and a nonrational implicit graph crossing -/

namespace TestPurelib.Geometry.ImplicitGraphPatch

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space
open Tetrahedron (CommonFace)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original equation has the positive square-root graph on the checked box. -/
private def equation : Sparse Rational 3 :=
  let normal : Sparse Rational 3 := Sparse.atom 2
  (normal.mul normal).sub (Sparse.atom 0)

/-- Retain the same transverse and normal intervals with a supplied first lower endpoint. -/
private def domain (first : Bounds) : Box :=
  let second : Bounds := ⟨-1, 1, by decide +kernel⟩
  let normal : Bounds := ⟨1 / 2, 3 / 2, by decide +kernel⟩
  ⟨fun index => if index = 0 then first else if index = 1 then second else normal⟩

/-- Both original opposing faces have clear signs on this complete box. -/
private def acceptedBox : Box :=
  domain ⟨1 / 2, 3 / 4, by decide +kernel⟩

/-- The first coordinate reads the upper endpoint of its original transverse interval. -/
private def base : Point Rational := ⟨3 / 4, 0⟩

/-- The same base is in the original transverse interval pair of the accepted patch. -/
private theorem base_inside (patch : Patch equation acceptedBox 2) : patch.Contains base := by
  change (acceptedBox.axis 0).Contains base.x ∧ (acceptedBox.axis 1).Contains base.y
  decide +kernel

/-- The original bracket at the selected base retains the expected irrational crossing interval. -/
private def sampleCrossing : Bool :=
  match Patch.inspect equation acceptedBox 2 with
  | .certified patch _ =>
    let initial := patch.bracket base (base_inside patch)
    let refined := Bracket.latest (initial.refine 4)
    decide (refined.interval.lower = 13 / 16 ∧ refined.interval.upper = 7 / 8 ∧
      refined.lowerValue = -(23 / 256) ∧ refined.upperValue = 1 / 64)
  | _ => false

/-- Extending the transverse interval down to zero makes only the original lower face test unresolved. -/
private def lowerFaceUnresolved : Bool :=
  let wider := domain ⟨0, 3 / 4, by decide +kernel⟩
  match Patch.inspect equation wider 2 with
  | .unresolvedFaces _ (.isFalse _) (.isTrue _) _ => true
  | _ => false

#guard sampleCrossing

/-- The original trim depends on both the normal and the remaining free coordinate. -/
private def ambientTrim : Sparse Rational 3 :=
  ((Sparse.atom 2).add ((Sparse.constant (1 / 64)).mul (Sparse.atom 1))).sub (Sparse.constant (13 / 16))

/-- These normal intervals bracket the original graph over both entire trim faces. -/
private def trimFaceHeights (upper : Bool) : Bounds :=
  if upper then ⟨27 / 32, 7 / 8, by decide +kernel⟩ else ⟨11 / 16, 3 / 4, by decide +kernel⟩

/-- The checked ambient trim retains both whole-face signs and the original nonrational graph bracket. -/
private def trimsWholeGraphCell (reverse : Bool) : Bool :=
  let input := if reverse then (Sparse.constant (-1)).mul equation else equation
  match Patch.inspect input acceptedBox 2 with
  | .certified patch _ =>
    let tests := Patch.TrimCell.Tests.ofHeights patch ambientTrim 0 (by decide +kernel) trimFaceHeights
      (by intro upper; cases upper <;> decide +kernel)
    match tests.check with
    | .crossed crossing =>
      let region := Patch.TrimCell.faceRegion acceptedBox 2 0 true (trimFaceHeights true)
      let anchor := fun axis => region.endpoint axis true
      have inside : region.Contains anchor := fun axis => region.endpoint_contains axis true
      let shared := (crossing.graphs true).sharedBracketAt inside 4
      decide (0 < (patch.trimSlopeRange tests.secants 0).lower ∧
        (tests.trimFace false).range.upper < 0 ∧ 0 < (tests.trimFace true).range.lower ∧
        shared.val.interval.lower = 27 / 32 ∧ shared.val.interval.upper = 7 / 8 ∧
        shared.val.lowerValue < 0 ∧ 0 < shared.val.upperValue)
    | _ => false
  | _ => false

#guard trimsWholeGraphCell false
#guard trimsWholeGraphCell true

/-- The original nonlinear graph has a rational anchor whose gradient is transverse on all six sampled tetrahedra. -/
private def certifiedGraphGradientRay : Bool := by
  let point (axis : Fin 3) : Rational := if axis = 0 then 9 / 16 else if axis = 1 then 0 else 3 / 4
  have inside : acceptedBox.Contains point := by
    intro axis
    rcases (by decide +kernel : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2) axis with rfl | rfl | rfl
    all_goals decide +kernel
  have proper : acceptedBox.Proper := by
    intro axis
    rcases (by decide +kernel : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2) axis with rfl | rfl | rfl
    all_goals decide +kernel
  let partition : acceptedBox.Partition := .leaf acceptedBox
  let target := SectionVolume.inspect equation partition
  let leaf : Fin partition.leaves.length := ⟨0, by decide +kernel⟩
  let first := DerivativeRanges.ofEquation equation acceptedBox
  let secants := SecantRanges.ofEquation equation acceptedBox
  let gradient := ambientGradient first point
  if paid : secants.gradientLoss gradient < gradient.dot gradient then
    let ready (index : Fin 6) := 0 < target.affineDirectionalSlope leaf index (spatialCoordinate gradient)
    match Purelib.Data.Fin.Check.check ready with
    | .valid _ => exact decide (equation.eval point = 0)
    | .invalid index failed =>
      exact (failed (target.affineGradientSlope_pos proper leaf index first secants
        (fun axis => ⟨Basic.le_refl _, Basic.le_refl _⟩) inside paid)).elim
  else exact false

#guard certifiedGraphGradientRay
#guard lowerFaceUnresolved

/-- The other original certified patch takes the first coordinate as its normal. -/
private def otherBox : Box := Box.between
  (fun axis => if axis = 0 then 1 / 2 else if axis = 1 then -1 else 3 / 4)
  (fun axis => if axis = 0 then 1 else if axis = 1 then 1 else 7 / 8)

/-- Two original tetrahedra share a signed facet in the common region of two different normal charts. -/
private def facetOverlap : Bool :=
  let cell : Box := Box.between
    (fun axis => if axis = 0 then 5 / 8 else if axis = 1 then -1 / 8 else 3 / 4)
    (fun axis => if axis = 0 then 3 / 4 else if axis = 1 then 1 / 8 else 7 / 8)
  let firstVertices := cell.tetrahedronVertices 0
  let lastVertices := cell.tetrahedronVertices 2
  let proposal := CommonFace.Proposal.automatic firstVertices lastVertices
  match CommonFace.Proposal.verify proposal.inspect,
    TetrahedronInspection.inspect equation cell 0, TetrahedronInspection.inspect equation cell 2,
    Patch.inspect equation acceptedBox 2, Patch.inspect equation otherBox 0 with
  | .certified face _ _, .mixed firstReadings firstAttempt, .mixed lastReadings lastAttempt,
      .certified firstPatch _, .certified lastPatch _ =>
    match firstAttempt.verify, lastAttempt.verify with
    | .admitted firstReady, .admitted lastReady =>
      if firstLabels : firstReadings.label 0 = false ∧ firstReadings.label 1 = true then
        if lastLabels : lastReadings.label 0 = false ∧ lastReadings.label 1 = true then
          let firstFiber := Tetrahedron.Fiber.ofEdge 0 1 firstLabels.1 firstLabels.2
          let lastFiber := Tetrahedron.Fiber.ofEdge 0 1 lastLabels.1 lastLabels.2
          have positive : (0 : Rational) < 1 / 2 := by decide +kernel
          have before : (1 / 2 : Rational) < 1 := by decide +kernel
          let first := firstFiber.atTime (1 / 2) positive.le before.le
          let last := lastFiber.atTime (1 / 2) positive.le before.le
          let firstSample := firstReady.lowerSample first (firstFiber.atTime_mixed positive before) 5
          let lastSample := lastReady.lowerSample last (lastFiber.atTime_mixed positive before) 5
          let observation := spatialCoordinate (firstSample.position firstVertices)
          if inFirst : ∀ axis, (acceptedBox.axis axis).lower ≤ observation axis ∧
              observation axis ≤ (acceptedBox.axis axis).upper then
            if inLast : ∀ axis, (otherBox.axis axis).lower ≤ observation axis ∧
                observation axis ≤ (otherBox.axis axis).upper then
              let left := firstPatch.liftAt (firstPatch.project observation) (firstPatch.project_inside inFirst) 6
              let right := lastPatch.liftAt (lastPatch.project observation) (lastPatch.project_inside inLast) 4
              let residual := Fraction.abs (equation.eval observation)
              face.shared 0 && face.shared 1 && decide (firstSample.position firstVertices =
                lastSample.position lastVertices ∧ residual ≠ 0 ∧ left 1 = right 1 ∧
                ∀ axis, Fraction.abs (left axis - right axis) ≤
                  firstPatch.liftAtAllowance residual 6 axis + lastPatch.liftAtAllowance residual 4 axis)
            else false
          else false
        else false
      else false
    | _, _ => false
  | _, _, _, _, _ => false

#guard facetOverlap

/-- Compare the actual distinct-axis graph lifts through a bracket wholly inside their ambient intersection. -/
private def sliceOverlap : Bool :=
  let anchor : Fin 3 → Rational := fun axis => if axis = 0 then 5 / 8 else if axis = 1 then 0 else 13 / 16
  match Patch.inspect equation acceptedBox 2, Patch.inspect equation otherBox 0 with
  | .certified firstPatch _, .certified lastPatch _ =>
    if here : ∀ axis, (acceptedBox.axis axis).Contains (anchor axis) then
      if there : ∀ axis, (otherBox.axis axis).Contains (anchor axis) then
        match firstPatch.inspectOverlapSlice here there with
        | .crossing crossing =>
          let saved := crossing.sample 5
          let first := firstPatch.liftAt (firstPatch.project anchor) (firstPatch.project_inside here) 6
          let last := lastPatch.liftAt (lastPatch.project saved.point) (lastPatch.project_inside saved.inside.2) 4
          decide (crossing.bracket.interval.lower = 3 / 4 ∧ crossing.bracket.interval.upper = 7 / 8 ∧
            saved.point 2 = 101 / 128 ∧ saved.residual = 39 / 16384 ∧ saved.bracket.interval.width = 1 / 256 ∧
            first 1 = last 1 ∧ ∀ axis, Fraction.abs (first axis - last axis) ≤
              saved.nativeAllowance 6 axis + lastPatch.liftAtAllowance saved.residual 4 axis)
        | .positive .. | .negative .. => false
      else false
    else false
  | _, _ => false

/-- A common slice stopping strictly before the nonlinear root reports its original negative endpoint. -/
private def negativeSlice : Bool :=
  let other := Box.between
    (fun axis => if axis = 0 then 1 / 2 else if axis = 1 then -1 else 3 / 4)
    (fun axis => if axis = 0 then 1 else if axis = 1 then 1 else 25 / 32)
  let anchor : Fin 3 → Rational := fun axis => if axis = 0 then 5 / 8 else if axis = 1 then 0 else 3 / 4
  match Patch.inspect equation acceptedBox 2, Patch.inspect equation other 0 with
  | .certified patch _, .certified _ _ =>
    if here : ∀ axis, (acceptedBox.axis axis).Contains (anchor axis) then
      if there : ∀ axis, (other.axis axis).Contains (anchor axis) then
        match patch.inspectOverlapSlice here there with
        | .negative .. => decide
          (patch.overlapEval here (patch.overlapInterval here there).upper = -(15 / 1024))
        | .positive .. | .crossing .. => false
      else false
    else false
  | _, _ => false

#guard sliceOverlap
#guard negativeSlice

/-- Check the returned base displacement and the strict exclusion of a shallower return. -/
private def sliceRoundTrip : Bool :=
  let anchor : Fin 3 → Rational := fun axis => if axis = 0 then 5 / 8 else if axis = 1 then 0 else 13 / 16
  match Patch.inspect equation acceptedBox 2, Patch.inspect equation otherBox 0 with
  | .certified first _, .certified last _ =>
    if here : ∀ axis, (acceptedBox.axis axis).Contains (anchor axis) then
      if there : ∀ axis, (otherBox.axis axis).Contains (anchor axis) then
        match first.inspectOverlapSlice here there with
        | .crossing crossing =>
          let source := crossing.sample 5
          match source.roundTrip last 6 5, source.roundTrip last 0 5 with
          | .attempted _ middle (.crossed _ _ returned),
              .attempted _ shallow (.refused (.positive ..) _ _) =>
            let start := first.project anchor
            let finish := first.project returned.point
            let boundary := first.overlapInterval shallow.inside.2 shallow.inside.1
            decide (middle.point 0 = 159 / 256 ∧ returned.point 2 = 201 / 256 ∧
              start.x - finish.x = 1 / 256 ∧ start.y = finish.y ∧
              Fraction.abs (finish.x - start.x) ≤
                middle.nativeAllowance 6 0 + last.liftAtAllowance source.residual 6 0 ∧
              first.overlapEval shallow.inside.2 boundary.lower = 1 / 16)
          | _, _ => false
        | .positive .. | .negative .. => false
      else false
    else false
  | _, _ => false

/-- A first-chart slice at the transverse wall can send a finite lower sample beyond the second crossing domain. -/
private def forwardRefusal : Bool :=
  let other := Box.between
    (fun axis => if axis = 0 then 1 / 4 else if axis = 1 then -1 else 5 / 8)
    (fun axis => if axis = 0 then 1 else if axis = 1 then 1 else 7 / 8)
  let anchor : Fin 3 → Rational := fun axis => if axis = 0 then 1 / 2 else if axis = 1 then 0 else 3 / 4
  match Patch.inspect equation acceptedBox 2, Patch.inspect equation other 0 with
  | .certified first _, .certified last _ =>
    if here : ∀ axis, (acceptedBox.axis axis).Contains (anchor axis) then
      if there : ∀ axis, (other.axis axis).Contains (anchor axis) then
        match first.inspectOverlapSlice here there with
        | .crossing crossing =>
          let source := crossing.sample 3
          match source.roundTrip last 6 5 with
          | .refused (.positive ..) _ _ =>
            let boundary := last.overlapInterval source.inside.2 source.inside.1
            decide (source.point 2 = 11 / 16 ∧ last.overlapEval source.inside.2 boundary.lower = 7 / 256)
          | _ => false
        | .positive .. | .negative .. => false
      else false
    else false
  | _, _ => false

#guard sliceRoundTrip
#guard forwardRefusal

/-- The interior of the nonlinear distinct-axis overlap computes both sufficient depths without a rational zero. -/
private def interiorRoundTrip : Bool :=
  let anchor : Fin 3 → Rational := fun axis => if axis = 0 then 5 / 8 else if axis = 1 then 0 else 101 / 128
  let radius : Rational := 1 / 256
  match Patch.inspect equation acceptedBox 2, Patch.inspect equation otherBox 0 with
  | .certified first _, .certified last _ =>
    if here : ∀ axis, (acceptedBox.axis axis).Contains (anchor axis) then
      if there : ∀ axis, (otherBox.axis axis).Contains (anchor axis) then
        let limit := min first.orientation.margin last.orientation.margin * radius
        if small : Fraction.abs (equation.eval anchor) ≤ limit then
          let lo := fun axis => anchor axis - 8 * radius
          let hi := fun axis => anchor axis + 8 * radius
          if room : ∀ axis, axis = 2 ∨ axis = 0 →
              (acceptedBox.axis axis).Contains (lo axis) ∧ (acceptedBox.axis axis).Contains (hi axis) ∧
              (otherBox.axis axis).Contains (lo axis) ∧ (otherBox.axis axis).Contains (hi axis) then
            let saved : Patch.Clearance first last here there := ⟨radius, by decide +kernel, room, small⟩
            let initial := saved.initial
            match saved.run initial.val 5 with
            | .attempted _ middle (.crossed _ _ returned) =>
              decide (Fraction.abs (equation.eval anchor) = 39 / 16384 ∧
                0 < saved.firstDepth ∧ 0 < saved.middleDepth ∧
                middle.residual ≤ limit ∧ returned.point 1 = anchor 1 ∧
                Fraction.abs (returned.point 0 - anchor 0) ≤ 6 * radius)
            | .attempted _ _ (.refused ..) | .refused .. => false
          else false
        else false
      else false
    else false
  | _, _ => false

#guard interiorRoundTrip

section

open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary
open Subedge.Bound
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.ClippedTriangle (toCanonical)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

/-- The independent original positive-horizontal sphere box. -/
private def beforeBox : Box :=
  let horizontal : Bounds := ⟨2 / 5, 13 / 20, by decide +kernel⟩
  let vertical : Bounds := ⟨-41 / 50, -79 / 100, by decide +kernel⟩
  let height : Bounds := ⟨-1 / 10, 2 / 5, by decide +kernel⟩
  ⟨fun coordinate => if coordinate = 0 then horizontal else if coordinate = 1 then vertical else height⟩

/-- The independent original negative-vertical sphere box. -/
private def afterBox : Box :=
  let horizontal : Bounds := ⟨9 / 20, 61 / 100, by decide +kernel⟩
  let vertical : Bounds := ⟨-9 / 10, -13 / 20, by decide +kernel⟩
  let height : Bounds := ⟨-1 / 10, 2 / 5, by decide +kernel⟩
  ⟨fun coordinate => if coordinate = 0 then horizontal else if coordinate = 1 then vertical else height⟩

/-- The original first side varies the shared coordinate while holding the source's first parameter fixed. -/
private def sphereStripTriangle : Triangle :=
  ⟨⟨-4 / 5, -1 / 10⟩, ⟨-4 / 5, 2 / 5⟩, ⟨-81 / 100, 2 / 5⟩, by decide +kernel⟩

/-- Split the actual envelope at its other diagonal into one debt atom and one complementary atom. -/
private def otherDiagonal (first last : Point Rational) (radius : Rational) :
    CoordinateTriangle × CoordinateTriangle :=
  let a := toCanonical (AffineStrip.shift .x first (-radius))
  let b := toCanonical (AffineStrip.shift .x last (-radius))
  let c := toCanonical (AffineStrip.shift .x last radius)
  let d := toCanonical (AffineStrip.shift .x first radius)
  (⟨a, b, d⟩, ⟨b, c, d⟩)

/-- Both chart admissions, original roots, the analytic cap and independently diagonaled debt are exercised. -/
private def certifiedStripResidue : Bool :=
  match Patch.inspect Sphere.equation beforeBox 0, Patch.inspect Sphere.equation afterBox 1 with
  | .certified before _, .certified after _ =>
    let side : Fin 3 := 0
    let clocks : ClockCell := ⟨1 / 10, 19 / 20⟩
    have vertices : ∀ position, before.Contains (sphereStripTriangle.vertex position) := by
      intro position
      change (beforeBox.axis 1).Contains (sphereStripTriangle.vertex position).x ∧
        (beforeBox.axis 2).Contains (sphereStripTriangle.vertex position).y
      rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> decide +kernel
    let edge := Subedge.prepare before sphereStripTriangle side vertices clocks
      (by decide +kernel) (by decide +kernel) 4 5
    have clockRead : edge.clocks = clocks :=
      Subedge.prepare_clocks before sphereStripTriangle side vertices clocks
        (by decide +kernel) (by decide +kernel) 4 5
    let ranges := DerivativeRanges.ofEquation Sphere.equation beforeBox
    let budget := edge.prepareBound ranges 0 (by decide +kernel)
    let firstPoint : Fin 3 → Rational := fun axis => if axis = 0 then 3 / 5 else if axis = 1 then -4 / 5 else 0
    let lastPoint : Fin 3 → Rational := fun axis => if axis = 0 then 12 / 25 else if axis = 1 then -4 / 5 else 9 / 25
    let firstTime : Rational := 2 / 17
    let lastTime : Rational := 82 / 85
    have firstIn : beforeBox.Contains firstPoint := by
      intro axis
      rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> decide +kernel
    have lastIn : beforeBox.Contains lastPoint := by
      intro axis
      rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> decide +kernel
    have targetIn : afterBox.Contains firstPoint := by
      intro axis
      rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> decide +kernel
    have firstZero : Fraction.abs (Sphere.equation.eval firstPoint) ≤ (0 : Rational) := by
      rw [Sphere.equation_eval]
      decide +kernel
    have lastZero : Fraction.abs (Sphere.equation.eval lastPoint) ≤ (0 : Rational) := by
      rw [Sphere.equation_eval]
      decide +kernel
    have firstSide : before.project firstPoint = sphereStripTriangle.edge side (edge.originalClock firstTime) := by
      rw [Subedge.originalClock, clockRead]
      change (⟨firstPoint 1, firstPoint 2⟩ : Point Rational) =
        sphereStripTriangle.edge side ((1 - firstTime) * clocks.start + firstTime * clocks.finish)
      apply Point.ext <;> decide +kernel
    have lastSide : before.project lastPoint = sphereStripTriangle.edge side (edge.originalClock lastTime) := by
      rw [Subedge.originalClock, clockRead]
      change (⟨lastPoint 1, lastPoint 2⟩ : Point Rational) =
        sphereStripTriangle.edge side ((1 - lastTime) * clocks.start + lastTime * clocks.finish)
      apply Point.ext <;> decide +kernel
    let first : Subedge.Sample edge 0 := ⟨firstTime, firstPoint, by decide +kernel,
      firstIn, firstSide, firstZero⟩
    let last : Subedge.Sample edge 0 := ⟨lastTime, lastPoint, by decide +kernel,
      lastIn, lastSide, lastZero⟩
    let located := budget.locate after first.timeInside.1 first.timeInside.2 firstIn firstSide firstZero
    have _cap := first.abs_capArea_le last budget after
    let pieces := otherDiagonal (after.project edge.start) (after.project edge.finish) budget.radius
    let debt := [pieces.1]
    let filler := [pieces.2]
    let inspection := budget.inspectResidual after debt filler
    letI := inspection.checked
    if matched : inspection.residual = [] then
      let area (face : CoordinateTriangle) := coordinateTriangleArea face.first face.second face.third
      if oriented : 0 ≤ area pieces.1 ∧ 0 ≤ area pieces.2 then
        have orientation (face : CoordinateTriangle) (member : face ∈ debt ++ filler) :
            0 ≤ (1 : Rational) * area face := by
          rw [one_mul]
          change face ∈ [pieces.1, pieces.2] at member
          cases member with
          | head => exact oriented.1
          | tail _ tail =>
            cases tail with
            | head => exact oriented.2
            | tail _ absent => nomatch absent
        let jet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation Sphere.equation afterBox)
        let grid := QuarterPeriod.Quadrature.build 2
        have _reading := budget.abs_residual_reading_le after inspection matched 1 (Or.inl rfl)
          orientation jet grid (fun _ => firstPoint) (fun _ => targetIn)
        let sourceEdges : Fin 1 → Subedge before sphereStripTriangle side := fun _ => edge
        have _total := Subedge.abs_weightedCaps_le (edges := sourceEdges) (fun _ => first) (fun _ => last)
          (fun _ => budget) after jet grid (fun _ => firstPoint) (fun _ => targetIn)
        let direct :=
          decide (located.val.val < 2 ∧ 0 < budget.area after ∧ first.capArea last after ≠ 0 ∧
            0 < area pieces.1 ∧ area pieces.1 ≤ budget.area after)
        let automatic :=
          let projected : Fin 0 → CoordinateTriangle := Fin.elim0
          let edges : Fin 1 → Subedge before sphereStripTriangle side := fun _ => edge
          let budgets : ∀ index, Subedge.Bound (edges index) ranges (0 : Rational) := fun _ => budget
          let targets : Fin 1 → CoordinateTriangle := fun _ => pieces.1
          let scans := fun face => Subedge.inspectPlacements projected budgets after (targets face)
          match (scans 0).verify with
          | .unresolved .. => false
          | .covered admitted =>
            have complete : ∀ face atom, ((scans face).placements.get atom).Complete := by
              intro face
              have only : face = (0 : Fin 1) := by
                apply Fin.ext
                exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ face.isLt)
              cases only
              exact admitted
            let trial := inspectPlacedCompletion scans complete 0
            match trial.verify with
            | .unmatched .. | .orientation .. => false
            | .accepted matched oriented =>
              let jet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation Sphere.equation afterBox)
              let grid := QuarterPeriod.Quadrature.build 2
              have _debt := trial.debt_reading_le matched oriented jet grid
                (fun _ => firstPoint) (fun _ => targetIn)
              let original := Subedge.residueOccurrences scans complete 0
              let vertex := fun slot => before.liftAt (sphereStripTriangle.vertex slot) (vertices slot) 4
              let source : CoordinateTriangle := ⟨toCanonical (after.project (vertex 0)),
                toCanonical (after.project (vertex 1)), toCanonical (after.project (vertex 2))⟩
              let midpoint : Purelib.Data.Gaussian.Basic.Canonical :=
                ⟨(source.second.re + source.third.re) / 2, (source.second.im + source.third.im) / 2⟩
              let pieces : Fin 2 → CoordinateTriangle := fun slot =>
                if slot.val = 0 then ⟨source.first, source.second, midpoint⟩
                else ⟨source.first, midpoint, source.third⟩
              let common := fun face => Subedge.inspectPlacements (fun _ : Fin 1 => source) budgets after (pieces face)
              match (common 0).verify, (common 1).verify with
              | .covered firstCommon, .covered lastCommon =>
                have allCommon : ∀ face atom, ((common face).placements.get atom).Complete := by
                  intro face
                  have valid : ∀ slot : Fin 2, slot = 0 ∨ slot = 1 := by decide +kernel
                  rcases valid face with rfl | rfl
                  · exact firstCommon
                  · exact lastCommon
                let mass := Subedge.inspectProjectedSource common allCommon 0
                letI := mass.checked
                if same : mass.residual = [] then
                  have _area := mass.area_eq same
                  decide (0 < original.length ∧ 0 < trial.fillers.length ∧
                    0 < budget.area after ∧ first.capArea last after ≠ 0 ∧ located.val.val < 2 ∧
                    1 < (Subedge.sourceOccurrences common allCommon 0).length)
                else false
              | _, _ => false
        direct && automatic
      else false
    else false
  | _, _ => false

#guard certifiedStripResidue

end

section

open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- A curved chart for the original two-polynomial trimmed graph. -/
private def jointTrimBox (bothAxes : Bool) : Box :=
  ⟨fun axis => if axis = (0 : Fin 3) then
    if bothAxes then ⟨-1 / 8, 1 / 8, by decide +kernel⟩ else ⟨3 / 4, 5 / 4, by decide +kernel⟩
    else if axis = 1 then
      if bothAxes then ⟨3 / 4, 5 / 4, by decide +kernel⟩ else ⟨-1 / 4, 1 / 4, by decide +kernel⟩
    else ⟨3 / 4, 5 / 4, by decide +kernel⟩⟩

/-- The exact two-equation point used by the retained original polynomial jets. -/
private def jointTrimPoint (bothAxes : Bool) (axis : Fin 3) : Rational :=
  if bothAxes then if axis = 0 then 0 else 1
  else if axis = 1 then 0 else 1

/-- The displayed coordinates lie inside the same original chart. -/
private theorem jointTrimPoint_inside (bothAxes : Bool) :
    (jointTrimBox bothAxes).Contains (jointTrimPoint bothAxes) := by
  intro axis
  have exhaustive : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases exhaustive axis with rfl | rfl | rfl <;> cases bothAxes <;> decide +kernel

/-- Read both original derivatives, the oriented geodesic rate and the independent frame connection. -/
private def checksJointTrimTurning (bothAxes : Bool) : Bool :=
  let z : Sparse Rational 3 := Sparse.atom 2
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let f := if bothAxes then ((z.mul z).sub x).sub y else (z.mul z).sub x
  let g := if bothAxes then y.sub z else (y.sub z).add x
  let box := jointTrimBox bothAxes
  match Patch.inspect f box 2 with
  | .certified patch _ =>
    let ranges := SecantRanges.ofEquation g box
    match StrictSign.check (patch.trimSlopeRange ranges (solvingAxis 2 true)) with
    | .signed sign =>
      let p := jointTrimPoint bothAxes
      let jet := differentialAt patch ranges (PolynomialJet.ofRanges (DerivativeRanges.ofEquation f box))
        (PolynomialJet.ofRanges (DerivativeRanges.ofEquation g box)) true sign p (jointTrimPoint_inside bothAxes)
      let goodVelocity : Vector3 Rational := if bothAxes then ⟨1, 1, 1⟩ else ⟨1, -1 / 2, 1 / 2⟩
      let goodAccel : Vector3 Rational := if bothAxes then ⟨0, -2, -2⟩ else ⟨0, -1 / 4, -1 / 4⟩
      let expectedRate : Rational := if bothAxes then -2 / 15 else 0
      let forward := Differential.boundaryForward true sign
      let grid := Quadrature.build 2
      have _finiteRate := jet.periodGeodesic_gap grid (Quadrature.build 3) forward
      decide (f.eval p = 0 ∧ g.eval p = 0 ∧ jet.velocity = goodVelocity ∧ jet.acceleration = goodAccel ∧
        jet.connectionRate = expectedRate ∧ forward = false ∧ 0 < jet.periodGeodesic grid forward)
    | .possible _ => false
  | _ => false

#guard checksJointTrimTurning false
#guard checksJointTrimTurning true

end

end TestPurelib.Geometry.ImplicitGraphPatch
