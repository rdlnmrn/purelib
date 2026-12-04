module

import Purelib.Examples.Geometry.Sphere.ShellMesh
meta import Purelib.Examples.Geometry.Sphere.ShellMesh
import Purelib.Geometry.Space.Box.Partition.Tetrahedra
meta import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Equation
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Equation

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Partition
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Partition
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Topology.Mesh.CoordinateTriangulation
meta import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Algebra.FiniteSum.Fin
meta import Purelib.Algebra.FiniteSum.Fin
meta import Purelib.Data.Rat.Bounds.Abs
import Purelib.Examples.Geometry.Sphere.StellarMesh.Implicit
meta import Purelib.Examples.Geometry.Sphere.StellarMesh.Implicit
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Approximation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Reconstruction
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Reconstruction
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Buffer
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Buffer
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Approximation
import Purelib.Geometry.Space.Box.Clearance
meta import Purelib.Geometry.Space.Box.Clearance
import Purelib.Geometry.Plane.Point.Basic
import Purelib.NumberTheory.SquareClass.Rational.Nonsquare
import Purelib.Data.Nat.Order
import Purelib.Data.Fin.Cases
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Geometry.Surfaces.Implicit.Boundary
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Perturbation.Transport
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Perturbation.Transport
meta import Purelib.Geometry.Surfaces.Implicit.Boundary
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.ClosedGraphPullback
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.ClosedGraphPullback
import Purelib.Approximation.Gaussian.Observation.Transcript
meta import Purelib.Approximation.Gaussian.Observation.Transcript
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
import Purelib.Geometry.Surfaces.Implicit.Margins
meta import Purelib.Geometry.Surfaces.Implicit.Margins
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Differential
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Differential
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Section
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Section
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood
import Purelib.Geometry.Surfaces.Implicit.Crossing
meta import Purelib.Geometry.Surfaces.Implicit.Crossing
import Purelib.Polynomial.Multivariate.Sparse
meta import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Sphere.Implicit.Curvature
import Purelib.Tactic.Ring
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Bounded box preparation for the original unit sphere equation -/

namespace TestPurelib.Geometry.ImplicitSphereRegularity

open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Fin.Cases (three)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location locate)
open Purelib.Examples.Geometry.Sphere
open Purelib.NumberTheory.SquareClass.Rational
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Sphere (equation environment gaussian)
open Purelib.Examples.Geometry.Sphere
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The sphere is inspected inside one closed rational cube. -/
private def domain : Box :=
  let axis : Bounds := ⟨-(9 / 8), 9 / 8, by decide +kernel⟩
  ⟨fun _ => axis⟩

/-- The actual unit-sphere polynomial has a uniform margin of one quarter on all rational points.

If the absolute value of some coordinate reaches one half, the actual
partial reads twice that coordinate. If all three coordinates have
smaller magnitude, the quadrance is at most three quarters.
-/
private theorem sphere_margin (point : Fin 3 → Rational) :
    1 / 4 ≤ ratAbs (equation.eval point) ∨
      ∃ axis : Fin 3, 1 / 4 ≤ ratAbs ((equation.coordinateDerivative axis).eval point) := by
  match Purelib.Data.Fin.Check.check (fun axis => ratAbs (point axis) < 1 / 2) with
  | .invalid axis large =>
    apply Or.inr
    refine ⟨axis, ?_⟩
    rw [Purelib.Geometry.Space.Sphere.coordinateDerivative_eval, Bounds.Abs.abs_mul_direct,
      Bounds.Abs.abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 2)]
    exact (show (1 / 4 : Rational) ≤ 2 * (1 / 2) by decide +kernel).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.le_of_not_gt_direct large) (by decide +kernel))
  | .valid small =>
    apply Or.inl
    have sq_le (axis : Fin 3) : point axis ^ 2 ≤ 1 / 4 := by
      have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct (point axis)) (small axis).le 2
      rw [Bounds.Abs.abs_sq_direct, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide +kernel] at squared
      exact squared
    have exactValue : equation.eval point = point 0 ^ 2 + point 1 ^ 2 + point 2 ^ 2 - 1 := by
      rw [Purelib.Geometry.Space.Sphere.equation_eval]
      change point 0 * point 0 + point 1 * point 1 + point 2 * point 2 - 1 = _
      ring1
    have quad := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (sq_le 0) (sq_le 1)) (sq_le 2)
    have sign : equation.eval point ≤ -(1 / 4) := by
      rw [exactValue]
      exact (Arithmetic.sub_le_sub_right_direct quad 1).trans_eq (by decide +kernel)
    exact ((show (1 / 4 : Rational) = -(-(1 / 4)) by decide +kernel).trans_le
      (Arithmetic.neg_le_neg_direct sign)).trans (Basic.le_max_right _ _)

/-- The actual volume inspector resolves every original sphere leaf at the derived depth and every later depth. -/
private theorem sphere_volume_ready (depth : Nat)
    (sufficient : VolumeInspection.sufficientDepth equation domain (1 / 4) ≤ depth) :
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule depth) domain
    ∀ index : Fin partition.leaves.length, ((VolumeInspection.inspect equation partition).get index).Resolved :=
  VolumeInspection.inspect_resolved_of_margin equation domain (by decide +kernel)
    (fun point _ => sphere_margin point) sufficient

/-- The one-leaf attempt retains the original unresolved box. -/
private def unresolvedWithoutSplits : Bool :=
  let partition := Box.Partition.leaf domain
  let inspection := VolumeInspection.inspect equation partition
  match inspection.verify with
  | .invalid index _ =>
    match inspection.get index with
    | .unresolved _ _ _ _ => true
    | _ => false
  | .valid _ => false

#guard unresolvedWithoutSplits

/-- The certified sphere inspections read the positive wall and whole-volume margins from the cached signs. -/
private def resolvesAfterBisection : Bool :=
  let faces := BoundaryPartition.bisect domain []
  let boundary := BoundaryInspection.inspect equation faces
  let partition := Box.Partition.bisect [0, 1, 2, 0, 1, 2] domain
  let volume := VolumeInspection.inspect equation partition
  match boundary.verify, volume.verify with
  | .certified wallReady, .valid volumeReady =>
    let wall := boundary.margin wallReady
    let regular := volume.margin volumeReady
    decide (wall.val = 17 / 64 ∧ regular.val = 13 / 256)
  | _, _ => false

#guard resolvesAfterBisection

/-- Fix the transverse sphere coordinates to one half and zero. -/
private def sectionPoint (coordinate : Fin 3) : Rational :=
  if coordinate = 0 then 1 / 2 else 0

/-- The original positive vertical interval brackets the sphere section. -/
private def verticalInterval : Bounds :=
  ⟨1 / 2, 1, by decide +kernel⟩

/-- Retain the original coordinate fiber as a degenerate three-coordinate box. -/
private def fiberBox : Box :=
  ⟨fun direction =>
    if direction = 2 then verticalInterval else Interval.Arithmetic.constant (sectionPoint direction)⟩

/-- Retain the original transverse coordinates and the positive vertical direction. -/
private def verticalFiber : Fiber fiberBox where
  direction := 2
  base := sectionPoint
  base_inside := by
    intro coordinate different
    change (if coordinate = 2 then verticalInterval else Interval.Arithmetic.constant
      (sectionPoint coordinate)).Contains (sectionPoint coordinate)
    rewrite [ite_eq_right different]
    exact ⟨le_rfl, le_rfl⟩

/-- Three rational bisections bracket the sphere crossing with height squared three quarters. -/
private def isolatesVerticalCrossing : Bool :=
  let secants := AxisSecants.ofEquation equation fiberBox verticalFiber.direction
  match StrictSign.check secants.range with
  | .signed (.positive positive) =>
    let sign := StrictSign.positive positive
    let evaluate := secants.orientedEval (fiber := verticalFiber) sign
    if below : evaluate (fiberBox.axis verticalFiber.direction).lower ≤ 0 then
      if above : 0 ≤ evaluate (fiberBox.axis verticalFiber.direction).upper then
        let original := secants.bracket (fiber := verticalFiber) sign below above
        let current := Bracket.latest (original.refine 3)
        decide (current.interval.lower = 13 / 16 ∧ current.interval.upper = 7 / 8 ∧
          current.lowerValue = -(23 / 256) ∧ current.upperValue = 1 / 64)
      else false
    else false
  | _ => false

#guard isolatesVerticalCrossing

/-- No rational height on the original positive vertical sphere fiber is a root. -/
private theorem verticalOriginal_ne_zero (height : Rational) :
    equation.eval (fun axis => if axis = 2 then height else sectionPoint axis) ≠ 0 := by
  intro root
  rw [Purelib.Geometry.Space.Sphere.equation_eval] at root
  change (1 / 2 : Rational) * (1 / 2) + 0 * 0 + height * height - 1 = 0 at root
  apply Nonsquare.square_ne_three (2 * height)
  calc
    _ = 4 * ((1 / 2 : Rational) * (1 / 2) + 0 * 0 + height * height - 1) +
      (4 - 4 * ((1 / 2 : Rational) * (1 / 2) + 0 * 0)) := by ring1
    _ = 3 := by rw [root]; decide +kernel

/-- Three inspected boxes use the same original transverse sphere parameter and different vertical walls. -/
private def verticalGraphBox (horizontal vertical normal : Bounds) : Box :=
  ⟨fun axis => if axis = 0 then horizontal else if axis = 1 then vertical else normal⟩

/-- Resolve two independent names of the same original irrational sphere point through one checked chart.

The two source brackets have different rational initialization walls.
Their common chart containment pays all later stages from the actual
sample clearance and the source displacement modulus. The comparison
uses independently later source stages and a common later graph depth.
The same irrational height is a transverse coordinate of a second
normal direction. The separately sampled round trip pays both of its
actual finite floors in that chart.
-/
private def checksNonrationalGraphTail : Bool :=
  let leftBox := verticalGraphBox ⟨3 / 8, 5 / 8, by decide +kernel⟩
    ⟨-(1 / 16), 1 / 16, by decide +kernel⟩ ⟨3 / 4, 1, by decide +kernel⟩
  let rightBox := verticalGraphBox ⟨31 / 64, 33 / 64, by decide +kernel⟩
    ⟨-(1 / 64), 1 / 64, by decide +kernel⟩ ⟨13 / 16, 7 / 8, by decide +kernel⟩
  let chartBox := verticalGraphBox ⟨1 / 4, 3 / 4, by decide +kernel⟩
    ⟨-(1 / 8), 1 / 8, by decide +kernel⟩ ⟨3 / 8, 17 / 16, by decide +kernel⟩
  let rotatedBox := verticalGraphBox ⟨1 / 4, 3 / 4, by decide +kernel⟩
    ⟨-(1 / 64), 1 / 64, by decide +kernel⟩ ⟨13 / 16, 7 / 8, by decide +kernel⟩
  let parameter : Point Rational := ⟨1 / 2, 0⟩
  match Graph.Patch.inspect equation leftBox 2, Graph.Patch.inspect equation rightBox 2,
      Graph.Patch.inspect equation chartBox 2, Graph.Patch.inspect equation rotatedBox 0 with
  | .certified left _, .certified right _, .certified chart _, .certified rotated _ =>
    have leftBase : left.Contains parameter := by
      change ((3 / 8 : Rational) ≤ 1 / 2 ∧ 1 / 2 ≤ 5 / 8) ∧ (-(1 / 16 : Rational) ≤ 0 ∧ 0 ≤ 1 / 16)
      decide +kernel
    have rightBase : right.Contains parameter := by
      change ((31 / 64 : Rational) ≤ 1 / 2 ∧ 1 / 2 ≤ 33 / 64) ∧ (-(1 / 64 : Rational) ≤ 0 ∧ 0 ≤ 1 / 64)
      decide +kernel
    let first := left.pointApproximation parameter leftBase
    let last := right.pointApproximation parameter rightBase
    let transverseY := last.realCoordinate 1
    let transverseZ := last.realCoordinate 2
    have fits (depth : Nat) : rotated.Contains ⟨(transverseY.sample depth).re, (transverseZ.sample depth).re⟩ := by
      change (rotatedBox.axis 1).Contains (realPoint (last.sample depth 1)).re ∧
        (rotatedBox.axis 2).Contains (realPoint (last.sample depth 2)).re
      rw [realPoint_re, realPoint_re]
      exact ⟨last.inside depth 1, last.inside depth 2⟩
    let switched := rotated.pointApproximationFromCoordinates transverseY transverseZ fits
    have refinement : rightBox.Refines rotatedBox := by
      intro axis
      rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
      · change (1 / 4 : Rational) ≤ 31 / 64 ∧ (33 / 64 : Rational) ≤ 3 / 4
        decide +kernel
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    let cut := 2
    let contained (depth : Nat) (_ : cut ≤ depth) := refinement.contains (last.inside depth)
    let rebuilt := rotated.reconstruct last cut contained
    let request := (1 / 2 : Rational) ^ 20
    have requested : 0 < request := Arithmetic.pow_pos_direct (by decide +kernel : (0 : Rational) < 1 / 2) 20
    let replay := (rotated.reconstruct_equivalent last cut contained 0).compare 11 13 request requested
    let stage := 12
    let firstRoom := chartBox.clearance (first.sample stage)
    let lastRoom := chartBox.clearance (last.sample stage)
    if room : 0 < firstRoom ∧ 0 < lastRoom then
      if ready : first.displacementDepth firstRoom ≤ stage ∧ last.displacementDepth lastRoom ≤ stage then
        let firstContains (depth : Nat) (after : stage ≤ depth) : chartBox.Contains (first.sample depth) :=
          Box.contains_of_coordinate_gap (show firstRoom ≤ chartBox.clearance (first.sample stage) from le_rfl)
            (fun axis => (first.displacement_lt room.1 ready.1 after axis).le)
        let lastContains (depth : Nat) (after : stage ≤ depth) : chartBox.Contains (last.sample depth) :=
          Box.contains_of_coordinate_gap (show lastRoom ≤ chartBox.clearance (last.sample stage) from le_rfl)
            (fun axis => (last.displacement_lt room.2 ready.2 after axis).le)
        let leftPaid := chart.resolvePoint first stage firstContains (1 / 128) (by decide +kernel)
        let rightPaid := chart.resolvePoint last stage lastContains (1 / 128) (by decide +kernel)
        let early := leftPaid.stage + 1
        let late := rightPaid.stage + 2
        let fine := max leftPaid.depth rightPaid.depth + 3
        have firstLater : leftPaid.stage ≤ early := Nat.le_add_right _ _
        have lastLater : rightPaid.stage ≤ late := Nat.le_add_right _ _
        have firstFine : leftPaid.depth ≤ fine :=
          (Purelib.Data.Nat.Order.le_max_left _ _).trans (Nat.le_add_right _ _)
        have lastFine : rightPaid.depth ≤ fine :=
          (Purelib.Data.Nat.Order.le_max_right _ _).trans (Nat.le_add_right _ _)
        have same : chart.project (first.sample early) = chart.project (last.sample late) := by
          change left.project (first.sample early) = right.project (last.sample late)
          rw [left.pointApproximation_project, right.pointApproximation_project]
        let compared : {gap : Rational // gap < 1 / 128 + 1 / 128} :=
          ⟨ratAbs (first.sample early 2 - last.sample late 2),
            Graph.Patch.PointResolution.close_of_project_eq chart leftPaid rightPaid
              firstLater lastLater firstFine lastFine same 2⟩
        decide (first.sample 0 2 = 3 / 4 ∧ last.sample 0 2 = 13 / 16 ∧
          first.sample early 0 = 1 / 2 ∧ first.sample early 1 = 0 ∧
          last.sample late 0 = 1 / 2 ∧ last.sample late 1 = 0 ∧
          first.residual early ≠ 0 ∧ last.residual late ≠ 0 ∧ compared.val < 1 / 64 ∧
          switched.sample fine 1 = last.sample fine 1 ∧ switched.sample fine 2 = last.sample fine 2 ∧
          ratAbs (switched.sample fine 0 - 1 / 2) < 1 / 1024 ∧
          11 ≤ replay.leftIndex ∧ 13 ≤ replay.rightIndex ∧
          (last.sample (replay.leftIndex + 1) 0 - rebuilt.sample (replay.rightIndex + 3) 0) ^ 2 < request)
      else false
    else false
  | _, _, _, _ => false

#guard checksNonrationalGraphTail

/-- The first whole box admits the positive horizontal graph of the unit sphere. -/
private def positiveNormalBox : Box :=
  let horizontal : Bounds := ⟨57 / 100, 63 / 100, by decide +kernel⟩
  let vertical : Bounds := ⟨-81 / 100, -79 / 100, by decide +kernel⟩
  let height : Bounds := ⟨-1 / 100, 1 / 100, by decide +kernel⟩
  ⟨fun coordinate => if coordinate = 0 then horizontal else if coordinate = 1 then vertical else height⟩

/-- The separate whole box admits the negative vertical graph of the same sphere. -/
private def negativeNormalBox : Box :=
  let horizontal : Bounds := ⟨59 / 100, 61 / 100, by decide +kernel⟩
  let vertical : Bounds := ⟨-83 / 100, -77 / 100, by decide +kernel⟩
  let height : Bounds := ⟨-1 / 100, 1 / 100, by decide +kernel⟩
  ⟨fun coordinate => if coordinate = 0 then horizontal else if coordinate = 1 then vertical else height⟩

/-- The negatively oriented chart change keeps the nonzero signed curvature and both original finite corrections. -/
private def checksSignedChartTransition : Bool :=
  match Graph.Patch.inspect equation positiveNormalBox 0, Graph.Patch.inspect equation negativeNormalBox 1 with
  | .certified before _, .certified after _ =>
    let point : Fin 3 → Rational := fun axis => if axis = 0 then 3 / 5 else if axis = 1 then -4 / 5 else 0
    let beforeRanges := DerivativeRanges.ofEquation equation positiveNormalBox
    let beforeJet := PolynomialJet.ofRanges beforeRanges
    let afterJet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation negativeNormalBox)
    have inBefore : positiveNormalBox.Contains point := by
      intro axis
      rcases three axis with rfl | rfl | rfl <;> decide +kernel
    have inAfter : negativeNormalBox.Contains point := by
      intro axis
      rcases three axis with rfl | rfl | rfl <;> decide +kernel
    let grid := Quadrature.build 2
    let jacobian := Graph.Patch.transitionAt beforeRanges 0 1 point
    let first := Graph.Patch.orientedQuarterAt beforeJet 0 point grid
    let last := Graph.Patch.orientedQuarterAt afterJet 1 point grid
    let firstCorrection := before.orientedFullTurnDefectAt beforeJet point inBefore grid
    let lastCorrection := after.orientedFullTurnDefectAt afterJet point inAfter grid
    have _transport := before.orientedQuarterAt_transition after beforeJet afterJet point inBefore inAfter grid
    decide (equation.eval point = 0 ∧ jacobian.determinant = -(4 / 3) ∧
      0 < first ∧ last < 0 ∧ jacobian.determinant * last = first ∧
      beforeJet.fullTurnValue 0 grid point - first / grid.fullTurnDenominator = firstCorrection.val ∧
      -afterJet.fullTurnValue 1 grid point - last / grid.fullTurnDenominator = lastCorrection.val)
  | _, _ => false

#guard checksSignedChartTransition

section

open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)

/-- The actual source edge keeps its second parameter fixed while its first parameter crosses the original sphere. -/
private def subedgeTriangle : Triangle :=
  ⟨⟨-801 / 1000, 0⟩, ⟨-799 / 1000, 0⟩, ⟨-799 / 1000, 1 / 1000⟩, by decide +kernel⟩

/-- The original sphere point at the interior subclock lies off the finite projected boundary chord. -/
private def checksCurvedSubedge : Bool :=
  match Graph.Patch.inspect equation positiveNormalBox 0, Graph.Patch.inspect equation negativeNormalBox 1 with
  | .certified before _, .certified after _ =>
    let side : Fin 3 := 0
    let firstClock : Rational := 1 / 8
    let lastClock : Rational := 7 / 8
    let time : Rational := 1 / 2
    let point : Fin 3 → Rational := fun axis => if axis = 0 then 3 / 5 else if axis = 1 then -4 / 5 else 0
    have vertices : ∀ position, before.Contains (subedgeTriangle.vertex position) := by
      intro position
      change (positiveNormalBox.axis 1).Contains (subedgeTriangle.vertex position).x ∧
        (positiveNormalBox.axis 2).Contains (subedgeTriangle.vertex position).y
      rcases three position with rfl | rfl | rfl <;> decide +kernel
    have firstLower : 0 ≤ firstClock := by decide +kernel
    have firstUpper : firstClock ≤ 1 := by decide +kernel
    have lastLower : 0 ≤ lastClock := by decide +kernel
    have lastUpper : lastClock ≤ 1 := by decide +kernel
    have timeLower : 0 ≤ time := by decide +kernel
    have along : before.project point = subedgeTriangle.edge side ((1 - time) * firstClock + time * lastClock) := by
      change (⟨point 1, point 2⟩ : Purelib.Geometry.Plane.Point Rational) =
        subedgeTriangle.edge side ((1 - time) * firstClock + time * lastClock)
      apply Purelib.Geometry.Plane.Point.ext <;> decide +kernel
    let a := before.triangleSideLift subedgeTriangle vertices 8 side firstLower firstUpper
    let b := before.triangleSideLift subedgeTriangle vertices 9 side lastLower lastUpper
    let ranges := DerivativeRanges.ofEquation equation positiveNormalBox
    let midErr := Fraction.abs (Graph.sampleError ranges 0 a point)
    let endErr := Fraction.abs (Graph.sampleError ranges 0 a b)
    have _band := before.abs_triangleSide_projected_edge_gap_le after ranges subedgeTriangle vertices side
      firstLower firstUpper lastLower lastUpper 8 9 timeLower along
      (middleError := midErr) (endError := endErr) (le_refl _) (le_refl _)
    let read := after.project point
    let chord := affineCombination (1 - time) (after.project a) time (after.project b)
    decide (equation.eval point = 0 ∧ read.x = chord.x ∧ read.y ≠ chord.y ∧
      Fraction.abs (read.y - chord.y) ≤ midErr + time * endErr)
  | _, _ => false

#guard checksCurvedSubedge

end

section

open Purelib.Geometry.Rational renaming Box → PlaneBox
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

/-- Two actual oriented source triangles share the diagonal of the small original parameter box. -/
private def overlapTriangles : List CoordinateTriangle :=
  let a := ⟨-801 / 1000, -1 / 1000⟩
  let b := ⟨-799 / 1000, -1 / 1000⟩
  let c := ⟨-799 / 1000, 1 / 1000⟩
  let d := ⟨-801 / 1000, 1 / 1000⟩
  [⟨a, b, c⟩, ⟨a, c, d⟩]

/-- Decide an actual displayed interval membership. -/
local instance (bounds : Bounds) (point : Rational) : Decidable (bounds.Contains point) :=
  inferInstanceAs (Decidable (bounds.lower ≤ point ∧ point ≤ bounds.upper))

/-- Decide an actual displayed three-axis membership. -/
local instance (box : Box) (point : Fin 3 → Rational) : Decidable (box.Contains point) :=
  inferInstanceAs (Decidable (∀ index, (box.axis index).Contains (point index)))

/-- The explicit source parameter box is independent of the admission proof. -/
private def overlapSourcePlane : PlaneBox :=
  ⟨-81 / 100, -79 / 100, -1 / 100, 1 / 100, by decide +kernel, by decide +kernel⟩

/-- Both actual signed sphere terms use their original chart and finite graph tag. -/
private def checksSignedChartPartition : Bool :=
  match Graph.Patch.inspect equation positiveNormalBox 0, Graph.Patch.inspect equation negativeNormalBox 1 with
  | .certified before _, .certified after _ =>
    let mesh := CoordinateTriangulation.build overlapTriangles
    have parameters : ∀ index, before.parameterBox.Contains (mesh.coordinate index) := by
      change ∀ index, overlapSourcePlane.Contains (mesh.coordinate index)
      dsimp only [mesh]
      decide +kernel
    let faceZero : Fin overlapTriangles.length := ⟨0, by decide +kernel⟩
    let faceOne : Fin overlapTriangles.length := ⟨1, by decide +kernel⟩
    let saved := Graph.Patch.VertexLifts.prepare before mesh 8 parameters
    let grid := Quadrature.build 2
    let firstJet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation positiveNormalBox)
    let lastJet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation negativeNormalBox)
    let keep : Fin overlapTriangles.length → Bool := fun face => face.val = 0
    if inside : ∀ face : Fin overlapTriangles.length,
        negativeNormalBox.Contains (saved.points (mesh.triangulation.faces face).first)
    then
      let last := fun face => saved.targetTerm after lastJet grid face 8 (inside face)
      let first := saved.sourceTerm firstJet grid
      let variation := after.periodVariation lastJet
      let radius := fun face : Fin overlapTriangles.length =>
        let original := saved.points (mesh.triangulation.faces face).first
        after.liftAtAllowance (Fraction.abs (equation.eval original)) 8 1
      let movement := fun face : Fin overlapTriangles.length => max 1 variation.spatial * radius face
      if paid : ∀ face, 0 ≤ movement face ∧ variation.spatial * radius face ^ 2 ≤
          (grid.fullTurnDenominator * movement face) ^ 2
      then
        let fee := fun face : Fin overlapTriangles.length =>
          let slots := mesh.triangulation.faces face
          let anchor := saved.points slots.first
          let left := saved.points slots.second
          let right := saved.points slots.third
          let sourceArea := Graph.Patch.triangleArea (saved.projectedFace before face)
          let targetArea := Graph.Patch.triangleArea (saved.projectedFace after face)
          let sourceDefect := (before.orientedFullTurnDefectAt firstJet anchor (saved.inside slots.first) grid).val
          let targetDefect := (after.orientedFullTurnDefectAt lastJet anchor (inside face) grid).val
          let targetValue := after.orientedFullTurnAt lastJet grid anchor
          let areaFee := before.transitionChordAllowance after (DerivativeRanges.ofEquation equation positiveNormalBox)
            anchor left right (saved.heightAllowance slots.first slots.second)
            (saved.heightAllowance slots.first slots.third)
          Fraction.abs targetArea * (movement face + Fraction.abs targetDefect) +
            areaFee * Fraction.abs (targetValue - targetDefect) + Fraction.abs sourceArea * Fraction.abs sourceDefect
        have corresponding (face : Fin overlapTriangles.length) (_ : keep face = true) :
            Fraction.abs (last face - first face) ≤ fee face :=
          saved.abs_face_sub_le after firstJet lastJet variation grid face 8 (inside face)
            (paid face).1 (paid face).2
        have _fold := saved.abs_curvature_sub_le after firstJet lastJet grid 8 inside keep fee corresponding
        let cutArea := saved.boundaryArea after keep
        decide (Graph.Patch.triangleArea (saved.projectedFace before faceZero) =
          Graph.Patch.triangleArea (saved.projectedFace before faceOne) ∧
          0 < Graph.Patch.triangleArea (saved.projectedFace before faceZero) ∧
          Graph.Patch.triangleArea (saved.projectedFace after faceZero) < 0 ∧
          Graph.Patch.triangleArea (saved.projectedFace after faceOne) < 0 ∧
          0 < cutArea ∧ 0 < sumFin first ∧ 0 < sumFin last ∧ 0 < fee faceZero)
      else false
    else false
  | _, _ => false

#guard checksSignedChartPartition

end

/-- Locate an actual rational zero in the refined mesh and check its chart and equation curvature. -/
private def locateRefinedZero : Bool :=
  let point := (⟨1 / 3, 2 / 3, 2 / 3⟩ : Purelib.LinearAlgebra.Coordinates3.Vector Rational)
  if zero : equation.eval (environment point) = 0 then
    let supplied := StellarMesh.mesh 1
    let saved := StellarMesh.locateEquation supplied (environment point) zero
    let face := supplied.source saved.1
    let parameter := saved.2.val
    let image := StellarMesh.charts.position face parameter
    let inverse := StellarMesh.charts.coordinates face point
    decide (image = point ∧ inverse = parameter ∧ equation.eval (environment image) = 0 ∧
      gaussian (environment image) = 1)
  else false

#guard locateRefinedZero

/-- The original sphere chart checks its exact or small-residual rational anchor and its signed orientation. -/
private def checksLocalNeighborhood (height : Rational) (positive anchorZero : Bool) : Bool :=
  let point : Fin 3 → Rational := fun axis => if axis = 2 then height else 0
  if inside : ∀ axis, (domain.axis axis).lower < point axis ∧ point axis < (domain.axis axis).upper then
    if regular : (equation.coordinateDerivative 2).eval point ≠ 0 then
      if paid : ratAbs (equation.eval point) < Graph.Patch.neighborhoodResidualLimit equation domain point 2 then
        let depth := Graph.Patch.neighborhoodDepth equation domain point 2
        let box := Graph.Patch.neighborhoodBox inside regular depth
        let computed := Graph.Patch.neighborhood inside regular paid (show
          Graph.Patch.neighborhoodDepth equation domain point 2 ≤ depth from Nat.le_refl _)
        match Graph.Patch.inspect equation box 2 with
        | .certified patch _ =>
          let same := decide (patch.tests.lower.range.lower = computed.tests.lower.range.lower ∧
            patch.tests.upper.range.upper = computed.tests.upper.range.upper)
          let original := decide (equation.eval point = 0) == anchorZero
          match patch.orientation with
          | .positive _ => positive && same && original
          | .negative _ => !positive && same && original
        | _ => false
      else false
    else false
  else false

#guard checksLocalNeighborhood 1 true true
#guard checksLocalNeighborhood (-1) false true
#guard checksLocalNeighborhood (257 / 256) true false

/-- Each exact boundary pole coordinate pays one quarter of value separation on the original outer cube. -/
private theorem sphere_boundary_margin (axis : Fin 3) (upper : Bool) (point : Fin 3 → Rational)
    (inside : (domain.face axis upper).Contains point) : 1 / 4 ≤ ratAbs (equation.eval point) := by
  have wall := ((domain.face_contains_iff axis upper point).mp inside).2
  have square : point axis ^ 2 = (9 / 8 : Rational) ^ 2 := by
    cases upper
    · rw [domain.endpoint_lower] at wall
      change point axis = -(9 / 8) at wall
      rw [wall]
      decide +kernel
    · rw [domain.endpoint_upper] at wall
      change point axis = 9 / 8 at wall
      rw [wall]
  have lower : point axis ^ 2 ≤ point 0 ^ 2 + point 1 ^ 2 + point 2 ^ 2 := by
    have possible : ∀ coordinate : Fin 3, coordinate = 0 ∨ coordinate = 1 ∨ coordinate = 2 := by decide +kernel
    have nonnegative (coordinate : Fin 3) := Arithmetic.sq_nonneg_direct (point coordinate)
    rcases possible axis with rfl | rfl | rfl
    · have a := Arithmetic.add_le_add_direct (show point 0 ^ 2 ≤ point 0 ^ 2 from le_rfl) (nonnegative 1)
      rw [add_zero] at a
      have b := Arithmetic.add_le_add_direct a (nonnegative 2)
      rw [add_zero] at b
      exact b
    · have a := Arithmetic.add_le_add_direct (nonnegative 0) (show point 1 ^ 2 ≤ point 1 ^ 2 from le_rfl)
      rw [zero_add] at a
      have b := Arithmetic.add_le_add_direct a (nonnegative 2)
      rw [add_zero] at b
      exact b
    · have b := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (nonnegative 0) (nonnegative 1))
        (show point 2 ^ 2 ≤ point 2 ^ 2 from le_rfl)
      rwa [zero_add, zero_add] at b
  have evaluation : equation.eval point = point 0 ^ 2 + point 1 ^ 2 + point 2 ^ 2 - 1 := by
    rw [Purelib.Geometry.Space.Sphere.equation_eval]
    change point 0 * point 0 + point 1 * point 1 + point 2 * point 2 - 1 = _
    ring1
  have bound := Arithmetic.sub_le_sub_right_direct lower 1
  rw [square, ← evaluation] at bound
  exact (show (1 / 4 : Rational) ≤ (9 / 8 : Rational) ^ 2 - 1 by decide +kernel).trans
    (bound.trans (Basic.le_max_left _ _))

/-- The original mixed sphere cell can use actual checked chart widths larger than the sufficient radius. -/
private def coversMixedSphereCell (wide : Bool) : Bool :=
  let saved := SecantRanges.ofEquation equation domain
  have positive : 0 < (1 / 4 : Rational) := by decide +kernel
  let request := Graph.Patch.NeighborhoodScale.ofBoundary saved positive positive
  let depth := request.coveringDepth
  let widthAt (rounds : Nat) (axis : Fin 3) := (1 / 2 : Rational) ^ rounds * (domain.axis axis).width
  let step := if wide then 32 * request.radius else request.radius / 4
  let cell := Box.between (fun axis => if axis = 2 then 1 - step else 0)
    (fun axis => if axis = 2 then 1 + step else step)
  if refines : ∀ axis, (domain.axis axis).lower ≤ (cell.axis axis).lower ∧
      (cell.axis axis).upper ≤ (domain.axis axis).upper then
    match TetrahedronInspection.inspect equation cell 0 with
    | .mixed readings attempt =>
      let inspection := TetrahedronInspection.Inspection.mixed readings attempt
      if ready : inspection.Resolved then
        let middle : Barycentric := ⟨fun _ => 1 / 4, fun _ => by decide +kernel, by decide +kernel⟩
        if mixed : middle.Mixed readings.label then
          let crossing : inspection.CrossingAt middle := ⟨attempt, rfl, ready, mixed⟩
          match Graph.Patch.NeighborhoodScale.inspectCell saved positive positive sphere_boundary_margin
              (fun point _ => sphere_margin point) refines inspection ready with
          | .covered result =>
            let chart := result.chartOfCrossing crossing
            let anchor := chart.val
            let tag := anchor.patch.project anchor.point
            let graphPoint := anchor.patch.pointApproximation tag
              (anchor.patch.project_inside (chart.property.contains anchor.inside_cell))
            let originalPoint := graphPoint.inBox anchor.box_refines
            match Graph.Patch.inspect equation anchor.box anchor.normal with
            | .certified _ _ =>
              decide (anchor.normal = 2 ∧ equation.eval anchor.point ≠ 0 ∧
                ratAbs (equation.eval anchor.point) ≤ request.residualBudget ∧ 0 < depth ∧
                (∀ axis, widthAt depth axis ≤ request.radius) ∧ request.radius < widthAt (depth - 1) 0 ∧
                anchor.depth < request.transverseDepth ∧ 0 < result.refinementClearance ∧
                (∀ axis, originalPoint.sample 3 axis = graphPoint.sample 3 axis) ∧
                originalPoint.residual 3 = graphPoint.residual 3 ∧
                if wide then request.radius < (cell.axis 0).width
                else (∀ axis, (cell.axis axis).width ≤ request.radius))
            | _ => false
          | .tooWide .. => false
        else false
      else false
    | _ => false
  else false

#guard coversMixedSphereCell false
#guard coversMixedSphereCell true

/-- A single shared rational perturbation clears original sphere vertices and retains the fixed outer face. -/
private def perturbsVertexBank : Bool :=
  let first : Fin 3 → Rational := fun axis => if axis = 0 then 1 else 0
  let last : Fin 3 → Rational := fun axis => if axis = 2 then 1 else 0
  let edge : Fin 3 → Rational := fun axis => if axis = 0 then -(9 / 8) else 0
  let points := [first, last, edge]
  let boundary := BoundaryInspection.inspect equation (BoundaryPartition.bisect domain [])
  match boundary.verify with
  | .inconclusive .. => false
  | .certified ready =>
    if inside : ∀ (index : Fin points.length) (axis : Fin 3),
        (domain.axis axis).lower ≤ points.get index axis ∧ points.get index axis ≤ (domain.axis axis).upper then
      let retained := GridPerturbation.select boundary ready points (fun entry member => by
        obtain ⟨index, same⟩ := List.mem_iff_get.mp member
        exact same ▸ inside index) (1 / 2) (by decide +kernel)
      let shifted := GridPerturbation.point domain equation retained.val
      decide (equation.eval first = 0 ∧ equation.eval last = 0 ∧
        equation.eval (shifted first) ≠ 0 ∧ equation.eval (shifted last) ≠ 0 ∧
        shifted edge 0 = edge 0 ∧ edge 1 < shifted edge 1 ∧ equation.eval (shifted edge) ≠ 0 ∧
        (shifted first 0) < 9 / 8 ∧ (shifted last 2) < 9 / 8)
    else false

#guard perturbsVertexBank

/-- Perturb a sphere grid with an exact interior zero shared by its original axis cuts. -/
private def movesStoredSphereGrid : Bool :=
  let vertical : Box.Cut domain := ⟨0, 1, by decide +kernel, by decide +kernel⟩
  let source := Box.Partition.split vertical (Box.Partition.bisect [1, 2] vertical.below)
    (Box.Partition.bisect [1, 2] vertical.above)
  let boundary := BoundaryInspection.inspect equation (BoundaryPartition.bisect domain [])
  match boundary.verify with
  | .inconclusive .. => false
  | .certified ready =>
    let retained := GridPerturbation.perturbPartition boundary ready source (1 / 2) (by decide +kernel)
    let target := retained.moved.partition
    match target with
    | .split moved (.split left _ _) (.split right _ _) =>
      let hasZero (partition : domain.Partition) :=
        (List.ofFn fun leaf : Fin partition.leaves.length => leaf).any fun leaf =>
          (List.ofFn fun index : Fin 6 => index).any fun index =>
            (List.ofFn fun slot : Fin 4 => slot).any fun slot =>
              decide (spatialEval equation ((partition.leaves.get leaf).tetrahedronVertices index slot) = 0)
      hasZero source && !(hasZero target) &&
        decide (target.leaves.length = 8 ∧ retained.original.proposal.count = 27 ∧
          retained.ambient.proposal.count = 27 ∧ 0 < retained.vertexMargin ∧
          (∀ index : Fin retained.ambient.proposal.count,
            retained.vertexMargin ≤ Fraction.abs (retained.samples.values.get index)) ∧
          moved.direction = 0 ∧ 1 < moved.value ∧ moved.value < 9 / 8 ∧
          left.direction = 1 ∧ right.direction = 1 ∧ 0 < left.value ∧ left.value = right.value)
    | _ => false

#guard movesStoredSphereGrid

/-- The generated geometry route clears an exact grid zero on a small translated sphere. -/
private def preparesMovedSphereReadings : Bool :=
  let box : Box := ⟨fun _ => ⟨-1, 1, by decide +kernel⟩⟩
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := (Sparse.atom 2).sub (Sparse.constant (1 / 16))
  let equation := (((x.mul x).add (y.mul y)).add (z.mul z)).sub (Sparse.constant (1 / 256))
  let original := SectionInput.atDepth box 1
  match original.prepare equation, SectionInput.prepareGeometry box equation 1 with
  | .unresolvedSection before old _, .sections _ _ grid (.unresolvedSection after moved _) =>
    match (before.get old).get 0, (after.get moved).get 0 with
    | .gridZero oldReadings vertex _, .mixed newReadings _ =>
      decide (old.val = 0 ∧ moved.val = 0 ∧ oldReadings.value vertex = 0 ∧
        grid.moved.partition.leaves.length = 8 ∧ grid.ambient.proposal.count = 27 ∧
        0 < grid.vertexMargin ∧ (∀ slot, newReadings.value slot ≠ 0))
    | _, _ => false
  | _, _ => false

#guard preparesMovedSphereReadings

/-- Geometry-only preparation keeps both a successful section and a failed original boundary index. -/
private def preparesGeneratedBoundary : Bool :=
  match SectionInput.prepareGeometry domain (Sparse.constant 1) 0,
      SectionInput.prepareGeometry domain (Sparse.atom 0) 0 with
  | .sections _ _ grid (.prepared result), .boundary _ axis upper index _ =>
    decide (grid.ambient.proposal.count = 8 ∧ result.flat.faceCount = 0 ∧
      result.clearance.margin = 1 ∧ axis = 1 ∧ upper = false ∧ index.val = 0)
  | _, _ => false

#guard preparesGeneratedBoundary

/-- The extended request compares the original empty signed reading using its retained graph coverage. -/
private def readsEmptyGraphCoverage : Bool :=
  let request := Purelib.Approximation.Gaussian.Observation.Request.ofPositive 1 (by decide +kernel)
  let budget := { SectionInput.CurvatureBudget.default with geometryDepth := 0 }
  match SectionInput.readGraphPullbackRequested domain (Sparse.constant 1) request budget with
  | ⟨saved, coverage, pullback⟩ =>
    match saved.progress, coverage, pullback with
    | .reading chosen _ reading _ _ (.paid ..) _, .covered scale charts, comparison =>
      match Graph.Patch.NeighborhoodScale.PartitionBuffer.inspect charts with
      | .ready buffer =>
        decide (buffer.gap = 1 ∧ reading.mesh.euler = 0 ∧ chosen.2.flat.faceCount = 0 ∧
          chosen.1.partition.leaves.length = 1 ∧ scale.radius < (domain.axis 0).width ∧
          reading.value = 0 ∧ comparison.value = 0 ∧ comparison.allowance = 0)
      | .touches .. => false
    | _, _, _ => false

#guard readsEmptyGraphCoverage

/-- The extended request preserves the original unresolved face index at boundary refusal. -/
private def stopsGraphCoverageAtBoundary : Bool :=
  let request := Purelib.Approximation.Gaussian.Observation.Request.ofPositive 1 (by decide +kernel)
  let budget := { SectionInput.CurvatureBudget.default with geometryDepth := 0 }
  match SectionInput.readGraphPullbackRequested domain (Sparse.atom 0) request budget with
  | ⟨saved, coverage, pullback⟩ =>
    match saved.progress, coverage, pullback with
    | .geometryStopped _, .unit, .unit =>
      match saved.geometry with
      | .boundary _ axis upper leaf _ => decide (axis = 1 ∧ upper = false ∧ leaf.val = 0)
      | _ => false
    | _, _, _ => false

#guard stopsGraphCoverageAtBoundary

/-- One depth from the original cell bank pays both sphere motions at the same rational request. -/
private def checksUniformMotion (saved : SectionInput.Prepared ShellMesh.input equation)
    (affineSeed : Fin 3 → Rational) (affineInside : ShellMesh.domain.Contains affineSeed) : Bool :=
  let originalRoot (axis : Fin 3) : Rational := if axis = 0 then 3 / 5 else if axis = 1 then 4 / 5 else 0
  letI : Decidable (ShellMesh.domain.Contains originalRoot) :=
    @Nat.decidableForallFin 3 _ (fun axis => inferInstanceAs (Decidable
      ((ShellMesh.domain.axis axis).lower ≤ originalRoot axis ∧
        originalRoot axis ≤ (ShellMesh.domain.axis axis).upper)))
  if rootInside : ShellMesh.domain.Contains originalRoot then
    let origin := locate ShellMesh.input.partition saved.proper affineSeed affineInside
    if zero : saved.sections.affineValue origin = 0 then
      let modulus := saved.sections.motionModulus
      let radius : Rational := 1 / 64
      let depth := modulus.depth radius
      let named := modulus.moveZero saved.sectionsReady saved.proper affineSeed affineInside zero
      let later := saved.sections.movePoint saved.sectionsReady saved.proper affineSeed affineInside (depth + 4)
      let earlierBack := saved.sections.unmovePoint saved.sectionsReady saved.proper originalRoot rootInside depth
      let laterBack := saved.sections.unmovePoint saved.sectionsReady saved.proper originalRoot rootInside (depth + 4)
      let back := locate ShellMesh.input.partition saved.proper earlierBack.val earlierBack.property
      decide (0 < depth ∧ equation.eval originalRoot = 0 ∧
        named.residual depth = equation.eval (named.sample depth) ∧ ratAbs (named.residual depth) < radius ∧
        ratAbs (saved.sections.affineValue back) < radius ∧
        (∀ axis : Fin 3, ratAbs (later.val axis - named.sample depth axis) ≤ radius) ∧
        (∀ axis : Fin 3, ratAbs (laterBack.val axis - earlierBack.val axis) ≤ radius))
    else false
  else false

/-- The original incident shell tetrahedra agree in both directions of the finite motion. -/
private def checksSeamMotion : Bool :=
  let seed (axis : Fin 3) : Rational := if axis = 0 then 4 / 7 else -(33 / 70)
  letI : Decidable (ShellMesh.domain.Contains seed) :=
    @Nat.decidableForallFin 3 _ (fun axis =>
      inferInstanceAs (Decidable ((ShellMesh.domain.axis axis).lower ≤ seed axis ∧
        seed axis ≤ (ShellMesh.domain.axis axis).upper)))
  match ShellMesh.prepare with
  | .prepared saved =>
    if inside : ShellMesh.domain.Contains seed then
      let point := locate ShellMesh.input.partition saved.proper seed inside
      let child := ShellMesh.input.partition.leaves.get point.1
      let proper := ShellMesh.input.partition.leaf_proper saved.proper (List.getElem_mem point.1.isLt)
      if supported : (∀ vertex : Fin 4, 0 ≤ child.tetrahedronWeights 0 seed vertex) ∧
          (∀ vertex : Fin 4, 0 ≤ child.tetrahedronWeights 5 seed vertex) then
        let left : Location ShellMesh.input.partition seed :=
          ⟨point.1, child.locateTetrahedronAt proper 0 seed supported.1⟩
        let right : Location ShellMesh.input.partition seed :=
          ⟨point.1, child.locateTetrahedronAt proper 5 seed supported.2⟩
        let before := (saved.sections.get point.1).get 0
        let coarse := saved.sections.moveLocation saved.sectionsReady left 8
        let fine := saved.sections.moveLocation saved.sectionsReady right 14
        let fineLeft := saved.sections.moveLocation saved.sectionsReady left 14
        let chosen := saved.sections.movePoint saved.sectionsReady saved.proper seed inside 14
        let leftImage := saved.sections.moveLocated saved.sectionsReady left 14
        let rightImage := saved.sections.moveLocated saved.sectionsReady right 14
        let leftBack := saved.sections.unmoveLocation saved.sectionsReady leftImage 14
        let rightBack := saved.sections.unmoveLocation saved.sectionsReady rightImage 14
        let chosenBack := saved.sections.unmovePoint saved.sectionsReady saved.proper chosen.val chosen.property 14
        let inverse := saved.sections.unmovePoint saved.sectionsReady saved.proper seed inside 14
        let inverseBack := saved.sections.movePoint saved.sectionsReady saved.proper inverse.val inverse.property 14
        decide (left.2.barycentric.affine before.readings.value = 0 ∧ equation.eval seed < 0 ∧
          seed 0 < coarse 0 ∧ leftImage.1 = point.1 ∧ rightImage.1 = point.1 ∧
          leftImage.2.index = 0 ∧ rightImage.2.index = 5 ∧
          (∀ axis : Fin 3, fine axis = fineLeft axis ∧ chosen.val axis = fine axis) ∧
          (∀ axis : Fin 3, leftBack axis = seed axis ∧ rightBack axis = seed axis ∧
            chosenBack.val axis = seed axis ∧ inverseBack.val axis = seed axis) ∧
          (∀ axis : Fin 3, ratAbs (fine axis - coarse axis) ≤ (1 / 2 : Rational) ^ 8 *
            (child.axis axis).width) ∧ ratAbs (equation.eval fine) < 1 / 1000) && checksUniformMotion saved seed inside
      else false
    else false
  | _ => false

#guard checksSeamMotion

end TestPurelib.Geometry.ImplicitSphereRegularity
