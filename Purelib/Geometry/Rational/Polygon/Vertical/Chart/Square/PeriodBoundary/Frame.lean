module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Coframe
public import Purelib.Geometry.Plane.Metric.Turning.Period.Corner
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Period
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
public import Purelib.Topology.Chain.PathBoundary.Cycle
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Tactic.Ring

/-! # The original calibrated side and corner directions meet in the polygon exterior word -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareBoundaryJets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity_readings)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Geometry.Triangles.Crossing
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Chain
open PathBoundary (PathEndpoints)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}
variable {surface : triangles.Surface} {metric : Field} {partials : Field.Expressions metric}

/-- The same retained original side has the calibrated first-axis frame of its physical jets. -/
private theorem sideValue {side : SquareSide triangles} (jets : side.Jets surface)
    (admission : metric.Admission (surface.squareImage side.1))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let form := metric.formAt (Chain.point (jets.curve.point time))
    (jets.coframe metric grid).direction.position 1 time =
      form.calibratedDirection grid ⟨1, 0⟩ (Chain.point (jets.first.tangent time)) := by
  have original := (jets.coframe metric grid).calibratedPosition connection grid time
    (jets.tangentDefined time low high) (side.positionMap_defined surface time low high)
    (jets.admitted admission time low high)
  have tangent : jets.tangentSource.chartPoint time = Chain.point (jets.first.tangent time) :=
    congrArg Chain.point (jets.first.tangentCurve_point time)
  rw [side.positionMap_eval surface jets time low high, tangent] at original
  exact original

/-- The exact period coframes of the two half-sides meet at the original artificial midpoint. -/
theorem midpointFrame_join (jets : SquareBoundaryJets surface)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    ((jets.first.get slot).coframe metric grid).direction.position 1 1 =
      ((jets.last.get slot).coframe metric grid).direction.position 1 0 := by
  have first := sideValue (jets.first.get slot) (admission _) connection grid 1 (by decide +kernel) (by decide +kernel)
  have last := sideValue (jets.last.get slot) (admission _) connection grid 0 (by decide +kernel) (by decide +kernel)
  have same := jets.midpointJets_eq slot
  dsimp only at first last
  rw [first, last, same.1, same.2]

/-- The exact affine corner begins at the original incoming half-side's terminal calibrated ray. -/
theorem cornerFrame_start (jets : SquareBoundaryJets surface)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    let form := metric.formAt (jets.cornerPoint slot)
    let corner := form.calibratedCornerSource grid (jets.incomingRay slot) (jets.outgoingRay slot)
    ((jets.last.get slot).coframe metric grid).direction.position 1 1 = corner.position 1 0 := by
  let form := metric.formAt (jets.cornerPoint slot)
  let incoming := jets.incomingRay slot
  let outgoing := jets.outgoingRay slot
  have corner := (form.calibratedCornerSource_jet grid incoming outgoing 0).1
  have first : Point.Affine.affineCombination (1 - 0) incoming 0 outgoing = incoming := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  rw [first] at corner
  exact (sideValue (jets.last.get slot) (admission _) connection grid 1 (by decide +kernel) (by decide +kernel)).trans
    corner.symm

/-- The exact affine corner ends at the original successor's first calibrated ray. -/
theorem cornerFrame_finish (jets : SquareBoundaryJets surface)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    let form := metric.formAt (jets.cornerPoint slot)
    let corner := form.calibratedCornerSource grid (jets.incomingRay slot) (jets.outgoingRay slot)
    let next := surface.boundary.traversal.forward slot
    corner.position 1 1 = ((jets.first.get next).coframe metric grid).direction.position 1 0 := by
  let form := metric.formAt (jets.cornerPoint slot)
  let incoming := jets.incomingRay slot
  let outgoing := jets.outgoingRay slot
  let next := surface.boundary.traversal.forward slot
  have shared : Chain.point ((jets.first.get next).curve.point 0) = jets.cornerPoint slot :=
    (jets.first.get next).point_start.trans
      ((surface.squareExterior_join slot).trans (jets.last.get slot).point_finish.symm)
  have corner := (form.calibratedCornerSource_jet grid incoming outgoing 1).1
  have last : Point.Affine.affineCombination (1 - 1) incoming 1 outgoing = outgoing := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  rw [last] at corner
  have source := sideValue (jets.first.get next) (admission _) connection grid 0 (by decide +kernel) (by decide +kernel)
  dsimp only at source
  rw [shared] at source
  exact corner.trans source.symm

/-- The actual original angular source family takes its original native metric and actual directed clocks. -/
@[expose] def calibratedSource (jets : SquareBoundaryJets surface) (metric : Field) (grid : Quadrature) :
    AnglePiece triangles → (curve : RationalCurve) × DirectionPreparation curve 0 1
  | .inl (slot, false) =>
    let image := (jets.first.get slot).coframe metric grid
    ⟨_, image.direction⟩
  | .inl (slot, true) =>
    let image := (jets.last.get slot).coframe metric grid
    ⟨_, image.direction⟩
  | .inr slot =>
    let form := metric.formAt (jets.cornerPoint slot)
    let corner := form.calibratedCornerSource grid (jets.incomingRay slot) (jets.outgoingRay slot)
    ⟨_, corner⟩

/-- The literal framed preparation is defined at every actual tag of its original directed clock. -/
theorem calibratedSource_defined (jets : SquareBoundaryJets surface)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (item : AnglePiece triangles) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    (jets.calibratedSource metric grid item).1.denominatorAt time ≠ 0 := by
  have sideDefined {side : SquareSide triangles} (original : side.Jets surface) :
      (original.coframe metric grid).action.2.1.curve.denominatorAt time ≠ 0 := by
    let point := (side.positionMap surface).eval ⟨time, 0⟩
    have admitted := original.admitted (admission side.1) time low high
    have density := (calibratedDensity_readings connection grid (grid.read 1) point admitted 0).1
    exact ((original.coframe metric grid).point_of_domains time
      (original.tangentDefined time low high) (side.positionMap_defined surface time low high) admitted density).1
  cases item with
  | inl sides =>
      obtain ⟨slot, final⟩ := sides
      cases final
      · exact sideDefined (jets.first.get slot)
      · exact sideDefined (jets.last.get slot)
  | inr slot =>
      change (Line.segment _ _).denominatorAt time ≠ 0
      exact Line.segment_defined _ _ _

/-- Equal original calibrated endpoints identify the retained original scan directions. -/
private theorem scan_join {first last : RationalCurve}
    (source : DirectionPreparation first 0 1) (target : DirectionPreparation last 0 1)
    (before : Comparison source.edge 1) (after : Comparison target.edge 1)
    (beforeDefined : first.denominatorAt 1 ≠ 0) (afterDefined : last.denominatorAt 0 ≠ 0)
    (same : source.position 1 1 = target.position 1 0) :
    before.traversal.terminal.direction = after.traversal.initial.direction := by
  have terminal := (comparison_unit source before).2
  have initial := (comparison_unit target after).1
  have original : first.point before.interval.upper = last.point after.interval.lower := by
    rw [terminal, initial]
    exact Purelib.Data.Gaussian.Basic.ext
      (congrArg (fun direction : Pair Rational 1 => direction.re) same)
      (congrArg (fun direction : Pair Rational 1 => direction.im) same)
  exact source.sample_direction_eq_of_point_eq target 1 _ _ before.traversal.terminal after.traversal.initial
    (terminal.symm ▸ beforeDefined) (initial.symm ▸ afterDefined) original

/-- Every actual calibrated polygon component is a closed path of its retained original source directions. -/
theorem calibratedComponent_path (jets : SquareBoundaryJets surface)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (scans : ∀ piece, Comparison (jets.calibratedSource metric grid piece).2.edge 1)
    (component : Component surface.boundary.traversal) :
    PathEndpoints (fun piece => (scans piece).traversal.initial.direction)
      (fun piece => (scans piece).traversal.terminal.direction)
      (componentWord surface component)
      (scans (.inl (component.start, false))).traversal.initial.direction
      (scans (.inl (component.start, false))).traversal.initial.direction := by
  let first := fun piece => (scans piece).traversal.initial.direction
  let last := fun piece => (scans piece).traversal.terminal.direction
  let expand := fun slot => ([.inl (slot, false), .inl (slot, true), .inr slot] : List (AnglePiece triangles))
  let next := surface.boundary.traversal.forward
  let direction := fun slot => first (.inl (slot, false))
  have joined (a b : AnglePiece triangles)
      (same : (jets.calibratedSource metric grid a).2.position 1 1 =
        (jets.calibratedSource metric grid b).2.position 1 0) : last a = first b :=
    scan_join _ _ (scans a) (scans b)
      (jets.calibratedSource_defined admission connection grid a 1 (by decide +kernel) (by decide +kernel))
      (jets.calibratedSource_defined admission connection grid b 0 (by decide +kernel) (by decide +kernel)) same
  apply (PathBoundary.componentPath component).flatMap direction expand
  intro slot
  have within := joined (.inl (slot, false)) (.inl (slot, true))
    (jets.midpointFrame_join admission connection grid slot)
  have into := joined (.inl (slot, true)) (.inr slot) (jets.cornerFrame_start admission connection grid slot)
  have out := joined (.inr slot) (.inl (next slot, false)) (jets.cornerFrame_finish admission connection grid slot)
  have joint : PathEndpoints first last [.inr slot] (first (.inr slot)) (direction (next slot)) :=
    .cons ((PathEndpoints.nil _).castStart out.symm)
  have half : PathEndpoints first last [.inl (slot, true), .inr slot] (first (.inl (slot, true)))
      (direction (next slot)) :=
    .cons (joint.castStart into.symm)
  exact .cons (half.castStart within.symm)

/-- A calibrated polygon component's actual signed lift is its original retained crossing count. -/
theorem calibratedComponent_lift (jets : SquareBoundaryJets surface)
    (admission : ∀ cell, metric.Admission (surface.squareImage cell))
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (scans : ∀ piece, Comparison (jets.calibratedSource metric grid piece).2.edge 1)
    (component : Component surface.boundary.traversal) :
    let word := componentWord surface component
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun item => (scans item).traversal.turn) word =
      Lifted.integerTurns positive ((word.map fun item => (scans item).traversal.crossings).foldl Int.add 0) :=
  Comparison.sum_turns_of_endpoints scans (by decide +kernel) _
    (jets.calibratedComponent_path admission connection grid scans component).closed_endpointPerm

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareBoundaryJets

end
