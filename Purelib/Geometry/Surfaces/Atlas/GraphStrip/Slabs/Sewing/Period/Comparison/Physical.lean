module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Tactic.Ring

/-! # Compare two original sewn measurements through the same physical curvature sample -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- Read the original selected metric's Gaussian density in physical coordinates and raw period units. -/
@[expose] public def physicalPeriodCurvature (metric : Field) (grid : QuarterPeriod.Quadrature) :
    Canonical → Rational :=
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  let curvature := Curvature.Expressions.ofConnection connection
  fun tag =>
    let point : Point Rational := ⟨tag.re, tag.im⟩
    curvature.gaussian.eval (environment point) * grid.density (metric.formAt point).determinant

/-- A single physical curvature observation uses the exact independently prescribed region mask. -/
public abbrev PhysicalPeriodObservation (metric : Field) (grid : QuarterPeriod.Quadrature)
    (inside : Point Rational → Prop) [∀ point, Decidable (inside point)] {box : Box} (mesh : Mesh box) :=
  Mesh.Observation mesh (fun tag => if inside ⟨tag.re, tag.im⟩ then physicalPeriodCurvature metric grid tag else 0)

/-- Read the common exact physical mesh with the selected metric and the same region mask. -/
public def observePhysicalPeriod (metric : Field) (grid : QuarterPeriod.Quadrature)
    (inside : Point Rational → Prop) [∀ point, Decidable (inside point)] {box : Box} (mesh : Mesh box) :
    PhysicalPeriodObservation metric grid inside mesh :=
  let density := physicalPeriodCurvature metric grid
  mesh.observe (fun tag => if inside ⟨tag.re, tag.im⟩ then density tag else 0)

namespace PeriodSamples

variable {firstBanks lastBanks firstVertices lastVertices : Nat}
  {firstStrips : Fin firstBanks → GraphStrip} {firstCuts : Fin firstBanks → List Rational}
  {firstPoints : Fin firstVertices → Point Rational} {first : Sewing firstStrips firstCuts firstPoints}
  {lastStrips : Fin lastBanks → GraphStrip} {lastCuts : Fin lastBanks → List Rational}
  {lastPoints : Fin lastVertices → Point Rational} {last : Sewing lastStrips lastCuts lastPoints}
  {firstIdentifications : first.Identifications} {firstPrepared : first.Preparation firstIdentifications}
  {lastIdentifications : last.Identifications} {lastPrepared : last.Preparation lastIdentifications}
  {inside : Point Rational → Prop} [∀ point, Decidable (inside point)]
  {firstRegion : Region firstPrepared inside} {lastRegion : Region lastPrepared inside}
  {metric : Field} {grid clock : QuarterPeriod.Quadrature} {firstDepth lastDepth : Nat}
  {box : Box} {mesh : Mesh box}

namespace PhysicalComparison

set_option genInjectivity false in
/-- Both original sewn period measurements retained alongside their exact indices. -/
public structure Originals (before : PeriodSamples firstRegion metric grid clock firstDepth)
    (after : PeriodSamples lastRegion metric grid clock lastDepth) where
  /-- The original first measurement with its actual chart and boundary tags. -/
  beforeSample : {actual : PeriodSamples firstRegion metric grid clock firstDepth // actual = before}
  /-- The original second measurement with its actual chart and boundary tags. -/
  afterSample : {actual : PeriodSamples lastRegion metric grid clock lastDepth // actual = after}

set_option genInjectivity false in
/-- The specification equalities retained by `Residuals`. -/
public structure ResidualsLaws (before : PeriodSamples firstRegion metric grid clock firstDepth)
    (after : PeriodSamples lastRegion metric grid clock lastDepth)
    (physical : PhysicalPeriodObservation metric grid inside mesh)
    (firstArea lastArea smooth corners : Rational) : Prop where
  /-- The first residual uses the exact original operands. -/
  firstArea_eq : firstArea = before.curvature - physical.total / grid.fullTurnDenominator
  /-- The second residual uses the exact original operands. -/
  lastArea_eq : lastArea = after.curvature - physical.total / grid.fullTurnDenominator
  /-- The smooth difference is read using the two original measurements. -/
  smooth_eq : smooth = before.geodesic - after.geodesic
  /-- The corner difference is read using the two original measurements. -/
  corners_eq : corners = before.corners - after.corners

set_option genInjectivity false in
/-- Exact signed area, smooth boundary and corner residuals against the shared physical observation. -/
public structure Residuals (before : PeriodSamples firstRegion metric grid clock firstDepth)
    (after : PeriodSamples lastRegion metric grid clock lastDepth)
    (physical : PhysicalPeriodObservation metric grid inside mesh) where
  /-- The first original chart measurement minus the common physical observation, in full turns. -/
  firstArea : Rational
  /-- The second original chart measurement minus the same common physical observation, in full turns. -/
  lastArea : Rational
  /-- The exact original signed smooth difference in full turns. -/
  smooth : Rational
  /-- The exact original signed corner difference in full turns. -/
  corners : Rational
  /-- The retained specification equalities for the signed comparison residuals. -/
  laws : ResidualsLaws before after physical firstArea lastArea smooth corners

namespace Residuals

/-- The first residual uses the exact original operands. -/
public theorem firstArea_eq {before : PeriodSamples firstRegion metric grid clock firstDepth}
    {after : PeriodSamples lastRegion metric grid clock lastDepth}
    {physical : PhysicalPeriodObservation metric grid inside mesh}
    (s : Residuals before after physical) :
    s.firstArea = before.curvature - physical.total / grid.fullTurnDenominator :=
  s.laws.firstArea_eq

/-- The second residual uses the exact original operands. -/
public theorem lastArea_eq {before : PeriodSamples firstRegion metric grid clock firstDepth}
    {after : PeriodSamples lastRegion metric grid clock lastDepth}
    {physical : PhysicalPeriodObservation metric grid inside mesh}
    (s : Residuals before after physical) :
    s.lastArea = after.curvature - physical.total / grid.fullTurnDenominator :=
  s.laws.lastArea_eq

/-- The smooth difference is read using the two original measurements. -/
public theorem smooth_eq {before : PeriodSamples firstRegion metric grid clock firstDepth}
    {after : PeriodSamples lastRegion metric grid clock lastDepth}
    {physical : PhysicalPeriodObservation metric grid inside mesh}
    (s : Residuals before after physical) :
    s.smooth = before.geodesic - after.geodesic :=
  s.laws.smooth_eq

/-- The corner difference is read using the two original measurements. -/
public theorem corners_eq {before : PeriodSamples firstRegion metric grid clock firstDepth}
    {after : PeriodSamples lastRegion metric grid clock lastDepth}
    {physical : PhysicalPeriodObservation metric grid inside mesh}
    (s : Residuals before after physical) :
    s.corners = before.corners - after.corners :=
  s.laws.corners_eq

end Residuals

end PhysicalComparison

set_option genInjectivity false in
/-- One common physical observation supplies the two original native curvature residuals.

The same selected metric, auxiliary period and independent physical region
index both original observations. The exact smooth and corner discrepancies
retain their respective original finite exterior readings, and the Euler
identity is independent of every measurement.
-/
public structure PhysicalComparison (before : PeriodSamples firstRegion metric grid clock firstDepth)
    (after : PeriodSamples lastRegion metric grid clock lastDepth) (mesh : Mesh box) where
  /-- Both original measurements with their actual chart and boundary tags. -/
  originals : PhysicalComparison.Originals before after
  /-- The original common physical curvature cache and its exact region mask. -/
  physical : PhysicalPeriodObservation metric grid inside mesh
  /-- The common physical mesh covers the whole independently prescribed region. -/
  enclosed : ∀ point, inside point → box.Contains ⟨point.x, point.y⟩
  /-- Exact signed area, smooth and corner residuals against the shared physical observation. -/
  residuals : PhysicalComparison.Residuals before after physical
  /-- The checked triangulations have the same independently established Euler count. -/
  euler_eq : first.triangulation.eulerCharacteristic = last.triangulation.eulerCharacteristic

namespace PhysicalComparison

variable {before : PeriodSamples firstRegion metric grid clock firstDepth}
  {after : PeriodSamples lastRegion metric grid clock lastDepth}

/-- The original first measurement with its actual chart and boundary tags. -/
public abbrev originalFirst (comparison : PhysicalComparison before after mesh) :
    {actual : PeriodSamples firstRegion metric grid clock firstDepth // actual = before} :=
  comparison.originals.beforeSample

/-- The original second measurement with its actual chart and boundary tags. -/
public abbrev originalLast (comparison : PhysicalComparison before after mesh) :
    {actual : PeriodSamples lastRegion metric grid clock lastDepth // actual = after} :=
  comparison.originals.afterSample

/-- The first original chart measurement minus the common physical observation, in full turns. -/
public abbrev firstArea (comparison : PhysicalComparison before after mesh) : Rational :=
  comparison.residuals.firstArea

/-- The first residual uses the exact original operands. -/
public theorem firstArea_eq (comparison : PhysicalComparison before after mesh) :
    comparison.firstArea = before.curvature - comparison.physical.total / grid.fullTurnDenominator :=
  comparison.residuals.firstArea_eq

/-- The second original chart measurement minus the same common physical observation, in full turns. -/
public abbrev lastArea (comparison : PhysicalComparison before after mesh) : Rational :=
  comparison.residuals.lastArea

/-- The second residual uses the exact original operands. -/
public theorem lastArea_eq (comparison : PhysicalComparison before after mesh) :
    comparison.lastArea = after.curvature - comparison.physical.total / grid.fullTurnDenominator :=
  comparison.residuals.lastArea_eq

/-- The exact original signed smooth difference in full turns. -/
public abbrev smooth (comparison : PhysicalComparison before after mesh) : Rational :=
  comparison.residuals.smooth

/-- The smooth difference is read using the two original measurements. -/
public theorem smooth_eq (comparison : PhysicalComparison before after mesh) :
    comparison.smooth = before.geodesic - after.geodesic :=
  comparison.residuals.smooth_eq

/-- The exact original signed corner difference in full turns. -/
public abbrev corners (comparison : PhysicalComparison before after mesh) : Rational :=
  comparison.residuals.corners

/-- The corner difference is read using the two original measurements. -/
public theorem corners_eq (comparison : PhysicalComparison before after mesh) :
    comparison.corners = before.corners - after.corners :=
  comparison.residuals.corners_eq

/-- Each original component is checked against its part of the same positive squared request. -/
@[expose] public def Paid (comparison : PhysicalComparison before after mesh) (request : Observation.Request) : Prop :=
  comparison.firstArea ^ 2 < request.targetSq / 4 ∧ comparison.lastArea ^ 2 < request.targetSq / 4 ∧
    comparison.smooth ^ 2 < request.targetSq ∧ comparison.corners ^ 2 < request.targetSq

/-- Compare each retained exact residual with its allotted squared allowance. -/
private instance paidDecidable (comparison : PhysicalComparison before after mesh) (request : Observation.Request) :
    Decidable (comparison.Paid request) := by
  unfold Paid
  infer_instance

/-- The labels of the original residuals tested by the finite comparison. -/
public inductive Residual where
  /-- The first native curvature measurement against the shared physical observation. -/
  | firstArea
  /-- The second native curvature measurement against the shared physical observation. -/
  | lastArea
  /-- The directed smooth difference. -/
  | smooth
  /-- The fixed-vertex corner difference. -/
  | corners

/-- The selected obligation reads the original exact signed residual. -/
public def Residual.value (comparison : PhysicalComparison before after mesh) : Residual → Rational
  | .firstArea => comparison.firstArea
  | .lastArea => comparison.lastArea
  | .smooth => comparison.smooth
  | .corners => comparison.corners

/-- Each native area gap pays a quarter of the squared tolerance for their combined comparison. -/
public def Residual.allowance (request : Observation.Request) : Residual → Rational
  | .firstArea | .lastArea => request.targetSq / 4
  | .smooth | .corners => request.targetSq

/-- Every unresolved component is available from the retained exact residuals. -/
public def unresolved (comparison : PhysicalComparison before after mesh) (request : Observation.Request) :
    List Residual :=
  [.firstArea, .lastArea, .smooth, .corners].filter fun item =>
    decide (Residual.allowance request item ≤ Residual.value comparison item ^ 2)

/-- The unresolved inventory contains each and only each unpaid original component. -/
public theorem unresolved_iff (comparison : PhysicalComparison before after mesh)
    (request : Observation.Request) (item : Residual) :
    item ∈ comparison.unresolved request ↔ Residual.allowance request item ≤ Residual.value comparison item ^ 2 := by
  have complete : item ∈ ([.firstArea, .lastArea, .smooth, .corners] : List Residual) := by
    cases item with
    | firstArea => exact .head _
    | lastArea => exact .tail _ (.head _)
    | smooth => exact .tail _ (.tail _ (.head _))
    | corners => exact .tail _ (.tail _ (.tail _ (.head _)))
  unfold unresolved
  exact ⟨fun member => of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp member).2,
    fun unpaid => Purelib.Data.List.Filter.mem_filter.mpr ⟨complete, decide_eq_true unpaid⟩⟩

/-- The exact original three signed measurements agree to the checked squared request. -/
public theorem accuracy (comparison : PhysicalComparison before after mesh) (request : Observation.Request)
    (paid : comparison.Paid request) :
    (before.curvature - after.curvature) ^ 2 < request.targetSq ∧
      (before.geodesic - after.geodesic) ^ 2 < request.targetSq ∧
      (before.corners - after.corners) ^ 2 < request.targetSq := by
  have area : before.curvature - after.curvature = comparison.firstArea - comparison.lastArea := by
    rw [comparison.firstArea_eq, comparison.lastArea_eq]
    ring1
  have square : (comparison.firstArea - comparison.lastArea) ^ 2 ≤
      2 * (comparison.firstArea ^ 2 + comparison.lastArea ^ 2) := by
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [show 2 * (comparison.firstArea ^ 2 + comparison.lastArea ^ 2) -
      (comparison.firstArea - comparison.lastArea) ^ 2 = (comparison.firstArea + comparison.lastArea) ^ 2 by ring1]
    exact Arithmetic.sq_nonneg_direct _
  have target : 2 * (request.targetSq / 4 + request.targetSq / 4) = request.targetSq := by
    calc
      _ = (request.targetSq / 4) * 4 := by ring1
      _ = _ := Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide +kernel)
  have areas := (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 2)
    (Arithmetic.add_lt_add_direct paid.1 paid.2.1)).trans_eq target
  rw [area, ← comparison.smooth_eq, ← comparison.corners_eq]
  exact ⟨square.trans_lt areas, paid.2.2⟩

end PhysicalComparison

set_option genInjectivity false in
/-- The exact original measurements pay the comparison, or report the unresolved numerical obligations.

Both outcomes retain the same common physical observation and both
original measurements at their supplied finite depths.
-/
public inductive ComparisonOutcome (before : PeriodSamples firstRegion metric grid clock firstDepth)
    (after : PeriodSamples lastRegion metric grid clock lastDepth) (mesh : Mesh box) (request : Observation.Request)
  /-- Each original residual pays its prescribed squared portion. -/
  | paid (comparison : PhysicalComparison before after mesh) (within : comparison.Paid request)
  /-- The retained exact residuals exhibit an unpaid portion at the attempted depths. -/
  | inconclusive (comparison : PhysicalComparison before after mesh) (outside : ¬ comparison.Paid request)

/-- Compare two original chart and exterior observations without resampling either one. -/
public def compareOnPhysical (before : PeriodSamples firstRegion metric grid clock firstDepth)
    (after : PeriodSamples lastRegion metric grid clock lastDepth)
    (physical : PhysicalPeriodObservation metric grid inside mesh)
    (enclosed : ∀ point, inside point → box.Contains ⟨point.x, point.y⟩)
    (euler : first.triangulation.eulerCharacteristic = last.triangulation.eulerCharacteristic)
    (request : Observation.Request) : ComparisonOutcome before after mesh request :=
  let reference := physical.total / grid.fullTurnDenominator
  let comparison : PhysicalComparison before after mesh :=
    ⟨⟨⟨before, rfl⟩, ⟨after, rfl⟩⟩, physical, enclosed,
      ⟨before.curvature - reference, after.curvature - reference,
        before.geodesic - after.geodesic, before.corners - after.corners,
        ⟨rfl, rfl, rfl, rfl⟩⟩, euler⟩
  if affordable : comparison.Paid request then .paid comparison affordable else .inconclusive comparison affordable

end PeriodSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
