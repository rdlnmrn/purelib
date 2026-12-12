module
import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Examples.Geometry.Sphere.ParallelHolonomy
public import Purelib.Examples.Geometry.Sphere.FrameSources.Transport
import Purelib.RationalFunctions.Curve.Turning.RationalMapProduct
import Purelib.RationalFunctions.Curve.Product
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Chart
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Chart
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Output
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Units
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Parameter
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Parameter
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps

/-! # The original spherical sector's parallel field in both stereographic charts -/

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

namespace Purelib.Examples.Geometry.Sphere.ParallelHolonomy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform transform_mul transform_identity)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Examples.Geometry.Sphere
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Circle (reverseQuarter)
open Purelib.Approximation.Gaussian
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Chart

/-- The original sector fields use chart vector one at the initial center. -/
public def fields := Sector.Transport.prepare boundaries 0 1

/-- Twice the ambient latitude direction is the original outward field at the equator. -/
public def latitude : Vector3 Rational := ⟨0, 0, 2⟩

/-- The outward terminal ambient direction is tangent at the equatorial entry point. -/
private theorem latitude_tangent :
    Tangent.Contains (position (Equator.TransportWinding.basePoint boundaries)) latitude := by
  have unit := boundaries.arc_radius 0 0
  rewrite [Equator.TransportWinding.basePoint, position_on_circle _ unit]
  change (boundaries.point 0 1 0).x * 0 + (boundaries.point 0 1 0).y * 0 + 0 * 2 = 0
  ring1

/-- The original latitude vector has a nonzero vertical component. -/
private theorem latitude_nonzero : latitude ≠ Vector3.zero := by
  decide

/-- The ambient latitude vector reads the same two coefficients at each equatorial frame. -/
private theorem latitude_coordinates (point : Point Rational) :
    Equator.coordinates point latitude = ⟨0, 2⟩ := by
  apply Point.ext
  · change -point.y * 0 + point.x * 0 = 0
    ring1
  · rfl

/-- The actual ambient transport curve is the exact retained middle sector field. -/
private theorem middle_original :
    Equator.TransportWinding.fieldCurve boundaries latitude 0 = fields.curves.get 1 := by
  rewrite [fields.zero_arc]
  unfold Equator.TransportWinding.fieldCurve Equator.transportCurve Equator.chartCurve
  have coefficients := Equator.coordinates_value (boundaries.point 0 1 0)
    (Equator.coordinates (Equator.TransportWinding.basePoint boundaries) latitude) (boundaries.arc_radius 0 0)
  change Equator.coordinates (boundaries.point 0 1 0)
    (Equator.TransportWinding.startVector boundaries latitude 0) = _ at coefficients
  change (boundaries.curve 0 1).scale
    ⟨(Equator.coordinates (boundaries.point 0 1 0)
      (Equator.TransportWinding.startVector boundaries latitude 0)).y,
      (Equator.coordinates (boundaries.point 0 1 0)
        (Equator.TransportWinding.startVector boundaries latitude 0)).x⟩ = _
  rewrite [coefficients, latitude_coordinates]
  rfl

/-- The independent field scans use the original equator source and clearance. -/
private def primaryScans :=
  Equator.TransportWinding.comparisons boundaries preparations latitude latitude_tangent latitude_nonzero

/-- The actual preparation of the original transported equatorial field. -/
private abbrev primaryMiddle := (Equator.TransportWinding.preparations boundaries latitude).get 0
/-- The original transported equator field’s independently computed scan. -/
private abbrev primaryScan := primaryScans.get 0
/-- The original independently scanned frame phase on the equator. -/
private abbrev phaseScan := QuotientTrace.quotientComparisons.get 0
/-- The same anchored phase used by the sphere's paid equator correction. -/
public abbrev phaseBranch := (QuotientTrace.anchoredPhaseWalk.get 0).2

/-- Apply the original chart phase to the same saved middle field. -/
public def oppositeCurve := (QuotientTrace.traces.get 0).output.outputCurve.mul (fields.curves.get 1)

/-- The prepared phase product is exactly the original opposite-field construction. -/
private theorem opposite_original : oppositeCurve = QuotientTrace.oppositeField latitude 0 := by
  unfold oppositeCurve QuotientTrace.oppositeField
  rw [middle_original]

/-- The exact opposite-chart field prepares the phase product with the retained sector field. -/
public def opposite := (Prepared.ofCurve oppositeCurve 0 1).cast opposite_original

/-- The independently scanned opposite chart's field retains the actual source and phase clearances. -/
public def oppositeScan := QuotientTrace.oppositeScan latitude primaryScans 0 opposite

/-- The opposite chart uses the same transported physical vector under the actual transition Jacobian. -/
public theorem opposite_vector (time : Rational) :
    Equator.chartPoint oppositeCurve time =
      transform (QuotientTrace.data 0 time).jacobian (Equator.chartPoint (fields.curves.get 1) time) := by
  exact (congrArg (fun curve => Equator.chartPoint curve time) opposite_original).trans
    ((QuotientTrace.oppositeField_jacobian latitude 0 time).trans
      (congrArg (fun curve => transform (QuotientTrace.data 0 time).jacobian (Equator.chartPoint curve time))
        middle_original))

/-- Both retained scans cover their common unit parameter interval. -/
private theorem same_interval {curve1 curve2 : Purelib.RationalFunctions.Curve.RationalCurve}
    (first : Prepared curve1 0 1) (last : Prepared curve2 0 1)
    (source : Comparison first.edge 1) (target : Comparison last.edge 1) :
    source.interval = target.interval :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(source.start_eq.trans first.edge_start).trans (target.start_eq.trans last.edge_start).symm,
      (source.stop_eq.trans first.edge_stop).trans (target.stop_eq.trans last.edge_stop).symm⟩

/-- The original transported arc has the same nonvanishing denominator as its base arc. -/
private theorem middle_defined (time : Rational) :
    (Equator.TransportWinding.fieldCurve boundaries latitude 0).denominatorAt time ≠ 0 := by
  change (Equator.transportCurve (boundaries.curve 0 1) 0
    (Equator.TransportWinding.startVector boundaries latitude 0)).denominator.eval _ ≠ 0
  rw [Equator.transportCurve_denominator]
  exact boundaries.defined 0 1 time

/-- The genuine phase curve has its original nonzero denominator. -/
private theorem phase_defined (time : Rational) :
    (QuotientTrace.traces.get 0).output.outputCurve.denominatorAt time ≠ 0 := by
  intro zero
  have positive := QuotientTrace.output_denominator_one_le 0 time
  rewrite [zero, (show (0 : Canonical).normSq = 0 by decide)] at positive
  exact (by decide : ¬ ((1 : Rational) ≤ 0)) positive

/-- The two original cleared arc tables differ by the actual positive factor two. -/
private theorem arc_scaled (time : Rational) :
    Path.value primaryMiddle.edge 1 time = Pair.scale 2 (Path.value (root 1).edge 1 time) := by
  have original := Equator.TransportWinding.fieldEdge_value boundaries latitude 0 (preparations.get 0) time
  have factor : Equator.TransportWinding.phase boundaries latitude = (⟨2, 0⟩ : Pair Rational 1) := by
    unfold Equator.TransportWinding.phase
    rewrite [latitude_coordinates]
    rfl
  rewrite [original, factor, arc_root_edge]
  let value := Path.value (preparations.get 0).edge 1 time
  change (⟨2, 0⟩ : Pair Rational 1) * value = Pair.scale 2 value
  apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im, Pair.scale] <;> ring1

/-- Positive scaling preserves both retained primary arc direction samples. -/
private theorem arc_directions :
    primaryScan.traversal.initial.direction = (scan 1).traversal.initial.direction ∧
      primaryScan.traversal.terminal.direction = (scan 1).traversal.terminal.direction :=
  (scan 1).directions_eq_of_positive_scale primaryScan (same_interval (root 1) primaryMiddle (scan 1) primaryScan)
    (fun _ => 2) (fun _ _ => by decide) (fun time _ => arc_scaled time)

/-- The actual native-field scan retains the primary arc’s complete lifted turn. -/
private theorem arc_turn : primaryScan.traversal.turn = (scan 1).traversal.turn :=
  (scan 1).turn_eq_of_positive_scale primaryScan (same_interval (root 1) primaryMiddle (scan 1) primaryScan)
    (fun _ => 2) (fun _ _ => by decide) (fun time _ => arc_scaled time)

/-- The actual product scan has the original frame action at both endpoints. -/
private theorem opposite_directions :
    oppositeScan.traversal.initial.direction = Direction.multiply phaseScan.traversal.positive
      phaseScan.traversal.initial.direction primaryScan.traversal.initial.direction ∧
    oppositeScan.traversal.terminal.direction = Direction.multiply phaseScan.traversal.positive
      phaseScan.traversal.terminal.direction primaryScan.traversal.terminal.direction :=
  let phase := (QuotientTrace.traces.get 0).output.outputPrepared
  Prepared.product_directions phase primaryMiddle opposite phaseScan primaryScan oppositeScan
    (same_interval primaryMiddle phase primaryScan phaseScan) (same_interval opposite phase oppositeScan phaseScan)
    (fun time _ => phase_defined time) (fun time _ => middle_defined time)

/-- Start the original outward field at the branch of its initial east ray. -/
public def outwardBranch :=
  Path.Branch.ofComparison (scan 0)
    (Lifted.positiveTurn (scan 0).traversal.positive (scan 0).traversal.initial.direction) rfl

/-- The primary-chart arc continues the original outward terminal lift. -/
private def primaryBranch :=
  Path.Branch.ofComparison (scan 1) outwardBranch.final
    (outwardBranch.terminal_eq.trans (scans_meet 0 1 rfl))

/-- Continue the saved incoming branch through the actual opposite-chart scan. -/
private def oppositeProduct :=
  Path.Branch.ofProduct phaseBranch primaryBranch oppositeScan
    (opposite_directions.1.trans
      (congrArg (Direction.multiply phaseScan.traversal.positive phaseScan.traversal.initial.direction)
        arc_directions.1))
    (by
      have original := QuotientTrace.oppositeScan_turn latitude primaryScans 0 opposite
      change oppositeScan.traversal.turn = _ at original
      exact original.trans (congrArg (Lifted.compose phaseScan.traversal.turn) arc_turn))

/-- The actual opposite chart scan is initialized with the original phase and outward terminal lift. -/
public def oppositeBranch :
    Path.Branch oppositeScan.traversal (Lifted.compose (QuotientTrace.anchoredPhaseWalk.get 0).1 outwardBranch.final) :=
  oppositeProduct.val

/-- Continue the original final radial scan through the actual inverse terminal phase. -/
private def returningProduct :=
  Path.Branch.continueInverseProduct phaseBranch primaryBranch oppositeProduct (scan 2) (scans_meet 1 2 rfl)

/-- The final original radial scan starts at the inverse chart image of the opposite arc's full terminal lift. -/
public def returningBranch :
    Path.Branch (scan 2).traversal (Lifted.compose phaseBranch.final.inverse oppositeBranch.final) :=
  returningProduct.val

/-- The original final radial branch continues the primary-chart equator lift. -/
private def primaryReturningBranch :=
  Path.Branch.ofComparison (scan 2) primaryBranch.final (primaryBranch.terminal_eq.trans (scans_meet 1 2 rfl))

/-- The original single-chart walk's full endpoint lift. -/
public def originalLift : Lifted 1 := primaryReturningBranch.final

/-- Returning to the original chart identifies the full lift including the original signed crossing count. -/
public theorem returning_original : returningBranch.final = originalLift :=
  returningProduct.property.trans primaryReturningBranch.final_eq.symm

/-- The opposite-chart base point is the actual overlap image of the original equator occurrence. -/
public def oppositePoint (time : Rational) : Point Rational :=
  (QuotientTrace.data 0 time).image

/-- The original nonlinear transition reads the opposite arc at its actual reversed parameter. -/
public theorem opposite_point (time : Rational) (lower : 0 ≤ time) :
    oppositePoint time = boundaries.point (Quadrant.reflected 0) 1 (reverseQuarter time) :=
  (QuotientTrace.data 0 time).image_eq.trans (boundaries.arc_transition 0 time lower)

/-- The opposite-chart middle base represents the same ambient equator point. -/
public theorem opposite_position (time : Rational) :
    Opposite.position (oppositePoint time) = position (boundaries.point 0 1 time) := by
  unfold oppositePoint
  rewrite [(QuotientTrace.data 0 time).image_eq]
  exact Transition.position_agreement _ (boundaries.arc_overlap 0 time)

/-- The two chart changes identify the same original radial base endpoints. -/
public theorem opposite_base_meetings :
    oppositePoint 0 = Transition.map.eval (boundaries.point 0 0 1) ∧
      Transition.map.eval (oppositePoint 1) = boundaries.point 0 2 0 := by
  have first := (QuotientTrace.data 0 0).image_eq
  have last := (QuotientTrace.data 0 1).image_eq
  exact ⟨first.trans (congrArg Transition.map.eval fields.meetings.1.1.symm),
    (congrArg Transition.map.eval last).trans
      ((Transition.map_involutive _ (boundaries.arc_overlap 0 1)).trans fields.meetings.2.1)⟩

/-- The opposite-chart equatorial velocity includes the original descending clock factor. -/
public theorem opposite_tangent (time : Rational) (lower : 0 ≤ time) :
    transform (QuotientTrace.data 0 time).jacobian
        ⟨((preparations.get 0).differential.tangent time).re,
          ((preparations.get 0).differential.tangent time).im⟩ =
      let target := (preparations.get (Quadrant.reflected 0)).differential.tangent
        (reverseQuarter time) * (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical)
      (⟨target.re, target.im⟩ : Point Rational) :=
  boundaries.arc_transition_tangent preparations 0 time (QuotientTrace.data 0 time) lower

/-- The same original first radial terminal vector enters the opposite chart. -/
public theorem opposite_initial :
    Equator.chartPoint oppositeCurve 0 =
      transform (QuotientTrace.data 0 0).jacobian (Equator.chartPoint (fields.curves.get 0) 1) := by
  exact (opposite_vector 0).trans (congrArg
    (fun value : Canonical => transform (QuotientTrace.data 0 0).jacobian ⟨value.re, value.im⟩)
    fields.meetings.1.2.symm)

/-- At the actual exit point the inverse chart differential recovers the original returning radial field. -/
public theorem opposite_terminal :
    let data := QuotientTrace.data 0 1
    let overlap := boundaries.arc_overlap 0 1
    let targetOverlap : Transition.Overlap data.image := data.image_eq.symm ▸ Transition.image_overlap _ overlap
    let back := Transition.differential data.image targetOverlap
    transform back.jacobian (Equator.chartPoint oppositeCurve 1) =
      Equator.chartPoint (fields.curves.get 2) 0 := by
  intro data overlap targetOverlap back
  have original := opposite_vector 1
  change Equator.chartPoint oppositeCurve 1 =
    transform data.jacobian (Equator.chartPoint (fields.curves.get 1) 1) at original
  rewrite [original, ← transform_mul, Transition.jacobian_cocycle data back overlap, transform_identity]
  exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) fields.meetings.2.2

/-- The filled sector's endpoint count reads the original chart entry, opposite scan and inverse exit in order. -/
private theorem count_chart_passage :
    let phase := (QuotientTrace.anchoredPhaseWalk.get 0).1
    let enterCount := phase.winding + Direction.carry phase.positive phase.direction outwardBranch.final.direction
    let leaveCount := phaseBranch.final.winding + Direction.carry phaseBranch.final.positive
      phaseBranch.final.direction primaryBranch.final.direction;
    -returningBranch.final.winding = -((scan 0).traversal.crossings +
      ((enterCount + oppositeScan.traversal.crossings - leaveCount) + (scan 2).traversal.crossings)) := by
  dsimp only
  have passage := Path.Branch.product_phase_crossings phaseBranch primaryBranch oppositeProduct
  rewrite [passage, returning_original, originalLift, primaryReturningBranch.winding_eq,
    primaryBranch.winding_eq, outwardBranch.winding_eq, scan_crossings 0, scan_crossings 1, scan_crossings 2]
  rfl

/-- The complete opposite-chart passage retains the original signed count. -/
public theorem count_original : -returningBranch.final.winding = ParallelHolonomy.count := by
  have passage := Path.Branch.product_phase_crossings phaseBranch primaryBranch oppositeProduct
  rewrite [count_chart_passage]
  rewrite [passage, scan_crossings 0, scan_crossings 1, scan_crossings 2, ParallelHolonomy.count_zero]
  rfl

/-- The original paired phase observation retains the same two anchors used by the chart changes. -/
public def phaseReading := QuotientTrace.pairedPhaseReading 0

/-- Compare the original covered area with the signed endpoint of the same walk through both charts.

The selected samples retain the original area, outer anchors and period.
The complete integer coefficient comes from the actual opposite-chart scan
and the two ends of the same retained transition phase.
-/
public def compare (epsilon : Rational) (positive : 0 < epsilon) (endpointStart : Nat) :
    (arrived : {lift : Lifted 1 // lift = returningBranch.final}) ×
    (reading : Reading) ×
      Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
        (Name.Sampling.approximation (endpointWithCount reading (-arrived.val.winding)).name)
        0 endpointStart (4 * epsilon) :=
  let arrived := returningBranch.final
  let compared := ParallelHolonomy.compare epsilon positive endpointStart
  have same : endpointWithCount compared.1 (-arrived.winding) = endpoint compared.1 := by
    change endpointWithCount compared.1 (-returningBranch.final.winding) = endpoint compared.1
    rw [count_original, endpoint_original]
  ⟨⟨arrived, rfl⟩, compared.1, same.symm ▸ compared.2⟩

/-- Compare the original covered area with the two-chart signed endpoint directly within `target`. -/
public def compareExact (target : Rational) (positive : 0 < target) (endpointStart : Nat) :
    (arrived : {lift : Lifted 1 // lift = returningBranch.final}) ×
    (reading : Reading) ×
      Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
        (Name.Sampling.approximation (endpointWithCount reading (-arrived.val.winding)).name)
        0 endpointStart target := by
  let compared := compare (target / 4) (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive) endpointStart
  have hFour : 4 * (target / 4) = target := by
    have hComm : 4 * (target / 4) = (target / 4) * 4 := by ring1
    rw [hComm]
    exact Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)
  exact ⟨compared.1, compared.2.1,
    ⟨compared.2.2.leftIndex, compared.2.2.rightIndex, compared.2.2.left_ge, compared.2.2.right_ge,
      fun left right => (compared.2.2.close left right).trans_eq hFour⟩⟩

section PaidPassage

open QuotientTrace.Sources.Radial.Realized
open QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Reference.Seams
open CutMaps.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic

/-- The phase enters at the actual stored equatorial anchor. -/
private abbrev enteringPhase := (QuotientTrace.anchoredPhaseWalk.get 0).1

/-- The actual native direction initially lies on the included positive ray. -/
private theorem native_initial : outwardBranch.final.direction = Direction.one :=
  primaryBranch.initial_eq.trans (Circle.parameter_initial_direction (root 1) (by decide) 1
    (fun time _ _ => Circle.circle_denominator_ne 1 time)
    (fun time _ _ => congrArg (fun value => (Circle.circle 1).point value) (by ring1)) (scan 1))

/-- At the original exit point the true frame phase reaches the included positive ray. -/
private theorem phase_terminal : phaseBranch.final.direction = Direction.one :=
  phaseBranch.terminal_eq.trans (Transition.FramePath.quotient_terminal_direction
    (preparations.get 0) (QuotientTrace.traces.get 0) phaseScan)

/-- Both times read the actual independent chart phase's zero count on this quarter. -/
private theorem phase_crossings : phaseBranch.final.winding - enteringPhase.winding = 0 := by
  have crosses : phaseScan.traversal.crossings = 0 :=
    Transition.FramePath.quotient_crossings (preparations.get 0) (QuotientTrace.traces.get 0) phaseScan
  have readback : phaseBranch.final.winding = enteringPhase.winding + 0 :=
    phaseBranch.winding_eq.trans (congrArg (enteringPhase.winding + ·) crosses)
  omega0

/-- At entry the actual image anchor is the phase applied to the native positive ray. -/
private theorem image_initial : (Lifted.compose enteringPhase outwardBranch.final).direction =
    enteringPhase.direction := by
  rw [Lifted.compose_direction, native_initial, Direction.multiply_one]

/-- At exit the included phase acts as the identity on the original native terminal anchor. -/
private theorem image_terminal : oppositeBranch.final.direction = primaryBranch.final.direction := by
  exact (congrArg Lifted.direction oppositeProduct.property).trans (by
    rw [Lifted.compose_direction, phase_terminal, Direction.one_multiply])

/-- The actual original product carries and phase scan determine the independently scanned image count. -/
private theorem image_crossings : oppositeScan.traversal.crossings = 0 := by
  have original := Path.Branch.product_phase_crossings phaseBranch primaryBranch oppositeProduct
  change (enteringPhase.winding + Direction.carry enteringPhase.positive enteringPhase.direction
      outwardBranch.final.direction) + oppositeScan.traversal.crossings -
    (phaseBranch.final.winding + Direction.carry phaseBranch.final.positive phaseBranch.final.direction
      primaryBranch.final.direction) = (scan 1).traversal.crossings at original
  rewrite [native_initial, phase_terminal, Direction.carry_one_right, Direction.carry_one_left,
    scan_crossings 1] at original
  have winding := phase_crossings
  omega0

/-- The source entry uses its retained paid canonical endpoint from the same sector row. -/
private def nativeFirst (reading : Reading) : Endpoint.Observation Canonical.canonical Canonical.canonicalFolds
    outwardBranch.final.direction :=
  ((reading.preparation.input.segments 1).endpoints.initial).cast primaryBranch.initial_eq.symm

/-- The source terminal uses the same retained independent native scan and paid anchor. -/
private def nativeLast (reading : Reading) : Endpoint.Observation Canonical.canonical Canonical.canonicalFolds
    primaryBranch.final.direction :=
  ((reading.preparation.input.segments 1).endpoints.terminal).cast primaryBranch.terminal_eq.symm

/-- The phase entry reuses the actual saved primary-to-opposite phase anchor. -/
private def phaseFirst : Endpoint.Observation Canonical.canonical Canonical.canonicalFolds enteringPhase.direction :=
  (Canonical.initials.get 0).cast phaseBranch.initial_eq.symm

/-- The phase exit reuses the actual saved terminal frame observation. -/
private def phaseLast : Endpoint.Observation Canonical.canonical Canonical.canonicalFolds phaseBranch.final.direction :=
  (Canonical.terminals.get 0).cast phaseBranch.terminal_eq.symm

/-- The image entry adopts the phase observation at that exact original product direction. -/
private def imageFirst :
    Endpoint.Observation Canonical.canonical Canonical.canonicalFolds
      (Lifted.compose enteringPhase outwardBranch.final).direction :=
  phaseFirst.cast image_initial.symm

/-- The image exit adopts the source observation at the actual original product direction. -/
private def imageLast (reading : Reading) : Endpoint.Observation Canonical.canonical Canonical.canonicalFolds
    oppositeProduct.val.final.direction :=
  (nativeLast reading).cast image_terminal.symm

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (diamondSide)
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The native entry preserves both actual folds under its original index transports. -/
private theorem nativeFirst_fold (reading : Reading) :
    (nativeFirst reading).fold = (reading.preparation.input.segments 1).endpoints.initial.fold :=
  (Endpoint.Observation.cast_fold _ _)

/-- The native terminal preserves both actual folds under its original index transports. -/
private theorem nativeLast_fold (reading : Reading) :
    (nativeLast reading).fold = (reading.preparation.input.segments 1).endpoints.terminal.fold :=
  (Endpoint.Observation.cast_fold _ _)

/-- The same native and phase east anchors have equivalent saved normalized readings. -/
private def east_meeting (reading : Reading) :
    NamedEquivalent phaseLast.fold.1.name (nativeFirst reading).fold.1.name := by
  have phaseCompared : NamedEquivalent phaseLast.fold.1.name (geometricNamed phaseLast.fold.2).name := by
    unfold phaseLast
    rw [Endpoint.Observation.cast_fold]
    exact (Closed.terminalCompared.get 0).2
  have nativeCompared : NamedEquivalent (nativeFirst reading).fold.1.name
      (geometricNamed (nativeFirst reading).fold.2).name := by
    rw [nativeFirst_fold]
    exact (reading.preparation.input.segments 1).endpoints.initialCompared
  exact Endpoint.Observation.equivalent_ofComparisons Canonical.canonical Canonical.canonical.periodProgram rfl
    Canonical.canonicalFolds rfl _ _ (phase_terminal.trans native_initial.symm) phaseLast (nativeFirst reading)
    phaseCompared nativeCompared

/-- Independently scan the existing four canonical sides for the two endpoint product payments. -/
private def referenceQuarters {parameter : Rational} (source : Source parameter) :
    DependentVector (fun entry : Quadrant => Comparison (source.preparations.get entry).edge parameter) :=
  .ofFn fun entry =>
    let prepared := source.preparations.get entry
    let first : Canonical := ⟨(Quadrant.axis entry).x, (Quadrant.axis entry).y⟩
    let last : Canonical := ⟨(Quadrant.axis (Quadrant.next entry)).x, (Quadrant.axis (Quadrant.next entry)).y⟩
    let affine := prepared.cast (source.curves_eq entry)
    have edge : affine.edge = prepared.edge := prepared.cast_edge _
    have coordinates := Quadrant.axis_determinant entry
    Comparison.ofAffine prepared.edge source.positive first last
      (fun time => (congrArg (fun edge => edge.realPart.eval time) edge.symm).trans
        (Line.segment_edge_real first last affine time))
      (fun time => (congrArg (fun edge => edge.imagPart.eval time) edge.symm).trans
        (Line.segment_edge_imaginary first last affine time))
      prepared.edge_start prepared.edge_stop (coordinates.trans_ne (by decide))

/-- The original parameter-one quarter scans are retained once for both product anchors. -/
private def paidQuarters := referenceQuarters Canonical.canonical

/-- The original canonical parameter-one product uses a fixed positive metric. -/
private def canonicalGram : Gram Rational := Gram.ofMatrix ⟨1, 0, 0, 1⟩ rfl

/-- Pay the same original entry product on its saved phase, native and mapped anchors. -/
private def entryPaid (reading : Reading) :
    Endpoint.Reading phaseFirst.fold.1 (nativeFirst reading).fold.1 imageFirst.fold.1 Canonical.canonicalFolds.1
      (Direction.branchCarry outwardBranch.final.direction
        (Lifted.compose enteringPhase outwardBranch.final).direction) :=
  Endpoint.Product.prepareCompositionFromQuarters Canonical.canonical enteringPhase.direction
    outwardBranch.final.direction (Lifted.compose enteringPhase outwardBranch.final).direction
    Canonical.canonicalFolds phaseFirst (nativeFirst reading) imageFirst canonicalGram rfl
    ((Lifted.compose_direction _ _).trans (Direction.multiply_comm _ _ _))
    paidQuarters Canonical.canonicalHeads (vectorOfFn_apply _)
    Canonical.canonical.periodProgram rfl
    Canonical.canonicalOutput_original rfl

/-- Pay the terminal forward product before reversing that same endpoint change. -/
private def exitPaid (reading : Reading) :
    Endpoint.Reading phaseLast.fold.1 (nativeLast reading).fold.1 (imageLast reading).fold.1
      Canonical.canonicalFolds.1
      (Direction.branchCarry primaryBranch.final.direction oppositeProduct.val.final.direction) :=
  Endpoint.Product.prepareCompositionFromQuarters Canonical.canonical phaseBranch.final.direction
    primaryBranch.final.direction oppositeProduct.val.final.direction
    Canonical.canonicalFolds phaseLast (nativeLast reading) (imageLast reading) canonicalGram rfl
    ((congrArg Lifted.direction oppositeProduct.property).trans
      ((Lifted.compose_direction _ _).trans (Direction.multiply_comm _ _ _)))
    paidQuarters Canonical.canonicalHeads (vectorOfFn_apply _)
    Canonical.canonical.periodProgram rfl
    Canonical.canonicalOutput_original rfl

/-- The saved positive kernel admits the actual original source field coefficient. -/
private theorem kernel_admitted : Phase.Readings.kernelProgram.Admits ((root 1).turningCoefficient 1) := by
  apply Circle.Source.admitted.congr
  intro time _ _
  rw [Circle.kernel_eval, (root 1).turningCoefficient_unit]
  exact (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (Circle.unit_turning_pullback (root 1).differential time)).symm

/-- The original positive sector row pays the already retained kernel observation. -/
private def kernelPaid (reading : Reading) :
    Endpoint.Reading Descending.kernelObservation.output
      (nativeFirst reading).fold.1 (nativeLast reading).fold.1 Canonical.canonicalFolds.1
      (scan 1).traversal.crossings := by
  let saved := reading.preparation.observations (1 : Fin 3)
  let kernel := Descending.kernelObservation
  let savedAdmission := (reading.preparation.input.segments 1).readback.admitted.congr
    (fun time _ _ => (Purelib.Data.Gaussian.Basic.one_mul ((root 1).turningCoefficient 1 time)).symm)
  let compared := RefinementProgram.Admits.scaled_observations_equivalent 1
    (CoherentNamed.Coherence.exact 1) rfl kernel_admitted savedAdmission kernel saved
  let same := (compared.trans (Mul.coherentMul_one_left kernel.output)).symm
  rw [nativeFirst_fold, nativeLast_fold]
  exact same.trans (reading.rows.val.get 1)

/-- The original continuous frame phase pays its own interval, independently of either endpoint product. -/
private def movingPhase (reading : Reading) :
    Endpoint.Reading (QuotientTrace.Windows.Observations.outputs.get 0) imageFirst.fold.1
      (nativeFirst reading).fold.1 Canonical.canonicalFolds.1 0 := by
  have original := Closed.branch_reading 0
  change Endpoint.Reading (QuotientTrace.Windows.Observations.outputs.get 0)
    (Canonical.initials.get 0).fold.1 (Canonical.terminals.get 0).fold.1 Canonical.canonicalFolds.1
    (phaseBranch.final.winding - enteringPhase.winding) at original
  rw [phase_crossings] at original
  have first : imageFirst.fold = (Canonical.initials.get 0).fold :=
    (Endpoint.Observation.cast_fold _ _).trans (Endpoint.Observation.cast_fold _ _)
  have last : phaseLast.fold = (Canonical.terminals.get 0).fold := Endpoint.Observation.cast_fold _ _
  exact Endpoint.Reading.reanchor _ _ _ _ _ _ 0 original
    ((NamedEquivalent.refl _).transport rfl (congrArg (fun value => value.1.name) first.symm))
    (((NamedEquivalent.refl _).transport rfl (congrArg (fun value => value.1.name) last.symm)).trans
      (east_meeting reading))

/-- The original negative arc observation pays the independently scanned mapped field interval. -/
private def motionPaid (reading : Reading)
    (kernelReading : Endpoint.Reading Descending.kernelObservation.output
      (nativeFirst reading).fold.1 (nativeLast reading).fold.1 Canonical.canonicalFolds.1
      (scan 1).traversal.crossings) :
    Endpoint.Reading Descending.arcObservation.output imageFirst.fold.1
      (imageLast reading).fold.1 Canonical.canonicalFolds.1 oppositeScan.traversal.crossings := by
  let kernel := Descending.kernelObservation
  let motion := Descending.arcObservation
  let phase := QuotientTrace.Windows.Observations.outputs.get 0
  have output : NamedEquivalent motion.output.name (CoherentNamed.add phase kernel.output).name := by
    change NamedEquivalent Descending.arcObservation.output.name
      (CoherentNamed.add phase Descending.kernelObservation.output).name
    rw [Descending.observations_original.1,
      Descending.observations_original.2.2.2.1]
    exact (CutMaps.Source.readings.get 0).trans (Add.coherentAdd_comm _ _)
  let kernelZero : Endpoint.Reading Descending.kernelObservation.output
      (nativeFirst reading).fold.1 (nativeLast reading).fold.1 Canonical.canonicalFolds.1 0 :=
    Eq.ndrec (motive := fun count =>
      Endpoint.Reading Descending.kernelObservation.output
        (nativeFirst reading).fold.1 (nativeLast reading).fold.1 Canonical.canonicalFolds.1 count)
      kernelReading (scan_crossings 1)
  have last : (imageLast reading).fold = (nativeLast reading).fold := Endpoint.Observation.cast_fold _ _
  let joined := Endpoint.Reading.joined imageFirst.fold.1 (nativeFirst reading).fold.1 (nativeLast reading).fold.1
    Canonical.canonicalFolds.1 phase kernel.output motion.output 0 0 output (movingPhase reading) kernelZero
  let reanchored : Endpoint.Reading Descending.arcObservation.output imageFirst.fold.1
      (imageLast reading).fold.1 Canonical.canonicalFolds.1 0 :=
    Eq.ndrec (motive := fun fold =>
      Endpoint.Reading Descending.arcObservation.output imageFirst.fold.1 fold.1 Canonical.canonicalFolds.1 0)
      joined last.symm
  exact Eq.ndrec (motive := fun count =>
    Endpoint.Reading Descending.arcObservation.output imageFirst.fold.1
      (imageLast reading).fold.1 Canonical.canonicalFolds.1 count)
    reanchored image_crossings.symm

/-- The paid sector passage retains both certified native anchors around the original kernel observation. -/
public structure PaidPassage (reading : Reading) where
  /-- The retained initial native anchor head. -/
  first : CoherentNamed
  /-- The initial anchor equals the reading's initial endpoint fold. -/
  firstOriginal : first = (reading.preparation.input.segments 1).endpoints.initial.fold.1
  /-- The retained terminal native anchor head. -/
  last : CoherentNamed
  /-- The terminal anchor equals the reading's terminal endpoint fold. -/
  lastOriginal : last = (reading.preparation.input.segments 1).endpoints.terminal.fold.1
  /-- The certified chart passage connecting the two retained anchors through the kernel observation. -/
  passage : Endpoint.Chart.Passage Canonical.canonical Canonical.canonicalFolds first last
    Descending.kernelObservation

/-- A paid actual sector passage adopts the existing source, mapped and phase scans and both true endpoint products. -/
public def paidPassage (reading : Reading) : PaidPassage reading :=
  let first := nativeFirst reading
  let last := nativeLast reading
  let native := kernelPaid reading
  let motion := Descending.arcObservation
  let entry := Endpoint.Chart.phaseHead phaseFirst.fold.1 Canonical.canonicalFolds.1 enteringPhase
  let exit := Endpoint.Chart.phaseHead phaseLast.fold.1 Canonical.canonicalFolds.1 phaseBranch.final
  let branches : Endpoint.Chart.PassageBranches 1 := {
    scans := {
      phaseEdge := (QuotientTrace.traces.get 0).output.outputPrepared.edge
      sourceEdge := (root 1).edge
      imageEdge := opposite.edge
      phase := phaseScan
      source := scan 1
      image := oppositeScan }
    phaseInitial := enteringPhase
    sourceInitial := outwardBranch.final
    phaseBranch := phaseBranch
    sourceBranch := primaryBranch
    product := oppositeProduct }
  let endpoints : Endpoint.Chart.PassageEndpoints Canonical.canonical Canonical.canonicalFolds
      first.fold.1 last.fold.1 branches := {
    phaseFirst := phaseFirst
    phaseLast := phaseLast
    sourceFirst := first
    sourceLast := last
    imageFirst := imageFirst
    imageLast := imageLast reading
    sourceFirstOriginal := rfl
    sourceLastOriginal := rfl }
  let readings : Endpoint.Chart.PassageReadings Canonical.canonical Canonical.canonicalFolds
      first.fold.1 last.fold.1 Descending.kernelObservation branches endpoints := {
    entry := entryPaid reading
    exit := exitPaid reading
    motionProgram := SideSources.arcProgram
    motion := motion
    motionReading := motionPaid reading native
    nativeReading := native }
  let heads : Endpoint.Chart.PassageHeads Canonical.canonicalFolds.1
      branches.phaseInitial branches.phaseBranch.final
      endpoints.phaseFirst.fold.1 endpoints.phaseLast.fold.1 readings.motion.output := {
    entryHead := entry
    exitHead := exit
    entryHeadOriginal := rfl
    exitHeadOriginal := rfl
    corrected := CoherentNamed.add entry (CoherentNamed.add motion.output (CoherentNamed.neg exit))
    correctedOriginal := rfl }
  { first := first.fold.1
    firstOriginal := congrArg Prod.fst (nativeFirst_fold reading)
    last := last.fold.1
    lastOriginal := congrArg Prod.fst (nativeLast_fold reading)
    passage := {
      branches := branches
      endpoints := endpoints
      readings := readings
      heads := heads } }

/-- Compare the supplied paid passage with the original signed negative arc. -/
private def signed_passage_of {reading : Reading} (actual : PaidPassage reading) :
    NamedEquivalent (CoherentNamed.neg actual.passage.heads.corrected).name (observe 1).output.name := by
  let kernel := Descending.kernelObservation
  have native : NamedEquivalent SideSources.arcHead.name (CoherentNamed.neg kernel.output).name := by
    rw [Descending.observations_original.2.2.2.1]
    exact equivalent_neg_of_add_zero Phase.Readings.kernelHead SideSources.arcHead
      ((Add.coherentAdd_comm _ _).trans (Descending.cancellation 0))
  have arc : (observe 1).output = SideSources.arcHead := (observe 1).output_original
  rw [arc]
  exact (coherentNeg_respects _ _ actual.passage.equivalent).trans native.symm

/-- The paid phase comparison uses the supplied passage's actual original anchors and branch. -/
private def paired_phase_of {reading : Reading} (actual : PaidPassage reading)
    (original : actual = paidPassage reading) :
    NamedEquivalent (QuotientTrace.pairedPhaseHead 0).name
      (subtractName actual.passage.heads.exitHead actual.passage.heads.entryHead).name := by
  let row := actual.passage
  have first : row.endpoints.phaseFirst.fold = (Canonical.initials.get 0).fold := by
    change actual.passage.endpoints.phaseFirst.fold = _
    rw [original]
    change phaseFirst.fold = _
    exact Endpoint.Observation.cast_fold _ _
  have last : row.endpoints.phaseLast.fold = (Canonical.terminals.get 0).fold := by
    change actual.passage.endpoints.phaseLast.fold = _
    rw [original]
    change phaseLast.fold = _
    exact Endpoint.Observation.cast_fold _ _
  have winding : phaseBranch.final.winding - enteringPhase.winding =
      row.branches.phaseBranch.final.winding - row.branches.phaseInitial.winding := by
    change _ = actual.passage.branches.phaseBranch.final.winding - actual.passage.branches.phaseInitial.winding
    rw [original]
    rfl
  let retained := Endpoint.Reading.reanchor _ _ _ _ _ _ _ phaseReading
    ((NamedEquivalent.refl _).transport rfl (congrArg (fun value => value.1.name) first.symm))
    ((NamedEquivalent.refl _).transport rfl (congrArg (fun value => value.1.name) last.symm))
  let signed := Eq.ndrec (motive := fun count =>
    Endpoint.Reading (QuotientTrace.pairedPhaseHead 0) row.endpoints.phaseFirst.fold.1 row.endpoints.phaseLast.fold.1
      Canonical.canonicalFolds.1 count) retained winding
  exact signed.trans row.phase_displacement.symm

/-- The signed corrected chart passage agrees with the original paid negative arc of the filled sector. -/
public def signed_passage (reading : Reading) :
    NamedEquivalent (CoherentNamed.neg (paidPassage reading).passage.heads.corrected).name (observe 1).output.name :=
  signed_passage_of (paidPassage reading)

/-- The two actual paired side programmes read the unwrapped phase displacement of the same passage.

The original interior observation uses the continuous frame phase on its
own clock. The entry and exit names retain that same phase lift at the two
ends of the passage.
-/
public def paired_phase_ofPassage (reading : Reading) :
    let row := (paidPassage reading).passage
    NamedEquivalent (QuotientTrace.pairedPhaseHead 0).name
      (subtractName row.heads.exitHead row.heads.entryHead).name :=
  paired_phase_of (paidPassage reading) rfl

/-- Retain the paid sector passage and both comparisons that use its cached observations.

The signed comparison reads the original negative arc. The paired
comparison reads the continuous frame phase between the passage's same
two saved phase anchors.
-/
public def passageComparisons (reading : Reading) :
    (actual : {passage : PaidPassage reading // passage = paidPassage reading}) ×
    NamedEquivalent (CoherentNamed.neg actual.val.passage.heads.corrected).name (observe 1).output.name ×
    NamedEquivalent (QuotientTrace.pairedPhaseHead 0).name
      (subtractName actual.val.passage.heads.exitHead actual.val.passage.heads.entryHead).name :=
  let actual := paidPassage reading
  ⟨⟨actual, rfl⟩, signed_passage_of actual, paired_phase_of actual rfl⟩

section ReturnPeriod

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- The positive vertical factor re-expresses the returning meridian's field at parameter four. -/
public def meridianChange : Pair.ParameterMap Rational 1 4 :=
  Pair.ParameterMap.ofFactor (1 / 2) (by decide) (by decide)

/-- The second period bank independently integrates the original four reference curves at parameter four. -/
private def returnReference : Source 4 :=
  Source.ofPrepared 4 (by decide) Canonical.canonical.curves Canonical.canonical.curves_eq
    Canonical.canonical.preparations

/-- The same saved canonical preparations now have their own parameter-four source heads. -/
private def returnHeads : VectorData CoherentNamed 4 :=
  vectorOfFn fun side : Quadrant => (returnReference.programs side).output

/-- The new period contains its independently evaluated head and geometric reference fold. -/
private def returnPeriod : CoherentNamed × GeometricApproximation :=
  (RefinementProgram.outputSum returnReference.word, RefinementProgram.geometricSum returnReference.word)

/-- The original returning meridian's stationary field is the vertical unit ray. -/
private def meridianPoint : Canonical := Constants.imaginaryUnit

/-- The same returning meridian prepares the actual coordinate image of its original field curve. -/
private def returnPrepared : Prepared (Line.parameterSegment meridianChange meridianPoint meridianPoint) 0 1 :=
  Prepared.ofCurve _ 0 1

/-- The original diagonal map sends the vertical source ray to the positive half vertical ray. -/
private def returnPoint : Canonical := Line.parameterPoint meridianChange meridianPoint

/-- Scan the original return image independently in its own positive determinant parameter. -/
private def returnScan : Comparison returnPrepared.edge 4 :=
  Comparison.ofConstant returnPrepared.edge returnReference.positive returnPoint
    (fun time => (Line.segment_edge_real returnPoint returnPoint returnPrepared time).trans (by ring1))
    (fun time => (Line.segment_edge_imaginary returnPoint returnPoint returnPrepared time).trans (by ring1))
    returnPrepared.edge_start returnPrepared.edge_stop (by decide)

/-- The two scans retain their actual unit intervals and re-express the same cleared field whole. -/
private theorem return_readings :
    returnScan.traversal.initial.direction = Direction.transport meridianChange (scan 2).traversal.initial.direction ∧
    returnScan.traversal.terminal.direction = Direction.transport meridianChange (scan 2).traversal.terminal.direction ∧
    returnScan.traversal.crossings = (scan 2).traversal.crossings ∧
    returnScan.traversal.turn = Lifted.transport meridianChange (by decide) returnReference.positive
      (scan 2).traversal.turn := by
  have interval : (scan 2).interval = returnScan.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨((scan 2).start_eq.trans (root 2).edge_start).trans
          (returnScan.start_eq.trans returnPrepared.edge_start).symm,
        ((scan 2).stop_eq.trans (root 2).edge_stop).trans
          (returnScan.stop_eq.trans returnPrepared.edge_stop).symm⟩
  have values (time : Rational) (_ : (scan 2).interval.Contains time) :
      Path.value returnPrepared.edge 4 time = Pair.scale (1 : Rational)
        (meridianChange.apply (Path.value (root 2).edge 1 time)) := by
    rewrite [Pair.scale_one]
    let old : Prepared (Line.segment meridianPoint meridianPoint) 0 1 := root 2
    apply Pair.ext
    · have target := Line.segment_edge_real returnPoint returnPoint returnPrepared time
      have source := Line.segment_edge_real meridianPoint meridianPoint old time
      change returnPrepared.edge.realPart.eval time = (root 2).edge.realPart.eval time
      change (root 2).edge.realPart.eval time = _ at source
      have same : returnPoint.re = meridianPoint.re := rfl
      rewrite [target, source, same]
      rfl
    · have target := Line.segment_edge_imaginary returnPoint returnPoint returnPrepared time
      have source := Line.segment_edge_imaginary meridianPoint meridianPoint old time
      change returnPrepared.edge.imagPart.eval time = meridianChange.factor * (root 2).edge.imagPart.eval time
      change (root 2).edge.imagPart.eval time = _ at source
      rewrite [source, target]
      unfold returnPoint Line.parameterPoint
      ring1
  have transported := (scan 2).readings_of_parameter_map returnScan meridianChange (by decide) interval
    (fun _ => 1) (fun _ _ => by decide) values
  exact ⟨transported.1, transported.2.1, transported.2.2.1, transported.2.2.2.2.2.2⟩

/-- The independently re-presented return keeps the actual incoming lift of the inverse chart transition. -/
private def returnInitial : Lifted 4 :=
  Lifted.transport meridianChange (by decide) returnReference.positive
    (Lifted.compose phaseBranch.final.inverse oppositeBranch.final)

/-- The new scan continues the actual lifted return at the same physical vertex. -/
private def returnBranch : Path.Branch returnScan.traversal returnInitial :=
  Path.Branch.ofComparison returnScan returnInitial
    ((congrArg (Direction.transport meridianChange) returningBranch.initial_eq).trans return_readings.1.symm)

/-- The actual weighted reference images and scaled quarter programmes are computed once. -/
private def returnImages : ParameterImages meridianChange Canonical.canonical :=
  ParameterImages.ofSource meridianChange Canonical.canonical

/-- Both actual reference quarter banks compare by the original positive weighted quarter geometry. -/
private def returnQuarters :
    DependentVector (fun side : Quadrant => NamedEquivalent (returnHeads side).name
      (CoherentNamed.mul returnImages.coefficient (Canonical.canonicalHeads side)).name) :=
  .ofFn fun side =>
    let data := returnImages
    let compared := Diamond.parameter_quarter_output meridianChange Canonical.canonical returnReference
      (by decide) side (data.curves_eq side) (data.preparations.get side) (data.matrices side) (data.matrices_eq side)
      (data.floors side) (data.tangents side) (data.remainders side) (data.floors_eq side)
      (data.tangents_eq side) (data.remainders_eq side) data.factor data.factor_eq
      (data.programs side) (data.programs_eq side) (Canonical.canonicalHeads side) (returnHeads side)
      (data.heads side) (vectorOfFn_apply _ side) (vectorOfFn_apply _ side) (data.heads_eq side)
      (data.sourceViews side) (data.scaledViews side) (data.sourceViews_eq side) (data.scaledViews_eq side)
    Eq.ndrec (motive := fun scalar => NamedEquivalent (returnHeads side).name
      (CoherentNamed.mul scalar (Canonical.canonicalHeads side)).name) compared data.coefficient_eq.symm

/-- The two separately integrated periods have the actual half-scale ratio of their canonical quarter sources. -/
private def return_period_scale : NamedEquivalent returnPeriod.1.name
    (CoherentNamed.mul returnImages.coefficient Canonical.canonicalFolds.1).name :=
  Sum.scaled_ofObservations Canonical.canonicalHeads returnHeads returnImages.coefficient
    (fun side => returnQuarters.get side) [0, 1, 2, 3] Canonical.canonicalFolds.1 returnPeriod.1
    (Canonical.canonicalOutput_original.trans (RefinementProgram.outputSum_eq_sumList _))
    (RefinementProgram.outputSum_eq_sumList _)

/-- The same quarter bank and original weighted prefix geometry compare both original observed anchors. -/
private def return_anchor_scale {phase : Direction 1}
    (first : Endpoint.Observation Canonical.canonical Canonical.canonicalFolds phase)
    (last : Endpoint.Observation returnReference returnPeriod (Direction.transport meridianChange phase)) :
    NamedEquivalent last.fold.1.name (CoherentNamed.mul returnImages.coefficient first.fold.1).name :=
  let data := returnImages
  let side := first.initial.quadrant
  let cachedPrefix := ParameterImages.Prefix.ofImages data first.initial
  let compared := Endpoint.Prefix.transport_output meridianChange first.initial last.initial
    (data.preparations.get side) cachedPrefix.interval (data.matrices side) (data.floors side)
    cachedPrefix.matrix cachedPrefix.tangent cachedPrefix.remainder data.factor cachedPrefix.program
    first.head last.head cachedPrefix.head cachedPrefix.sourceView cachedPrefix.scaledView
    (by decide) (data.curves_eq side) (data.matrices_eq side) (data.floors_eq side)
    cachedPrefix.matrix_eq cachedPrefix.tangent_eq cachedPrefix.remainder_eq data.factor_eq
    cachedPrefix.program_eq first.head_eq last.head_eq cachedPrefix.head_eq
    cachedPrefix.sourceView_eq cachedPrefix.scaledView_eq
  let prefixScale := Eq.ndrec (motive := fun coefficient =>
    NamedEquivalent last.head.name (CoherentNamed.mul coefficient first.head).name) compared data.coefficient_eq.symm
  Endpoint.Observation.parameter_scale meridianChange (by decide) first last data.coefficient
    Canonical.canonicalHeads returnHeads (vectorOfFn_apply _) (vectorOfFn_apply _)
    returnQuarters prefixScale (Endpoint.occurrences side) rfl

/-- The true stationary return has the same full terminal and initial lift. -/
private theorem return_fixed : returnBranch.final = returnInitial := by
  have turn := Comparison.turn_of_constant returnPrepared.edge returnPoint
    (fun time => (Line.segment_edge_real returnPoint returnPoint returnPrepared time).trans (by ring1))
    (fun time => (Line.segment_edge_imaginary returnPoint returnPoint returnPrepared time).trans (by ring1)) returnScan
  exact returnBranch.final_eq.trans ((congrArg (Lifted.compose returnInitial) turn).trans
    (Lifted.compose_zero returnReference.positive returnInitial))

/-- The original returning chart uses the identity frame throughout its physical meridian interval. -/
private def returnPhasePrepared : Prepared (Line.segment 1 1) 0 1 := Prepared.ofCurve _ 0 1

/-- The returning chart's identity frame independently scans its actual constant chart phase. -/
private def returnPhaseScan : Comparison returnPhasePrepared.edge 4 :=
  Comparison.ofConstant returnPhasePrepared.edge returnReference.positive 1
    (fun time => (Line.segment_edge_real 1 1 returnPhasePrepared time).trans (by ring1))
    (fun time => (Line.segment_edge_imaginary 1 1 returnPhasePrepared time).trans (by ring1))
    returnPhasePrepared.edge_start returnPhasePrepared.edge_stop (by decide)

/-- The constant identity scan begins at the positive real direction and has zero full turn. -/
private theorem return_phase_fixed : returnPhaseScan.traversal.initial.direction = Direction.one ∧
    returnPhaseScan.traversal.turn = Lifted.zero returnReference.positive := by
  have value (time : Rational) : Path.value returnPhasePrepared.edge 4 time = 1 :=
    Pair.ext ((Line.segment_edge_real 1 1 returnPhasePrepared time).trans (by
      change 1 + time * (1 - 1) = (1 : Rational)
      ring1)) ((Line.segment_edge_imaginary 1 1 returnPhasePrepared time).trans (by
      change 0 + time * (0 - 0) = (0 : Rational)
      ring1))
  refine ⟨?_, Comparison.turn_of_constant returnPhasePrepared.edge 1
    (fun time => congrArg Pair.re (value time)) (fun time => congrArg Pair.im (value time)) returnPhaseScan⟩
  apply Direction.ext
  have represented := congrArg Direction.value returnPhaseScan.traversal.initial.direction_eq.symm
  change returnPhaseScan.traversal.initial.direction.value = Direction.normalizedPair
    (Path.value returnPhasePrepared.edge 4 returnPhaseScan.interval.lower) at represented
  exact represented.trans ((congrArg Direction.normalizedPair (value _)).trans rfl)

/-- The returning frame starts at its true identity lift in the parameter-four presentation. -/
private def returnPhase := Lifted.zero returnReference.positive

/-- Scan the existing identity frame over the returning source's clock. -/
private def returnPhaseBranch := Path.Branch.ofComparison returnPhaseScan returnPhase return_phase_fixed.1.symm

/-- Identity gauge retains the actual field product at the same original returning scan. -/
private def returnProduct := Path.Branch.ofProduct returnPhaseBranch returnBranch returnScan
  (by rewrite [return_phase_fixed.1, Direction.one_multiply]; rfl)
  (by rewrite [return_phase_fixed.2, Lifted.zero_compose]; rfl)

/-- The terminal identity frame retains its original unwrapped incoming lift. -/
private theorem return_phase_final : returnPhaseBranch.final = returnPhase :=
  returnPhaseBranch.final_eq.trans ((congrArg (Lifted.compose returnPhase) return_phase_fixed.2).trans
    (Lifted.compose_zero returnReference.positive returnPhase))

/-- Each returning anchor keeps the actual selected parameter-four prefix and both completed folds. -/
private def returnEndpoint (direction : Direction 4) : Endpoint.Observation returnReference returnPeriod direction :=
  Endpoint.Observation.prepare returnReference returnPeriod returnHeads (vectorOfFn_apply _) direction

/-- The returning native anchor is computed in its independent canonical period. -/
private def returnAnchor := returnEndpoint returnInitial.direction

/-- The actual image initial lift equals the same original native lift in the returning chart. -/
private theorem return_image_start : Lifted.compose returnPhase returnInitial = returnInitial :=
  Lifted.zero_compose returnReference.positive returnInitial

/-- The actual terminal image at the same physical point retains the same complete field lift. -/
private theorem return_image_finish : returnProduct.val.final = returnInitial := by
  rewrite [returnProduct.property, return_phase_final, return_fixed]
  exact return_image_start

/-- The original stationary meridian programme scales by the negative half for its positive target coefficient. -/
private def returnAngular := (program 2).scale (-(⟨meridianChange.factor, 0⟩ : Canonical))

/-- The actual saved signed meridian programme admits its original oriented coefficient. -/
private theorem meridian_admission :
    (program 2).Admits (fun time => (-1 : Canonical) * (root 2).turningCoefficient 1 time) :=
  Purelib.Examples.Geometry.Sphere.ParallelHolonomy.admitted 2

/-- The scaled original programme admits the actual re-presented returning field on its physical clock. -/
private theorem return_admitted : returnAngular.Admits (returnPrepared.turningCoefficient 4) := by
  let source : Prepared (Line.segment meridianPoint meridianPoint) 0 1 := root 2
  apply (meridian_admission.scale (-(⟨meridianChange.factor, 0⟩ : Canonical))).congr
  intro time _ _
  rewrite [Line.parameter_coefficient meridianChange meridianPoint meridianPoint source returnPrepared]
  change -(⟨meridianChange.factor, 0⟩ : Canonical) * (-1 * source.turningCoefficient 1 time) = _
  ring1

/-- Prepare the returning scalar observation in the second period's own units. -/
private def returnObserved : returnAngular.Observation := RefinementProgram.Observation.prepare returnAngular

/-- Re-expressing the stationary meridian leaves its true angular coefficient zero. -/
private theorem return_coefficient_zero (time : Rational) : returnPrepared.turningCoefficient 4 time = 0 :=
  Purelib.Examples.Geometry.Sphere.ParallelHolonomy.constant_angular
    4 returnPoint returnPrepared time

/-- The target observation and the original signed meridian observation both pay stationary zero. -/
private def return_zero : NamedEquivalent returnObserved.output.name (CoherentNamed.Coherence.exact 0).name := by
  let first := observe 2
  let zero := return_admitted.congr (fun time _ _ => return_coefficient_zero time)
  let compared := zero.output_equivalent_ofObservations Phases.Source.zero_admitted
    returnObserved.output first.output returnObserved.output_original first.output_original
    returnObserved.geometric first.geometric returnObserved.geometric_original first.geometric_original
  have literal : NamedEquivalent first.output.name (CoherentNamed.Coherence.exact 0).name := by
    rewrite [first.output_original]
    exact Phases.Source.output_reading
  exact compared.trans literal

/-- The stationary mapped and native field motions read their original anchors in the actual returning period. -/
private def return_motion (first last : CoherentNamed)
    (firstOriginal : first = returnAnchor.fold.1) (lastOriginal : last = returnAnchor.fold.1) :
    Endpoint.Reading returnObserved.output first last returnPeriod.1 returnScan.traversal.crossings := by
  rewrite [firstOriginal, lastOriginal, return_readings.2.2.1, scan_crossings 2]
  exact return_zero.trans (Endpoint.Reading.empty returnAnchor.fold.1 returnPeriod.1)

/-- The returning parameter-four quarter scans are retained once for both product anchors. -/
private def returnPaidQuarters := referenceQuarters returnReference

/-- Pay each identity product at the supplied original returning anchors. -/
private def return_product_reading (phase source image : Lifted 4)
    (product : image = Lifted.compose phase source)
    (phaseAnchor : Endpoint.Observation returnReference returnPeriod phase.direction)
    (sourceAnchor : Endpoint.Observation returnReference returnPeriod source.direction)
    (imageAnchor : Endpoint.Observation returnReference returnPeriod image.direction) :
    Endpoint.Reading phaseAnchor.fold.1 sourceAnchor.fold.1 imageAnchor.fold.1 returnPeriod.1
      (Direction.branchCarry source.direction image.direction) :=
  Endpoint.Product.prepareCompositionFromQuarters returnReference phase.direction source.direction image.direction
    returnPeriod phaseAnchor sourceAnchor imageAnchor (Gram.ofMatrix ⟨1, 0, 0, 4⟩ rfl) rfl
    ((congrArg Lifted.direction product).trans
      ((Lifted.compose_direction _ _).trans (Direction.multiply_comm _ _ _)))
    returnPaidQuarters returnHeads (vectorOfFn_apply _) returnReference.periodProgram rfl rfl rfl

/-- The actual returning meridian has its own paid canonical period, complete branch, and both original anchors. -/
private def returnPassage :
    Endpoint.Chart.Passage returnReference returnPeriod returnAnchor.fold.1 returnAnchor.fold.1 returnObserved :=
  let phaseEntry := returnEndpoint returnPhase.direction
  let phaseExit := phaseEntry.cast (congrArg Lifted.direction return_phase_final).symm
  let sourceExit := returnAnchor.cast (congrArg Lifted.direction return_fixed).symm
  let imageEntry := returnAnchor.cast (congrArg Lifted.direction return_image_start).symm
  let imageExit := returnAnchor.cast (congrArg Lifted.direction return_image_finish).symm
  let entry := Endpoint.Chart.phaseHead phaseEntry.fold.1 returnPeriod.1 returnPhase
  let exit := Endpoint.Chart.phaseHead phaseExit.fold.1 returnPeriod.1 returnPhaseBranch.final
  let branches : Endpoint.Chart.PassageBranches 4 := {
    scans := {
      phaseEdge := returnPhasePrepared.edge
      sourceEdge := returnPrepared.edge
      imageEdge := returnPrepared.edge
      phase := returnPhaseScan
      source := returnScan
      image := returnScan }
    phaseInitial := returnPhase
    sourceInitial := returnInitial
    phaseBranch := returnPhaseBranch
    sourceBranch := returnBranch
    product := returnProduct }
  let endpoints : Endpoint.Chart.PassageEndpoints returnReference returnPeriod
      returnAnchor.fold.1 returnAnchor.fold.1 branches := {
    phaseFirst := phaseEntry
    phaseLast := phaseExit
    sourceFirst := returnAnchor
    sourceLast := sourceExit
    imageFirst := imageEntry
    imageLast := imageExit
    sourceFirstOriginal := rfl
    sourceLastOriginal := congrArg Prod.fst (Endpoint.Observation.cast_fold _ _) }
  let readings : Endpoint.Chart.PassageReadings returnReference returnPeriod
      returnAnchor.fold.1 returnAnchor.fold.1 returnObserved branches endpoints := {
    entry := return_product_reading returnPhase returnInitial _ rfl phaseEntry returnAnchor imageEntry
    exit := return_product_reading returnPhaseBranch.final returnBranch.final _ returnProduct.property
      phaseExit sourceExit imageExit
    motionProgram := returnAngular
    motion := returnObserved
    motionReading := return_motion imageEntry.fold.1 imageExit.fold.1
      (congrArg Prod.fst (Endpoint.Observation.cast_fold _ _))
      (congrArg Prod.fst (Endpoint.Observation.cast_fold _ _))
    nativeReading := return_motion returnAnchor.fold.1 returnAnchor.fold.1 rfl rfl }
  let heads : Endpoint.Chart.PassageHeads returnPeriod.1
      branches.phaseInitial branches.phaseBranch.final
      endpoints.phaseFirst.fold.1 endpoints.phaseLast.fold.1 readings.motion.output := {
    entryHead := entry
    exitHead := exit
    entryHeadOriginal := rfl
    exitHeadOriginal := rfl
    corrected := CoherentNamed.add entry (CoherentNamed.add returnObserved.output (CoherentNamed.neg exit))
    correctedOriginal := rfl }
  { branches := branches
    endpoints := endpoints
    readings := readings
    heads := heads }

/-- The true inverse terminal phase restores the original native-field lift at the chart change. -/
private theorem return_restored :
    Lifted.compose phaseBranch.final.inverse oppositeBranch.final = primaryBranch.final := by
  change Lifted.compose phaseBranch.final.inverse oppositeProduct.val.final = _
  rewrite [oppositeProduct.property, ← Lifted.compose_assoc, Lifted.inverse_compose, Lifted.zero_compose]
  rfl

/-- The parameter-four returning scan reads the same actual terminal lift of the filled sphere walk. -/
private theorem return_original : returnBranch.final =
    Lifted.transport meridianChange (by decide) returnReference.positive originalLift := by
  let transport := Lifted.transport meridianChange (by decide) returnReference.positive
  let initial := Lifted.compose phaseBranch.final.inverse oppositeBranch.final
  calc
    returnBranch.final = Lifted.compose returnInitial returnScan.traversal.turn := returnBranch.final_eq
    _ = Lifted.compose (transport initial) (transport (scan 2).traversal.turn) :=
      congrArg (Lifted.compose returnInitial) return_readings.2.2.2
    _ = transport (Lifted.compose initial (scan 2).traversal.turn) :=
      (Lifted.transport_compose meridianChange (by decide) returnReference.positive _ _).symm
    _ = transport originalLift := congrArg transport (returningBranch.final_eq.symm.trans returning_original)

/-- Arriving period, transition anchors, signed cut count and chronological join reading for a mixed return. -/
public structure MixedReturnJoin where
  /-- The independently integrated returning canonical period. -/
  period : CoherentNamed × GeometricApproximation
  /-- The original pre-transition image anchor expressed in the arriving units. -/
  depart : CoherentNamed
  /-- The original independently paid arriving image anchor. -/
  arrive : CoherentNamed
  /-- The paid outgoing inverse product followed by the actual incoming product. -/
  head : CoherentNamed
  /-- The exact signed integer change at the chart transition. -/
  count : Int
  /-- The chronological chart join pays the original two anchor observations. -/
  join : Endpoint.Reading head depart arrive period.1 count

/-- The actual equatorial passage continues at the returning meridian in its own period units.

The chronological payment preserves the signed cut change. The signed arc
and the paired interior phase both refer to the same stored equatorial
passage, and the returning lift agrees with the original full sphere walk.
-/
public structure MixedReturn (reading : Reading) where
  /-- The original paid equatorial passage. -/
  arc : PaidPassage reading
  /-- The actual final lift of the mixed-unit walk. -/
  terminal : Lifted 4
  /-- The final lift reads the original complete sphere walk in the returning chart's units. -/
  terminalOriginal : terminal = Lifted.transport meridianChange (by decide) (by decide) originalLift
  /-- Arriving period, transition anchors, signed cut count and chronological join reading. -/
  transition : MixedReturnJoin
  /-- The signed count comes from the original lifted frame and field. -/
  countOriginal : transition.count = (Lifted.transport meridianChange (by decide) (by decide)
    (Lifted.compose phaseBranch.final.inverse arc.passage.branches.product.val.final)).winding -
      arc.passage.branches.product.val.final.winding
  /-- The corrected equatorial row agrees with the original signed arc. -/
  signedArc : NamedEquivalent (CoherentNamed.neg arc.passage.heads.corrected).name (observe 1).output.name
  /-- The paired interior phase agrees with the same row's saved phase anchors. -/
  pairedPhase : NamedEquivalent (QuotientTrace.pairedPhaseHead 0).name
    (subtractName arc.passage.heads.exitHead arc.passage.heads.entryHead).name

namespace MixedReturn

/-- The independently integrated returning canonical period. -/
public abbrev period {reading : Reading} (mixed : MixedReturn reading) :
    CoherentNamed × GeometricApproximation :=
  mixed.transition.period

/-- The original pre-transition image anchor expressed in the arriving units. -/
public abbrev depart {reading : Reading} (mixed : MixedReturn reading) : CoherentNamed :=
  mixed.transition.depart

/-- The original independently paid arriving image anchor. -/
public abbrev arrive {reading : Reading} (mixed : MixedReturn reading) : CoherentNamed :=
  mixed.transition.arrive

/-- The paid outgoing inverse product followed by the actual incoming product. -/
public abbrev head {reading : Reading} (mixed : MixedReturn reading) : CoherentNamed :=
  mixed.transition.head

/-- The exact signed integer change at the chart transition. -/
public abbrev count {reading : Reading} (mixed : MixedReturn reading) : Int :=
  mixed.transition.count

/-- The chronological chart join pays the original two anchor observations. -/
public abbrev join {reading : Reading} (mixed : MixedReturn reading) :
    Endpoint.Reading mixed.head mixed.depart mixed.arrive mixed.period.1 mixed.count :=
  mixed.transition.join

end MixedReturn

/-- The original filled sphere walk joins its equatorial passage to the re-presented returning meridian.

The arriving period and its pre-transition image and native anchors use
the independent parameter-four reference bank. The actual inverse
transition continues the original scan and its original lift.
-/
public def mixedReturning (reading : Reading) : MixedReturn reading := by
  let original := passageComparisons reading
  let arc := original.1.val
  let left := arc.passage
  let right := returnPassage
  let transport := Lifted.transport meridianChange (by decide) returnReference.positive
  have meeting : transport left.branches.sourceBranch.final = right.branches.sourceInitial :=
    congrArg transport return_restored.symm
  let transition := transport phaseBranch.final.inverse
  have transitionOriginal : transition = Lifted.compose
      (transport left.branches.phaseBranch.final).inverse right.branches.phaseInitial :=
    (Lifted.transport_inverse_eq meridianChange (by decide) returnReference.positive phaseBranch.final).trans
      (Lifted.compose_zero returnReference.positive _).symm
  let outgoing := returnEndpoint (transport left.branches.product.val.final).direction
  let nativeAnchor := returnAnchor.cast (congrArg Lifted.direction meeting).symm
  have nativeScale : NamedEquivalent returnAnchor.fold.1.name
      (CoherentNamed.mul returnImages.coefficient arc.last).name := by
    have compared := return_anchor_scale left.endpoints.sourceLast nativeAnchor
    change NamedEquivalent (returnAnchor.cast _).fold.1.name
      (CoherentNamed.mul returnImages.coefficient left.endpoints.sourceLast.fold.1).name at compared
    rewrite (config := {transparency := .default})
      [Endpoint.Observation.cast_fold, left.endpoints.sourceLastOriginal] at compared
    exact compared
  have coefficient : returnImages.coefficient =
      CoherentNamed.Coherence.exact (⟨meridianChange.factor, 0⟩ : Canonical) :=
    returnImages.coefficient_eq.trans (congrArg CoherentNamed.Coherence.exact returnImages.factor_eq)
  let joined := left.joined_inParameter right meridianChange (by decide) meeting transition transitionOriginal
    outgoing returnImages.coefficient coefficient nativeScale (return_anchor_scale left.endpoints.imageLast outgoing)
    return_period_scale
  have arrived : Lifted.compose transition (transport left.branches.product.val.final) = returnInitial :=
    (Lifted.transport_compose meridianChange (by decide) returnReference.positive
      phaseBranch.final.inverse oppositeBranch.final).symm
  let continued := joined.1.val
  have terminal : continued.final = returnBranch.final :=
    continued.final_eq.trans
      ((congrArg (fun initial => Lifted.compose initial returnScan.traversal.turn) arrived).trans
        returnBranch.final_eq.symm)
  have count := joined.2.1.property.2.trans
    (congrArg (fun value : Lifted 4 => value.winding - left.branches.product.val.final.winding) return_image_start)
  exact {
    arc := arc
    terminal := continued.final
    terminalOriginal := terminal.trans return_original
    transition :=
      { period := returnPeriod
        depart := outgoing.fold.1
        arrive := right.endpoints.imageFirst.fold.1
        head := _
        count := joined.2.1.val
        join := joined.2.2 }
    countOriginal := count
    signedArc := original.2.1
    pairedPhase := original.2.2 }

/-- Compare the original covered area against the mixed-unit walk's signed terminal endpoint.

The same paid reading supplies the original area comparison and the
equatorial passage. Positive parameter transport preserves the terminal
winding. Its signed value reindexes the original comparison at the same
outer anchors, original period, selected stages and tolerance.
-/
public def compareMixedWithArea (epsilon : Rational) (positive : 0 < epsilon) (endpointStart : Nat) :
    (reading : Reading) × (mixed : MixedReturn reading) ×
      Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
        (Name.Sampling.approximation (endpointWithCount reading (-mixed.terminal.winding)).name)
        0 endpointStart (4 * epsilon) := by
  let compared := ParallelHolonomy.compare epsilon positive endpointStart
  let mixed := mixedReturning compared.1
  have winding : mixed.terminal.winding = returningBranch.final.winding :=
    (congrArg Lifted.winding mixed.terminalOriginal).trans
      ((Lifted.transport_winding meridianChange (by decide) (by decide) originalLift).trans
        (congrArg Lifted.winding returning_original.symm))
  have count : -mixed.terminal.winding = ParallelHolonomy.count :=
    (congrArg (fun value : Int => -value) winding).trans count_original
  have endpointSame : endpointWithCount compared.1 (-mixed.terminal.winding) = endpoint compared.1 := by
    rw [count, endpoint_original]
  exact ⟨compared.1, mixed, endpointSame.symm ▸ compared.2⟩

/-- Compare the original covered area against the mixed-unit terminal endpoint directly within `target`. -/
public def compareMixedWithAreaExact (target : Rational) (positive : 0 < target) (endpointStart : Nat) :
    (reading : Reading) × (mixed : MixedReturn reading) ×
      Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
        (Name.Sampling.approximation (endpointWithCount reading (-mixed.terminal.winding)).name)
        0 endpointStart target := by
  let compared := compareMixedWithArea (target / 4) (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive) endpointStart
  have hFour : 4 * (target / 4) = target := by
    have hComm : 4 * (target / 4) = (target / 4) * 4 := by ring1
    rw [hComm]
    exact Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)
  exact ⟨compared.1, compared.2.1,
    ⟨compared.2.2.leftIndex, compared.2.2.rightIndex, compared.2.2.left_ge, compared.2.2.right_ge,
      fun left right => (compared.2.2.close left right).trans_eq hFour⟩⟩

end ReturnPeriod

end PaidPassage

end Chart

end Purelib.Examples.Geometry.Sphere.ParallelHolonomy
