module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Boundary
public import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.List.OfFn.Basic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Compare retained measurements on matching directed exterior clocks -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {firstBanks lastBanks firstVertices lastVertices : Nat}
  {firstStrips : Fin firstBanks → GraphStrip} {firstCuts : Fin firstBanks → List Rational}
  {firstPoints : Fin firstVertices → Point Rational} {first : Sewing firstStrips firstCuts firstPoints}
  {lastStrips : Fin lastBanks → GraphStrip} {lastCuts : Fin lastBanks → List Rational}
  {lastPoints : Fin lastVertices → Point Rational} {last : Sewing lastStrips lastCuts lastPoints}

/-- The original edge quotient is defined throughout its same directed physical clock. -/
private theorem original_defined {layout : Sewing firstStrips firstCuts firstPoints}
    {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : jet.curve.denominatorAt time ≠ 0 := by
  rw [jet.curve_eq]
  exact (layout.edgeLine corner).defined time (layout.edgeMap_defined corner time lower upper)

/-- Matching physical curves have the same position, tangent and acceleration at every original clock time.

The two differentiations use the supplied original quotient derivative
caches. Exact agreement on a proper interval supplies the finite cross
polynomial identity used to compare each derivative.
-/
public theorem EdgeJet.agrees {start : Corner first.triangulation} {finish : Corner last.triangulation}
    (source : EdgeJet first start) (target : EdgeJet last finish)
    (same : ∀ time, 0 ≤ time → time ≤ 1 → first.edgePoint start time = last.edgePoint finish time)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    source.curve.point time = target.curve.point time ∧
      source.first.tangent time = target.first.tangent time ∧
      source.second.tangent time = target.second.tangent time := by
  have position (unit : Rational) (low : 0 ≤ unit) (high : unit ≤ 1) :
      source.curve.point unit = target.curve.point unit :=
    (EdgeJet.point first start source unit low high).trans
      ((congrArg (fun p : Point Rational => (⟨p.x, p.y⟩ : Canonical)) (same unit low high)).trans
        (EdgeJet.point last finish target unit low high).symm)
  have velocity (unit : Rational) (low : 0 ≤ unit) (high : unit ≤ 1) :
      source.first.tangent unit = target.first.tangent unit :=
    Differential.tangent_eq_of_interval target.first source.first 0 1 (by decide +kernel)
      (fun tag firstAt lastAt =>
        ⟨original_defined target tag firstAt lastAt, original_defined source tag firstAt lastAt,
          position tag firstAt lastAt⟩) unit
      (original_defined target unit low high) (original_defined source unit low high)
  have sourceDefined (unit : Rational) (low : 0 ≤ unit) (high : unit ≤ 1) :
      source.first.tangentCurve.denominatorAt unit ≠ 0 :=
    source.first.tangentCurve_defined unit (original_defined source unit low high)
  have targetDefined (unit : Rational) (low : 0 ≤ unit) (high : unit ≤ 1) :
      target.first.tangentCurve.denominatorAt unit ≠ 0 :=
    target.first.tangentCurve_defined unit (original_defined target unit low high)
  refine ⟨position time lower upper, velocity time lower upper, ?_⟩
  exact Differential.tangent_eq_of_interval target.second source.second 0 1 (by decide +kernel)
    (fun tag firstAt lastAt => ⟨targetDefined tag firstAt lastAt, sourceDefined tag firstAt lastAt,
      (source.first.tangentCurve_point tag).trans
        ((velocity tag firstAt lastAt).trans (target.first.tangentCurve_point tag).symm)⟩)
    time (targetDefined time lower upper) (sourceDefined time lower upper)

namespace BoundaryJets.Samples

variable {firstIdentification : first.Identifications} {firstPrepared : first.Preparation firstIdentification}
  {firstAccepted : firstPrepared.Accepted} {left : BoundaryJets firstPrepared firstAccepted}
  {lastIdentification : last.Identifications} {lastPrepared : last.Preparation lastIdentification}
  {lastAccepted : lastPrepared.Accepted} {right : BoundaryJets lastPrepared lastAccepted}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
  {grid clock : QuarterPeriod.Quadrature}

/-- Matching exterior segments and their ordered successors have the same original signed measurements.

Both observations use the identical metric, period and tag clock. The
slot relation retains each occurrence's directed physical edge and its
following edge, so the same signed corner is compared at both ends.
-/
public theorem agrees (before : Samples left connection grid clock) (after : Samples right connection grid clock)
    (slots : Bijection first.triangulation.boundary.length last.triangulation.boundary.length)
    (curves : ∀ index time, 0 ≤ time → time ≤ 1 →
      first.boundaryCurve index time = last.boundaryCurve (slots.forward index) time)
    (ordered : ∀ index, slots.forward (left.boundary.traversal.forward index) =
      right.boundary.traversal.forward (slots.forward index))
    (index : Fin first.triangulation.boundary.length) :
    before.smooth.get index = after.smooth.get (slots.forward index) ∧
      before.corners.get index = after.corners.get (slots.forward index) := by
  have jets (i : Fin first.triangulation.boundary.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    (left.edges.get i).agrees (right.edges.get (slots.forward i)) (curves i) time lower upper
  constructor
  · rw [before.smooth_eq, after.smooth_eq]
    apply Cell.taggedReading_congr
    intro tag belongs
    have inside := (clock.contained belongs).1
    have same := jets index tag.start inside.1 inside.2
    dsimp only [BoundaryJets.geodesicCoefficient, Geodesic.weightedTurningCoefficient]
    rw [same.1, same.2.1, same.2.2]
  · rw [before.corners_eq, after.corners_eq]
    apply Cell.taggedReading_congr
    intro tag _
    have incoming := jets index 1 (by decide +kernel) (by decide +kernel)
    have outgoing := jets (left.boundary.traversal.forward index) 0 (by decide +kernel) (by decide +kernel)
    rw [ordered index] at outgoing
    dsimp only [BoundaryJets.cornerCoefficient]
    rw [incoming.1, incoming.2.1, outgoing.2.1]

/-- Finite reordering preserves the sum of the supplied original rational samples. -/
private theorem sum_perm {first last : List Rational} (permuted : List.Perm first last) : first.sum = last.sum := by
  induction permuted with
  | nil => rfl
  | cons value _ kept => exact congrArg (value + ·) kept
  | swap first last tail =>
      change last + (first + tail.sum) = first + (last + tail.sum)
      ring1
  | trans _ _ first last => exact first.trans last

/-- Compare the complete smooth and corner readings on two matched actual exterior words. -/
public theorem sums_agree (before : Samples left connection grid clock) (after : Samples right connection grid clock)
    (slots : Bijection first.triangulation.boundary.length last.triangulation.boundary.length)
    (curves : ∀ index time, 0 ≤ time → time ≤ 1 →
      first.boundaryCurve index time = last.boundaryCurve (slots.forward index) time)
    (ordered : ∀ index, slots.forward (left.boundary.traversal.forward index) =
      right.boundary.traversal.forward (slots.forward index)) :
    (List.ofFn before.smooth.get).sum = (List.ofFn after.smooth.get).sum ∧
      (List.ofFn before.corners.get).sum = (List.ofFn after.corners.get).sum := by
  have each := before.agrees after slots curves ordered
  exact ⟨(congrArg List.sum (Purelib.Data.List.OfFn.Basic.ofFn_congr (fun i => (each i).1))).trans
      (sum_perm (slots.ofFn_perm after.smooth.get)),
    (congrArg List.sum (Purelib.Data.List.OfFn.Basic.ofFn_congr (fun i => (each i).2))).trans
      (sum_perm (slots.ofFn_perm after.corners.get))⟩

end BoundaryJets.Samples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
