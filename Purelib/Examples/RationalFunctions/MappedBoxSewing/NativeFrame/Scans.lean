module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side

import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Scans

open Jacobian.Boundary.PhysicalSources
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison quarterPhase)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

/-- The actual phase-scaled physical curve retains its original unit denominator throughout the whole parameter line. -/
public theorem denominator (side : Fin 4) (time : Rational) : (Source.curves.get side).denominatorAt time = 1 :=
  (congrArg (fun curve : RationalCurve => curve.denominatorAt time) (Source.curve_original side)).trans
    ((show ((Side.curves.get side).scale (Source.factors.get (Source.face side))).denominatorAt time =
      (Side.curves.get side).denominatorAt time from rfl).trans
        ((congrArg (fun curve : RationalCurve => curve.denominatorAt time) (Side.curve_original side)).trans
          (Line.segment_denominator _ _ _)))

/-- The retained source curves read their true full moving physical tangent coordinates at every original parameter. -/
public theorem original_point (side : Fin 4) (time : Rational) :
    (Side.curves.get side).point time =
      ((VectorData.cons (⟨1, 0⟩ : Canonical) (.cons ⟨-4 * time, 4⟩
        (.cons ⟨0, -2⟩ (.cons ⟨2 * (1 - time), -2⟩ .nil)))).get side) := by
  have actual := Source.original_position side time
  dsimp only at actual
  rewrite [Jacobian.jacobian_value, source_point, source_tangent] at actual
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    apply actual.trans
    apply Canonical.ext
    all_goals
      dsimp only [sourcePoints, sourceVelocities, VectorData.get, Point.Vector.transform]
      simp only [-eq_self, -iff_self, Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
      ring1

/-- Every actual physical tangent curve has a genuine uniform squared-norm floor independent of a scan conclusion. -/
private theorem original_lower (side : Fin 4) (time : Rational) :
    1 ≤ ((Side.curves.get side).point time).normSq := by
  rewrite [original_point]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals dsimp only [VectorData.get, Canonical.normSq]
  · change (1 : Rational) ≤ 1
    decide
  · change (1 : Rational) ≤ (-4 * time) * (-4 * time) + 16
    have square : (0 : Rational) ≤ (-4 * time) * (-4 * time) :=
      (Arithmetic.sq_nonneg_direct (-4 * time)).trans_eq (by ring1)
    exact (by decide : (1 : Rational) ≤ 16).trans
      ((show (16 : Rational) = 0 + 16 by decide).trans_le
        (Arithmetic.add_le_add_direct square (Basic.le_refl 16)))
  · change (1 : Rational) ≤ 4
    decide
  · change (1 : Rational) ≤ (2 * (1 - time)) * (2 * (1 - time)) + 4
    have square : (0 : Rational) ≤ (2 * (1 - time)) * (2 * (1 - time)) :=
      (Arithmetic.sq_nonneg_direct (2 * (1 - time))).trans_eq (by ring1)
    exact (by decide : (1 : Rational) ≤ 4).trans
      ((show (4 : Rational) = 0 + 4 by decide).trans_le
        (Arithmetic.add_le_add_direct square (Basic.le_refl 4)))

/-- The same original face phase keeps its actual positive squared norm five or one. -/
private theorem factor_norm (face : Fin 2) : (Source.factors.get face).normSq =
    if face.val = 0 then 5 else 1 := by
  have actual := congrArg (fun pair : Pair Rational 1 => pair.re * pair.re + pair.im * pair.im)
    ((Source.factor_original face).trans (phase_value face))
  change (Source.factors.get face).normSq = _ at actual
  by_cases first : face.val = 0
  · rewrite [ite_eq_left first] at actual ⊢
    exact actual.trans (by decide)
  · rewrite [ite_eq_right first] at actual ⊢
    exact actual.trans (by decide)

/-- The retained phase is quantitatively bounded away from zero in its same physical norm. -/
private theorem factor_lower (face : Fin 2) : 1 ≤ (Source.factors.get face).normSq := by
  rewrite [factor_norm]
  by_cases first : face.val = 0
  · rewrite [ite_eq_left first]
    decide
  · rewrite [ite_eq_right first]
    exact Basic.le_refl 1

/-- The whole phase-scaled curve has a genuine quantitative floor from its physical vector and phase data. -/
private theorem point_lower (side : Fin 4) (time : Rational) :
    1 ≤ ((Source.curves.get side).point time).normSq := by
  have scaled := (congrArg (fun curve : RationalCurve => curve.point time) (Source.curve_original side)).trans
    ((Side.curves.get side).scale_point _ time)
  have reading := (congrArg Canonical.normSq scaled).trans (Canonical.normSq_mul _ _)
  have bound := Arithmetic.mul_le_mul_direct (factor_lower (Source.face side)) (original_lower side time)
    (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans (factor_lower (Source.face side)))
  exact (show (1 : Rational) = 1 * 1 by decide).trans_le (bound.trans_eq reading.symm)

/-- Each actual new preparation keeps its true original unit interval orientation. -/
public theorem proper (side : Fin 4) :
    (Source.preparations.get side).edge.start < (Source.preparations.get side).edge.stop :=
  ((Source.preparations.get side).edge_start).trans_lt
    ((by decide : (0 : Rational) < 1).trans_eq (Source.preparations.get side).edge_stop.symm)

/-- The exact clearance family retains the same original preparation, edge and bounded interval. -/
@[expose] public def Clearance (side : Fin 4) (interval : Interval.Bounds) : Type :=
  Certificate (Source.preparations.get side).edge.realPart (Source.preparations.get side).edge.imagPart interval

/-- Compute only the missing four genuine quantitative clearances of the actual native-frame source curves once. -/
private def clearances : DependentVector fun side : Fin 4 => Clearance side ⟨0, 1, by decide⟩ := .ofFn fun side =>
  (Source.preparations.get side).clearance ⟨0, 1, by decide⟩ 1 1 (by decide) (by decide)
    (fun time _ => by
      intro zero
      exact (by decide : (1 : Canonical) ≠ 0) ((denominator side time).symm.trans zero))
    (fun time _ => (Basic.le_refl 1).trans_eq
      ((congrArg Canonical.normSq (denominator side time)).trans (by decide : (1 : Canonical).normSq = 1)).symm)
    (fun time _ => point_lower side time)

/-- A pure index transport keeps the same complete retained quantitative clearance payload. -/
public def edgeClearance (side : Fin 4) : Clearance side
    ⟨(Source.preparations.get side).edge.start, (Source.preparations.get side).edge.stop, (proper side).le⟩ :=
  Eq.ndrec (motive := Clearance side) (clearances.get side)
    (Traces.Sources.interval_original (proper side).le
      (Source.preparations.get side).edge_start (Source.preparations.get side).edge_stop).symm

/-- Scan each phase-scaled source curve once with its own original cuts, cover and normalization caches. -/
@[expose] public def scans : DependentVector fun side : Fin 4 => Comparison (Source.preparations.get side).edge 1 :=
  .ofFn fun side => Comparison.scan (Source.preparations.get side).edge (by decide)
    (proper side) (edgeClearance side)

/-- Each retained comparison is exactly the same complete original scan constructor on its actual prepared edge. -/
private theorem scan_original (side : Fin 4) : scans.get side =
    Comparison.scan (Source.preparations.get side).edge (by decide) (proper side) (edgeClearance side) :=
  DependentVector.ofFn_get _ side

/-- The same independent native-frame scan has its exact original unit interval. -/
public theorem scan_interval (side : Fin 4) : (scans.get side).interval = ⟨0, 1, by decide⟩ := by
  apply (congrArg Comparison.interval (scan_original side)).trans
  change (⟨(Source.preparations.get side).edge.start, (Source.preparations.get side).edge.stop,
    (proper side).le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩
  exact Traces.Sources.interval_original (proper side).le
    (Source.preparations.get side).edge_start (Source.preparations.get side).edge_stop

/-- The same actual denominator equation supplies its genuine whole-curve domain at every parameter. -/
public theorem defined (side : Fin 4) (time : Rational) : (Source.curves.get side).denominatorAt time ≠ 0 := by
  intro zero
  exact (by decide : (1 : Canonical) ≠ 0) ((denominator side time).symm.trans zero)

/-- A supplied actual scan sample keeps its own normalization of the same retained quotient position. -/
private theorem sample_value (side : Fin 4) (time : Rational)
    (sample : Path.Sample (Source.preparations.get side).edge 1 time) :
    sample.direction.value = Direction.normalizedPair ((Source.preparations.get side).position 1 time) :=
  (congrArg Direction.value sample.direction_eq).symm.trans
    ((Source.preparations.get side).normalized_sample 1 time sample (defined side time))

/-- The original independently computed first sample retains the actual full normalized initial curve point. -/
public theorem initial_value (side : Fin 4) :
    (scans.get side).traversal.initial.direction.value =
      Direction.normalizedPair ((Source.preparations.get side).position 1 0) :=
  (sample_value side (scans.get side).interval.lower (scans.get side).traversal.initial).trans
    (congrArg (fun time : Rational => Direction.normalizedPair ((Source.preparations.get side).position 1 time))
      (congrArg Interval.Bounds.lower (scan_interval side)))

/-- The same independently computed final sample keeps its actual full normalized terminal curve point. -/
public theorem terminal_value (side : Fin 4) :
    (scans.get side).traversal.terminal.direction.value =
      Direction.normalizedPair ((Source.preparations.get side).position 1 1) :=
  (sample_value side (scans.get side).interval.upper (scans.get side).traversal.terminal).trans
    (congrArg (fun time : Rational => Direction.normalizedPair ((Source.preparations.get side).position 1 time))
      (congrArg Interval.Bounds.upper (scan_interval side)))

/-- The SAME new scanner retains both positive-cut endpoint phases and its independent full raw-four reading. -/
private theorem raw_reading (side : Fin 4) :
    (Source.preparations.get side).edge.doubledWinding =
      quarterPhase (Source.preparations.get side).edge 1 -
        quarterPhase (Source.preparations.get side).edge 0 + 4 * (scans.get side).traversal.crossings := by
  have actual := (scans.get side).raw_eq
  rewrite [(Source.preparations.get side).edge_start, (Source.preparations.get side).edge_stop] at actual
  exact actual

end Jacobian.Boundary.SurfaceReference.NativeFrame.Scans

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
