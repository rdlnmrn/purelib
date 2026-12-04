module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgramme

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Dense.Evaluation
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
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Data.Rat (Interval)

open Jacobian.Boundary.PhysicalSources

/-- Reuse the exact retained two occurrence indices for the genuinely shifted native face. -/
public abbrev shifted := Corners.Radial.Programme.shifted

/-- Retain only the missing actual phase-scaled physical side endpoint pairs outside every source callback. -/
@[expose] public def endpoints : VectorData (Canonical × Canonical) 2 := vectorOfFn fun entry =>
  let pair := Side.endpoints.get (shifted.get entry)
  let phase := Source.factors.get (Source.face (shifted.get entry))
  (phase * pair.1, phase * pair.2)

/-- The same original physical endpoint tuples and face phase determine both complete shifted affine pairs. -/
private theorem endpoints_value (entry : Fin 2) : endpoints.get entry =
    (VectorData.cons ((⟨-4, -2⟩ : Canonical), (⟨-4, -2⟩ : Canonical))
      (.cons (⟨-2, -6⟩, ⟨-4, -2⟩) .nil)).get entry := by
  dsimp only [endpoints]
  rewrite [vectorOfFn_apply, Normalized.side_points, Endpoints.face_value, Endpoints.factor_value]
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  all_goals decide

/-- The moving side retains its complete full affine-curve identity in the original coefficient representation. -/
public theorem moving_curve : Source.curves.get 3 =
    Line.segment (endpoints.get 1).1 (endpoints.get 1).2 := by
  rewrite [Source.curve_original, Side.curve_original, Normalized.side_points,
    Endpoints.face_value, Endpoints.factor_value, endpoints_value]
  rfl

/-- Read the complete same native preparation without replacing its original Gaussian coefficient tables. -/
public abbrev prepared (entry : Fin 2) := Source.preparations.get (shifted.get entry)

/-- Retain the actual complete independent native scans in the same two original occurrence positions. -/
@[expose] public def scans : DependentVector fun entry : Fin 2 => Comparison (prepared entry).edge 1 :=
  .ofFn fun entry => Scans.scans.get (shifted.get entry)

/-- Unit denominator evidence derives the full affine edge value while preserving the original coordinate tables. -/
private theorem value (entry : Fin 2) (time : Rational) : Path.value (prepared entry).edge 1 time =
    (⟨(endpoints.get entry).1.re + time * ((endpoints.get entry).2.re - (endpoints.get entry).1.re),
      (endpoints.get entry).1.im +
        time * ((endpoints.get entry).2.im - (endpoints.get entry).1.im)⟩ : Pair Rational 1) := by
  have actual := (prepared entry).value_eq 1 time (Scans.defined (shifted.get entry) time)
  rewrite [Scans.denominator] at actual
  have unitNorm : (1 : Canonical).normSq = 1 := by decide
  rewrite [unitNorm] at actual
  have point : (prepared entry).position 1 time =
      (⟨(endpoints.get entry).1.re + time * ((endpoints.get entry).2.re - (endpoints.get entry).1.re),
        (endpoints.get entry).1.im +
        time * ((endpoints.get entry).2.im - (endpoints.get entry).1.im)⟩ : Pair Rational 1) := by
    change (⟨((Source.curves.get (shifted.get entry)).point time).re,
      ((Source.curves.get (shifted.get entry)).point time).im⟩ : Pair Rational 1) = _
    rewrite [Endpoints.point_value, endpoints_value]
    have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
    rcases cases entry with rfl | rfl
    all_goals dsimp only [shifted, Corners.Radial.Programme.shifted, VectorData.get]
    all_goals apply Pair.ext
    all_goals change (show Rational from _) = _
    all_goals ring1
  exact actual.trans ((congrArg (Pair.scale 1) point).trans (Pair.scale_one _))

/-- The actual original real edge table reads that same true affine coordinate at every parameter. -/
public theorem real (entry : Fin 2) (time : Rational) : (prepared entry).edge.realPart.eval time =
    (endpoints.get entry).1.re + time * ((endpoints.get entry).2.re - (endpoints.get entry).1.re) :=
  congrArg Pair.re (value entry time)

/-- The actual original imaginary edge table reads the same genuine affine coordinate. -/
public theorem imaginary (entry : Fin 2) (time : Rational) : (prepared entry).edge.imagPart.eval time =
    (endpoints.get entry).1.im + time * ((endpoints.get entry).2.im - (endpoints.get entry).1.im) :=
  congrArg Pair.im (value entry time)

/-- Both exact independent comparisons retain their genuine unit interval. -/
private theorem scan_interval (entry : Fin 2) : (scans.get entry).interval = ⟨0, 1, by decide⟩ :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(scans.get entry).start_eq.trans (prepared entry).edge_start,
      (scans.get entry).stop_eq.trans (prepared entry).edge_stop⟩

/-- The exact same original raw scanner retains its full signed count after the preparation-index view. -/
private theorem scan_crossings (entry : Fin 2) : (scans.get entry).traversal.crossings =
    (Scans.scans.get (shifted.get entry)).traversal.crossings := by
  dsimp only [scans]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Whole affine point evidence derives strict real-coordinate products, including the stationary side. -/
public theorem products (entry : Fin 2) : (scans.get entry).CoordinateProducts false := by
  intro time inside
  have first : (scans.get entry).interval.lower = 0 :=
    congrArg Interval.Bounds.lower (scan_interval entry)
  have lower : 0 ≤ time := first.symm.trans_le inside.1
  change 0 < (prepared entry).edge.realPart.eval (scans.get entry).interval.lower *
    (prepared entry).edge.realPart.eval time
  rewrite [first, real, real, endpoints_value]
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  · have same : (-4 + (0 : Rational) * (-4 - -4)) * (-4 + time * (-4 - -4)) = 16 := by ring1
    exact (by decide : (0 : Rational) < 16).trans_eq same.symm
  · have scaled : (0 : Rational) ≤ 4 * time := Arithmetic.mul_nonneg_direct (by decide) lower
    have bound : (4 : Rational) ≤ 4 + 4 * time :=
      (show (4 : Rational) = 4 + 0 by decide).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl 4) scaled)
    have same : (-2 + (0 : Rational) * (-4 - -2)) * (-2 + time * (-4 - -2)) = 4 + 4 * time := by ring1
    exact ((by decide : (0 : Rational) < 4).trans_le bound).trans_eq same.symm

/-- Normalize only the two missing genuine native side segments from their same signed original scans. -/
@[expose] public def segments : DependentVector fun entry : Fin 2 =>
    Segment (scans.get entry).traversal.initial.direction (scans.get entry).traversal.turn := .ofFn fun entry =>
  Segment.ofAffineComparison (scans.get entry) (endpoints.get entry).1 (endpoints.get entry).2
    (real entry) (imaginary entry)
    (prepared entry).edge_start (prepared entry).edge_stop false (products entry)

/-- Each normalized segment retains its actual original raw terminal direction. -/
public theorem product_original (entry : Fin 2) : (segments.get entry).product =
    (scans.get entry).traversal.terminal.direction := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofAffineComparison_product _ _ _ _ _ _ _ _ _

/-- The compact exact source type retains the same original normalized segment and all scanner indices. -/
@[expose] public def Source (entry : Fin 2) := Segment.Sources (segments.get entry)

/-- Build only the two genuinely missing complete radial source tuples, retaining all existing raw scan parents. -/
@[expose] public def sources : DependentVector Source := .ofFn fun entry => Segment.sources (segments.get entry)

/-- Each same normalized source independently reads the actual original native side scanner count. -/
public theorem source_crossings (entry : Fin 2) : (sources.get entry).comparison.traversal.crossings =
    (Scans.scans.get (shifted.get entry)).traversal.crossings :=
  (Segment.Sources.crossings_eq (scans.get entry) (segments.get entry) (sources.get entry)).trans
    (scan_crossings entry)

end Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
