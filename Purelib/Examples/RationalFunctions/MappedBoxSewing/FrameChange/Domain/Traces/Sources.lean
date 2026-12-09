module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces

public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Turning.Clearance
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
public import Purelib.Data.Rat.List.Minimum
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic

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
namespace Traces
namespace Sources
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
/-- The actual retained composed quotient curves have their original constant denominator table. -/
private theorem denominator (side : Fin 4) : (retained.get side).output.horizontal.curve.denominator = ⟨[1]⟩ := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
/-- The same quotient denominator reads one at every actual source parameter. -/
public theorem denominator_value (side : Fin 4) (time : Rational) :
    (retained.get side).output.horizontal.curve.denominatorAt time = 1 := by
  dsimp only [RationalCurve.denominatorAt]
  rewrite [denominator]
  change (0 : Canonical) * _ + 1 = 1
  rewrite [Purelib.Data.Gaussian.Basic.zero_mul, Purelib.Data.Gaussian.Basic.zero_add]
  rfl
/-- The full physical trace quadrance is its actual positive stereographic radius squared. -/
private theorem point_normSq (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((retained.get side).output.horizontal.curve.point time).normSq =
      (((sourcePoints time).get side).y ^ 2 + 1) ^ 2 := by
  rewrite [point_value side time lower upper]
  dsimp only [Canonical.normSq]
  ring1
/-- The actual physical trace quadrance is uniformly at least one throughout every retained unit side. -/
private theorem point_lower (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ ((retained.get side).output.horizontal.curve.point time).normSq := by
  rewrite [point_normSq side time lower upper]
  have first : (1 : Rational) ≤ ((sourcePoints time).get side).y ^ 2 + 1 :=
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct ((sourcePoints time).get side).y)
      (Basic.le_refl 1)).trans_eq (by ring1)
  exact (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) first 2).trans_eq (by ring1)
/-- Every retained output edge keeps the genuine original unit parameter endpoints. -/
public theorem proper (side : Fin 4) :
    (retained.get side).output.outputPrepared.edge.start < (retained.get side).output.outputPrepared.edge.stop := by
  rewrite [(retained.get side).output.outputPrepared.edge_start, (retained.get side).output.outputPrepared.edge_stop]
  decide
/-- The original prepared-curve clearance constructor consumes genuine denominator and physical quadrance floors.
Both floors are derived from the same retained trace tables and whole-side
geometry. No proposed scan, endpoint interpolation or winding is supplied.
-/
private def clearances : DependentVector (fun side => Certificate
    (retained.get side).output.outputPrepared.edge.realPart (retained.get side).output.outputPrepared.edge.imagPart
    ⟨0, 1, by decide⟩) := .ofFn fun side =>
  (retained.get side).output.outputPrepared.clearance ⟨0, 1, by decide⟩ 1 1 (by decide) (by decide)
    (fun time inside => by
      rewrite [output_curve_original]
      exact defined side time inside.1 inside.2)
    (fun time _ => by
      rewrite [output_curve_original, denominator_value]
      change (1 : Rational) ≤ 1
      exact Basic.le_refl 1)
    (fun time inside => by
      rewrite [output_curve_original]
      exact point_lower side time inside.1 inside.2)
/-- Equal actual scalar endpoints retain the same closed unit bounds. -/
public theorem interval_original {first last : Rational} (valid : first ≤ last)
    (firstOriginal : first = 0) (lastOriginal : last = 1) :
    (⟨first, last, valid⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩ := by
  cases firstOriginal
  cases lastOriginal
  rfl
/-- The same retained clearance is viewed at the actual original prepared edge's equal endpoint interval. -/
public def edgeClearance (side : Fin 4) : Certificate
    (retained.get side).output.outputPrepared.edge.realPart (retained.get side).output.outputPrepared.edge.imagPart
    ⟨(retained.get side).output.outputPrepared.edge.start, (retained.get side).output.outputPrepared.edge.stop,
      (proper side).le⟩ := by
  have same := interval_original (proper side).le
    (retained.get side).output.outputPrepared.edge_start (retained.get side).output.outputPrepared.edge_stop
  exact same.symm ▸ clearances.get side
/-- Independently scan every same actual retained frame curve from its derived whole-side polynomial clearance. -/
@[expose]
public def scans : DependentVector (fun side => Winding.Comparison (retained.get side).output.outputPrepared.edge 1) :=
  .ofFn fun side => Winding.Comparison.ofClearance (retained.get side).output.outputPrepared.edge
    (by decide) (proper side) (edgeClearance side)
/-- Each independent trace scanner retains exactly the original whole unit parameter interval. -/
public theorem scan_interval (side : Fin 4) : (scans.get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [scans]
  rewrite [DependentVector.ofFn_get]
  change (⟨(retained.get side).output.outputPrepared.edge.start, (retained.get side).output.outputPrepared.edge.stop,
    (proper side).le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩
  exact interval_original (proper side).le
    (retained.get side).output.outputPrepared.edge_start (retained.get side).output.outputPrepared.edge_stop
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Geometric
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
/-- Adopt every actual scanner cover at its proved equal original unit interval without reconstructing a cover. -/
@[expose]
public def covers :
    DependentVector (fun side => Cover (retained.get side).output.outputPrepared.edge ⟨0, 1, by decide⟩) :=
  .ofFn fun side => scan_interval side ▸ (scans.get side).traversal.cover
/-- Materialize each complete original strict-leaf word once from that same saved cover. -/
@[expose] public def leaves :
    DependentVector (fun side => List (Cover.Leaf (retained.get side).output.outputPrepared.edge)) :=
  .ofFn fun side => (covers.get side).leaves
/-- The retained leaf word is exactly the original saved cover's exhaustive ordered list. -/
public theorem leaves_original (side : Fin 4) : leaves.get side = (covers.get side).leaves :=
  DependentVector.ofFn_get _ side
/-- Materialize actual physical leaf intervals once, retaining each cover's exact occurrence order. -/
@[expose] public def physical : DependentVector (fun side => VectorData Partition.Interval (leaves.get side).length) :=
  .ofFn fun side =>
    let entries := leaves.get side
    vectorOfFn fun index => (entries[index.val]'index.isLt).interval
/-- Every retained physical interval reads its same original strict leaf. -/
public theorem physical_original (side : Fin 4) (index : Fin (leaves.get side).length) :
    (physical.get side) index = ((leaves.get side)[index.val]'index.isLt).interval := by
  dsimp only [physical]
  rewrite [DependentVector.ofFn_get]
  exact vectorOfFn_apply _ index
/-- Bound each actual cleared real coordinate once on its original whole unit side. -/
@[expose] public def realBounds : VectorData Horner 4 := vectorOfFn fun side =>
  Lipschitz.denseHornerSqBounds (retained.get side).output.outputPrepared.edge.realPart ⟨0, 1, by decide⟩
/-- Bound each actual cleared imaginary coordinate once on the same whole unit side. -/
@[expose] public def imaginaryBounds : VectorData Horner 4 := vectorOfFn fun side =>
  Lipschitz.denseHornerSqBounds (retained.get side).output.outputPrepared.edge.imagPart ⟨0, 1, by decide⟩
/-- Bound each original retained real partial table without differentiating that edge again. -/
@[expose] public def realDerivativeBounds : VectorData Horner 4 := vectorOfFn fun side =>
  Lipschitz.denseHornerSqBounds ((retained.get side).output.edgePartials.get 0) ⟨0, 1, by decide⟩
/-- Bound each original retained imaginary partial table without differentiating that edge again. -/
@[expose] public def imaginaryDerivativeBounds : VectorData Horner 4 := vectorOfFn fun side =>
  Lipschitz.denseHornerSqBounds ((retained.get side).output.edgePartials.get 1) ⟨0, 1, by decide⟩
/-- Retain the actual ordered strict-coordinate norm floors of each original cover. -/
@[expose] public def floors : VectorData (List Rational) 4 := vectorOfFn fun side =>
  (leaves.get side).map (fun leaf => leaf.2.pivotCertificate.squaredFloor)
/-- The retained floor list reads the same saved original cover leaves without materializing them again. -/
private theorem floors_original (side : Fin 4) : floors.get side =
    (covers.get side).leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor) := by
  dsimp only [floors]
  rewrite [vectorOfFn_apply]
  exact congrArg (fun entries : List (Cover.Leaf (retained.get side).output.outputPrepared.edge) =>
    entries.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)) (leaves_original side)
/-- Retain each actual whole norm floor derived from its same positive strict-leaf certificates. -/
@[expose] public def minima : VectorData Rational 4 := vectorOfFn fun side => Minimum.positiveMinimum (floors.get side)
/-- Construct each original raw angular expression once from the same retained edge and its stored partials. -/
@[expose] public def raw : VectorData RationalPolynomial 4 := vectorOfFn fun side =>
  (retained.get side).output.outputPrepared.turningExpression (retained.get side).output.edgePartials 1
/-- Retain one genuine whole norm reciprocal outside each whole and leaf source callback. -/
private def reciprocals : VectorData Rational 4 := vectorOfFn fun side =>
  ((realBounds.get side).value + (imaginaryBounds.get side).value)⁻¹
/-- Retain each original contraction block outside that cover's source-entry builders. -/
private def blocks : VectorData Nat 4 := vectorOfFn fun side =>
  Contraction.block (minima.get side) ((realBounds.get side).value + (imaginaryBounds.get side).value)
/-- The exact original bank type retains each physical curve, cover, occurrence word and genuine bound cache. -/
@[expose] public def Bank (side : Fin 4) : Type 1 :=
  CoverSources (retained.get side).output.outputPrepared ⟨0, 1, by decide⟩ (covers.get side) (leaves.get side)
    (fun index => (physical.get side) index) (raw.get side) (minima.get side)
    ((realBounds.get side).value + (imaginaryBounds.get side).value)
    (((realBounds.get side).value + (imaginaryBounds.get side).value) *
      ((realDerivativeBounds.get side).value + (imaginaryDerivativeBounds.get side).value))
/-- Construct only the missing original whole and leaf source caches from actual retained scan and Horner banks. -/
public def prepare (side : Fin 4) : Bank side :=
  CoverSources.prepare (retained.get side).output.outputPrepared ⟨0, 1, by decide⟩
    (covers.get side) (leaves.get side) (leaves_original side)
    (fun index => (physical.get side) index) (physical_original side) (retained.get side).output.edgePartials
    (realBounds.get side) (imaginaryBounds.get side) (realDerivativeBounds.get side)
    (imaginaryDerivativeBounds.get side) (vectorOfFn_apply _ side) (vectorOfFn_apply _ side)
    (vectorOfFn_apply _ side) (vectorOfFn_apply _ side)
    (by exact ⟨Basic.le_refl _, by decide⟩) (by exact ⟨by decide, Basic.le_refl _⟩)
    (floors.get side) (floors_original side) (minima.get side) (vectorOfFn_apply _ side)
    (raw.get side) (vectorOfFn_apply _ side) (reciprocals.get side) (vectorOfFn_apply _ side)
    (blocks.get side) (vectorOfFn_apply _ side)
/-- Retain the actual four original whole/leaf source constructions outside every observation comparison. -/
@[expose] public def banks : DependentVector Bank := .ofFn prepare
/-- Each original whole source program genuinely admits its same retained physical trace coefficient. -/
public theorem whole_admitted (side : Fin 4) : (banks.get side).whole.program.Admits
    ((retained.get side).output.outputPrepared.turningCoefficient 1) :=
  (banks.get side).whole_admitted
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (retained.get side).output.edgePartials (retained.get side).output.edgePartials_eq
    (vectorOfFn_apply _ side) (by
      intro time lower upper
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
      rewrite [output_curve_original]
      exact defined side time lower upper)
/-- Retain the missing original singleton geometric view of the already saved zero program once. -/
public def zeroGeometric := ordinaryProgram.geometric
/-- Retain the missing original singleton geometric view of the already saved reversed kernel program once. -/
public def reversedGeometric := reverseKernelProgram.geometric
/-- Preserve all four ordered old angular occurrences, reusing the original forward-kernel geometry unchanged. -/
@[expose] public def angularGeometric : VectorData GeometricApproximation 4 :=
  .cons zeroGeometric (.cons movingKernelGeometric (.cons zeroGeometric (.cons reversedGeometric .nil)))
/-- Every supplied angular geometry retains its same original zero, forward or genuinely reversed program. -/
public theorem angular_geometric_original (side : Fin 4) :
    angularGeometric.get side = (angularPrograms.get side).geometric := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl
/-- Retain each newly constructed original whole-source geometry once before comparing its saved output. -/
@[expose] public def sourceGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun side =>
  (banks.get side).whole.program.geometric
/-- Both saved outputs acquire the same physical meaning from genuine independent original program admissions.
The original moving-frame heads and true zero/forward/reverse program
geometries remain retained inputs. The new source bank owns its actual raw
coefficient tables, models and saved whole output. Finite FTC estimates
compare both observations; no desired source or period equation is input.
-/
@[expose] public def comparisons : DependentVector (fun side => Equivalence.NamedEquivalent
    (angularObservations.get side).name (banks.get side).output.name) := .ofFn fun side =>
  (turning_admitted side).output_equivalent_ofObservations (whole_admitted side)
    (angularObservations.get side) (banks.get side).output (angular_observation_original side)
    (banks.get side).output_original (angularGeometric.get side) (sourceGeometric.get side)
    (angular_geometric_original side) (vectorOfFn_apply _ side)

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
