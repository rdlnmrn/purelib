module

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources

import Purelib.Topology.Chain.PathBoundary
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Anchored
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Cell
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Admission
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.RationalFunctions.Curve.Logarithm.Angular
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Sample
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Partition.Affine.Normalization
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Resolution
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Integration.Path.Primitive
import Purelib.Integration.Program.Gaussian.Approximation
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.RationalFunctions.Curve.Logarithm
import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Original reanchored logarithm on a complete circle quarter

The three exact source intervals retain successive original anchored
outputs. Their actual source-stage integration programs form one original
primitive path, with original quotient differentials and cached cells.
The terminal axis is reached without extending the local source disk.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Circle

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Periods
open Purelib.Data.List.OfFn.Basic
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.List
open Purelib.Geometry.Rational
open Purelib.Data.Vector.Basic
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Projective
open Purelib.Topology.Chain

/-- The original seed is the retained unit anchor at the same actual zero-parameter circle point. -/
private def seed : Chart.Anchored.AnchoredChart
    (CoherentNamed.Coherence.exact ((Circle.circle 1).point 0)) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- The first actual source chart reaches the original one-third circle parameter. -/
private def first : Chart.Anchored.AnchoredChart
    (CoherentNamed.Coherence.exact ((Circle.circle 1).point (1 / 3))) :=
  Circle.Logarithm.reanchorAt 1 (by decide) 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide) seed

/-- The second actual source chart retains the first output and reaches the original two-thirds cut. -/
private def middle : Chart.Anchored.AnchoredChart
    (CoherentNamed.Coherence.exact ((Circle.circle 1).point (2 / 3))) :=
  Circle.Logarithm.reanchorAt 1 (by decide) (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide) first

/-- The last actual source chart reaches the terminal imaginary axis while retaining the preceding output. -/
private def terminal : Chart.Anchored.AnchoredChart
    (CoherentNamed.Coherence.exact ((Circle.circle 1).point 1)) :=
  Circle.Logarithm.reanchorAt 1 (by decide) (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide) middle

/-- Cache the first original affine source coordinate once. -/
private def firstCoordinate := Spatial.Coordinate.build 0
  (Reconstruction.exactReducedValue ((Circle.circle 1).point (1 / 3)) first.chart)

/-- Cache the middle original affine source coordinate once. -/
private def middleCoordinate := Spatial.Coordinate.build 0
  (Reconstruction.exactReducedValue ((Circle.circle 1).point (2 / 3)) middle.chart)

/-- Cache the terminal original affine source coordinate once. -/
private def terminalCoordinate := Spatial.Coordinate.build 0
  (Reconstruction.exactReducedValue ((Circle.circle 1).point 1) terminal.chart)

/-- The first source-stage family supplies its original derivative and cell caches. -/
private def firstStages (depth : Nat) := Local.Primitive.Stage.build firstCoordinate depth

/-- The middle source-stage family supplies its original derivative and cell caches. -/
private def middleStages (depth : Nat) := Local.Primitive.Stage.build middleCoordinate depth

/-- The last source-stage family supplies its original derivative and cell caches. -/
private def terminalStages (depth : Nat) := Local.Primitive.Stage.build terminalCoordinate depth

/-- The first edge consumes its supplied actual source stages. -/
private def firstEdge := Circle.Logarithm.edgeAt 1 (by decide) 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide)
    seed first rfl firstStages

/-- The middle edge retains the preceding original output as its starting branch. -/
private def middleEdge :=
  Circle.Logarithm.edgeAt 1 (by decide) (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide)
    first middle rfl middleStages

/-- The terminal edge retains the middle original output and its supplied terminal cells. -/
private def terminalEdge :=
  Circle.Logarithm.edgeAt 1 (by decide) (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide)
    middle terminal rfl terminalStages

/-- The complete original quarter is an ordered path of the same three supplied primitive edges. -/
private def quarter : PrimitivePath seed.output terminal.output :=
  .cons firstEdge (.cons middleEdge (.cons terminalEdge (.nil terminal.output)))

/-- The actual quarter endpoint is the exact starting point of the next original rotated circle. -/
private theorem nextPoint : (Circle.circle 1).point 1 =
    (Circle.circle Gaussian.Constants.imaginaryUnit).point 0 := by
  rw [Circle.circle_point_one, Circle.circle_point_zero, Gaussian.Basic.one_mul]

/-- The next original quarter adopts the preceding complete chart at its equal actual input point. -/
private def nextSeed := terminal.castExact nextPoint

/-- The endpoint adoption keeps the original chart cache and its exact original anchored output. -/
theorem original_next_cache : HEq nextSeed.chart terminal.chart ∧ nextSeed.output = terminal.output :=
  ⟨terminal.castExact_chart nextPoint, terminal.castExact_output nextPoint⟩

/-- The original quarter path is adopted at the next circle's retained source output without rebuilding its cells. -/
private def continuedQuarter : PrimitivePath seed.output nextSeed.output :=
  quarter.castEndpoints rfl original_next_cache.2.symm

/-- Equal original endpoint adoption leaves the genuine ordered source integral output unchanged. -/
theorem original_next_integral : continuedQuarter.integralSum = quarter.integralSum :=
  quarter.castEndpoints_integralSum rfl original_next_cache.2.symm

/-- The original retained quarter path has the genuine anchored endpoint-increment interpretation. -/
def original_quarter_FTC : Equivalence.NamedEquivalent quarter.integralSum.name
    (primitiveDifference seed.output terminal.output).name :=
  quarter.integralSum_eq_difference

/-- Each new original chart adopts the immediately preceding actual output as its correction. -/
theorem original_corrections : first.chart.correction = seed.output.name ∧
    middle.chart.correction = first.output.name ∧ terminal.chart.correction = middle.output.name :=
  ⟨Circle.Logarithm.reanchorAt_correction 1 (by decide) 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide) seed,
    Circle.Logarithm.reanchorAt_correction 1 (by decide) (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide)
      first,
    Circle.Logarithm.reanchorAt_correction 1 (by decide) (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide) middle⟩

/-- All three actual local source inputs stay inside the retained disk. -/
theorem original_reductions :
    Reconstruction.exactReducedValue ((Circle.circle 1).point (1 / 3)) first.chart =
      (⟨0, 1 / 3⟩ : Canonical) ∧
    Reconstruction.exactReducedValue ((Circle.circle 1).point (2 / 3)) middle.chart =
      (⟨0, 3 / 11⟩ : Canonical) ∧
    Reconstruction.exactReducedValue ((Circle.circle 1).point 1) terminal.chart =
      (⟨0, 1 / 5⟩ : Canonical) :=
  ⟨Circle.Logarithm.reanchorAt_reduced 1 (by decide) 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide) seed,
    Circle.Logarithm.reanchorAt_reduced 1 (by decide) (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide)
      first,
    Circle.Logarithm.reanchorAt_reduced 1 (by decide) (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide) middle⟩

/-- Every original source program reads the supplied cell cache at the same requested depth. -/
theorem original_cells (depth : Nat) : (firstEdge.program.model depth) = (firstStages depth).path ∧
    (middleEdge.program.model depth) = (middleStages depth).path ∧
    (terminalEdge.program.model depth) = (terminalStages depth).path := by
  refine ⟨?_, ?_, ?_⟩
  · exact Circle.Logarithm.edgeAt_model 1 (by decide) 0 (1 / 3) (1 / 3) (by decide) (by decide) (by decide)
      seed first rfl firstStages depth
  · exact Circle.Logarithm.edgeAt_model 1 (by decide) (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide) (by decide)
      first middle rfl middleStages depth
  · exact Circle.Logarithm.edgeAt_model 1 (by decide) (2 / 3) (1 / 5) 1 (by decide) (by decide) (by decide)
      middle terminal rfl terminalStages depth

/-- The actual terminal source cell has its independently computed finite Horner integral. -/
theorem original_terminal_integral : (terminalStages 0).pullback.model.integralSample =
    (⟨0, 2 / 5⟩ : Canonical) := by
  rw [(terminalStages 0).integralSample, original_reductions.2.2]
  rw [← Local.Polynomial.eval_localLog, ← Local.Polynomial.eval_localLog]
  have table : Local.Polynomial.localLog 0 = ⟨[0, 2]⟩ := by decide
  rw [table]
  decide

/-- The same supplied original whole-quarter preparation owns the curve differential used by the source bridge. -/
private def prepared := Turning.Prepared.ofCurve (Circle.circle 1) 0 1

/-- The source differential reads the original stored quarter tangent under the genuine fractional Jacobian. -/
theorem original_restored_eta (time : Rational) (upper : time ≤ 1 / 3) :
    Purelib.Geometry.Rational.Plane.Turn.Differential.eta
      (⟨((Circle.circle 1).point (((1 / 3) + time) / (1 - (1 / 3) * time))).re,
        ((Circle.circle 1).point (((1 / 3) + time) / (1 - (1 / 3) * time))).im⟩ :
          Purelib.Algebra.Quadratic.Pair Rational 1)
      ⟨(prepared.differential.tangent (((1 / 3) + time) / (1 - (1 / 3) * time))).re,
        (prepared.differential.tangent (((1 / 3) + time) / (1 - (1 / 3) * time))).im⟩ *
      ((Circle.Parameter.restore (1 / 3)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re =
        (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re :=
  Circle.Logarithm.restored_eta 1 (by decide) prepared.differential (1 / 3) time
    (Circle.Parameter.restore_denominator_pos (by decide) (by decide) upper).ne'

/-- The actual terminal original circle point is the imaginary axis, with no zero or missing finite endpoint. -/
theorem original_terminal_axis : (Circle.circle 1).point 1 = (⟨0, 1⟩ : Canonical) := by decide

/-- Every actual point of the retained middle source cell admits the same original stored quarter differential. -/
theorem original_whole_cell (depth : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Gaussian.Norm.Basic.normSq
      ((middleStages depth).pullback.model.displacement *
        Polynomial.Ascending.Gaussian.Evaluation.eval (middleStages depth).pullback.model.polynomial
          (Gaussian.Cast.Path.ofCoordinate parameter) -
        (⟨0, (3 / 11) * Circle.Logarithm.restoredTurning 1 prepared.differential
          (1 / 3) (parameter * (3 / 11))⟩ : Canonical)) ≤
      (3 / 11 : Rational) ^ 2 * quarterRadius 9 depth := by
  have nonnegative : 0 ≤ parameter * (3 / 11 : Rational) := Arithmetic.mul_nonneg_direct lower (by decide)
  have bounded : parameter * (3 / 11 : Rational) ≤ 1 / 3 := by
    calc
      _ ≤ 1 * (3 / 11 : Rational) := Arithmetic.mul_le_mul_of_nonneg_right_direct upper (by decide)
      _ = 3 / 11 := Rat.Fraction.Field.one_mul _
      _ ≤ 1 / 3 := by decide
  have disk : Gaussian.Norm.Basic.normSq (⟨0, parameter * (3 / 11)⟩ : Canonical) ≤ 1 / 9 := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (0 : Rational) * 0 + (parameter * (3 / 11)) * (parameter * (3 / 11)) ≤ 1 / 9
    rw [Rat.Fraction.Field.zero_mul_direct, Rat.Fraction.zero_add]
    exact (Arithmetic.mul_le_mul_direct bounded bounded nonnegative (by decide)).trans (by decide)
  have shape : (0 : Rational) + parameter * (3 / 11 - 0) = parameter * (3 / 11) := by ring1
  have guard : 1 - (1 / 3) * ((0 : Rational) + parameter * (3 / 11 - 0)) ≠ 0 := by
    rw [shape]
    exact (Circle.Parameter.restore_denominator_pos (by decide) (by decide) bounded).ne'
  have cell := Circle.Logarithm.source_cell_restored_eta (middleStages depth) 1 (by decide)
    prepared.differential (1 / 3) 0 (3 / 11) parameter rfl original_reductions.2.1 guard (shape.symm ▸ disk)
  rw [shape, show (3 / 11 : Rational) - 0 = 3 / 11 by ring1] at cell
  exact cell

/-- Retain the actual original quarter's three minus-imaginary scaled programs once. -/
private def realPrograms := quarter.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))

/-- The retained real bank is the exact ordered scaling of the same original anchored quarter. -/
private theorem realPrograms_original : realPrograms =
    (Circle.Logarithm.quarter 1 (by decide) seed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)) := rfl

/-- Materialize each actual real-program output once at its original bounded occurrence. -/
private def realObservations := vectorOfFn (fun index : Fin realPrograms.length =>
  (realPrograms[index.val]'index.isLt).output)

/-- Every retained observation reads the same original real program at its actual bounded occurrence. -/
private theorem realObservation_original (index : Fin realPrograms.length) :
    realObservations index = (realPrograms[index.val]'index.isLt).output :=
  vectorOfFn_apply _ index

/-- Retain the exact ordered observation list from the same original finite table. -/
private def realObservationList := List.ofFn (fun index : Fin realPrograms.length => realObservations index)

/-- Build the whole real output fold once from those same supplied original observations. -/
private def realOutput := Coherent.Additive.Sum.sumList realObservationList

/-- The actual cached observation fold has its same original program-word identity. -/
private theorem realOutput_original : realOutput = RefinementProgram.outputSum realPrograms := by
  have observed : realObservationList = List.ofFn (fun index : Fin realPrograms.length =>
      (realPrograms[index.val]'index.isLt).output) := ofFn_congr realObservation_original
  have original : List.ofFn (fun index : Fin realPrograms.length =>
      (realPrograms[index.val]'index.isLt).output) = realPrograms.map (fun program => program.output) :=
    (map_ofFn (function := fun index : Fin realPrograms.length => realPrograms[index.val]'index.isLt)
      (transform := fun program => program.output)).symm.trans
        (congrArg (List.map (fun program => program.output)) (ofFn_getElem realPrograms))
  exact (congrArg Coherent.Additive.Sum.sumList (observed.trans original)).trans
    (RefinementProgram.outputSum_eq_sumList realPrograms).symm

/-- Retain the same original real-word geometric sample fold once. -/
private def realGeometric := RefinementProgram.geometricSum realPrograms

/-- Retain the canonical kernel program's actual output controller once. -/
private def kernelOutput := Circle.Source.program.output

/-- The same actual three original anchored programs have the genuine kernel-source meaning. -/
private def original_kernel_source : Equivalence.NamedEquivalent kernelOutput.name realOutput.name :=
  Circle.Logarithm.quarter_source_output_equivalent 1 (by decide) seed prepared.differential
    Circle.Source.program Circle.Source.admitted realPrograms realPrograms_original
    realObservations realObservation_original
    kernelOutput realOutput realGeometric rfl realOutput_original rfl

/-- The original finite request compares the same two retained controller observations at independent starts. -/
private def original_kernel_request (leftStart rightStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  original_kernel_source.compare leftStart rightStart tolerance positive

/-- Both original starting indices survive the actual source comparison request. -/
example (leftStart rightStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    leftStart ≤ (original_kernel_request leftStart rightStart tolerance positive).leftIndex ∧
      rightStart ≤ (original_kernel_request leftStart rightStart tolerance positive).rightIndex :=
  ⟨(original_kernel_request leftStart rightStart tolerance positive).left_ge,
    (original_kernel_request leftStart rightStart tolerance positive).right_ge⟩

/-- Compare a supplied original D1 side observation with the same retained original anchored-quarter output. -/
private def diamond_original_request (source : Source 1) (side : Quadrant)
    (sourceOutput : CoherentNamed) (original : sourceOutput = (source.programs side).output)
    (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  (Circle.Logarithm.diamond_quarter_source_output_equivalent source side 1 (by decide) seed prepared.differential
    Circle.Source.program Circle.Source.admitted realPrograms realPrograms_original
    realObservations realObservation_original sourceOutput kernelOutput realOutput realGeometric
    original rfl realOutput_original rfl).compare sourceStart targetStart tolerance positive

/-- Both starting indices survive the genuine D1-to-original-logarithm finite source request. -/
example (source : Source 1) (side : Quadrant)
    (sourceOutput : CoherentNamed) (original : sourceOutput = (source.programs side).output)
    (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (diamond_original_request source side sourceOutput original
      sourceStart targetStart tolerance positive).leftIndex ∧
      targetStart ≤ (diamond_original_request source side sourceOutput original
        sourceStart targetStart tolerance positive).rightIndex :=
  ⟨(diamond_original_request source side sourceOutput original sourceStart targetStart tolerance positive).left_ge,
    (diamond_original_request source side sourceOutput original sourceStart targetStart tolerance positive).right_ge⟩

/-- Retain the original middle chart as one original physical source branch. -/
private def middleSource := BranchAt.ofChart (curve := Circle.circle 1) (1 / 3) first

/-- Retain the original middle endpoint chart and its actual anchored output once. -/
private def middleTarget := BranchAt.ofChart (curve := Circle.circle 1) (2 / 3) middle

/-- Compute the missing physical restoring map once for the same original middle source window. -/
private def middleMap := Circle.Logarithm.sourceMap (1 / 3) (3 / 11)

/-- The supplied original stages admit the same original middle edge on its genuine restoring domain. -/
private theorem middleRestored :
    Circle.Logarithm.RestoredAdmission prepared.differential middleEdge.program (1 / 3) (3 / 11) :=
  Circle.Logarithm.admission_of_stages middleStages middleEdge.program
    (fun depth => (original_cells depth).2.1) 1 (by decide) prepared.differential (1 / 3) (3 / 11)
    original_reductions.2.1 (fun time lower upper => by
      have bound := Circle.Parameter.restore_unit_denominator
        (by decide : (0 : Rational) ≤ 1 / 3) (by decide : (1 / 3 : Rational) ≤ 1)
        (by decide : (0 : Rational) ≤ 3 / 11) (by decide : (3 / 11 : Rational) ≤ 1 / 3) lower upper
      exact (show 1 - (1 / 3 : Rational) * (time * (3 / 11)) =
        1 - (1 / 3) * ((3 / 11) * time) by ring1).trans_ne
          (((show (0 : Rational) < 1 / 2 by decide).trans_le bound).ne'))
    (original_reductions.2.1 ▸ (by decide))

/-- Adopt the actual old middle primitive edge and completed FTC through exact original endpoint indices. -/
private def middlePhysical : Cell prepared.differential middleSource middleTarget :=
  Cell.ofData prepared.differential middleSource middleTarget
    (middleMap, middleEdge.castEndpoints (BranchAt.output_eq middleSource).symm
      (BranchAt.output_eq middleTarget).symm) ⟨by
        have actual := Circle.Logarithm.sourceMap_parameterization middleMap (1 / 3) (3 / 11) rfl
          (by decide) (by decide) (by decide) (by decide)
        have endpoint : ((1 / 3 : Rational) + 3 / 11) / (1 - (1 / 3) * (3 / 11)) = 2 / 3 := by decide
        rewrite [endpoint] at actual
        exact actual, by
        rewrite (config := {transparency := .default}) [PrimitiveEdge.castEndpoints_program]
        exact Circle.Logarithm.sourceMap_admission 1 (by decide) prepared.differential
          middleEdge.program (1 / 3) (3 / 11) middleRestored middleMap rfl
          (by decide) (by decide) (by decide) (by decide)⟩

/-- The physical cell retains the exact old middle source program and its completed primitive edge. -/
private theorem middlePhysical_program : (Cell.primitive middlePhysical).program = middleEdge.program :=
  PrimitiveEdge.castEndpoints_program middleEdge (BranchAt.output_eq middleSource).symm
    (BranchAt.output_eq middleTarget).symm

/-- Read the original forward middle occurrence without changing its map or source FTC. -/
private def middleOriented := Cell.Oriented.forward middlePhysical

/-- Project the imaginary coefficient of a purely imaginary original reading onto the real axis. -/
private theorem real_of_imaginary (value : Canonical) (coefficient : Rational)
    (reading : value = ⟨0, coefficient⟩) :
    (⟨value.im, 0⟩ : Canonical) = ⟨coefficient, 0⟩ :=
  congrArg (fun original : Canonical => (⟨original.im, 0⟩ : Canonical)) reading

/-- A cell with the stated restoring map has the corresponding original angular coefficient. -/
private theorem angular_of_middle_map {start stop : Rational}
    (original : Turning.Prepared (Circle.circle 1) start stop)
    {first last : BranchAt (Circle.circle 1)}
    (cell : Cell.Oriented original.differential first last)
    (mapOriginal : Cell.Oriented.map cell = Circle.Logarithm.sourceMap (1 / 3) (3 / 11))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.angularCoefficient original cell time =
      (⟨(3 / 11) * Circle.Logarithm.restoredTurning 1 original.differential
        (1 / 3) (time * (3 / 11)), 0⟩ : Canonical) := by
  have angular := Cell.Oriented.angularCoefficient_logarithmic original cell time lower upper
  have mapped := Circle.Logarithm.sourceMap_coefficient 1 (by decide) original.differential
    (1 / 3) (3 / 11) (Cell.Oriented.map cell) mapOriginal
    (by decide) (by decide) (by decide) (by decide) time lower upper
  have projected := real_of_imaginary _ _ mapped
  exact angular.trans projected

/-- The actual full logarithmic source has the genuine nonzero middle-window angular coefficient. -/
private theorem middleAngular (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.angularCoefficient prepared middleOriented time =
      (⟨(3 / 11) * Circle.Logarithm.restoredTurning 1 prepared.differential
        (1 / 3) (time * (3 / 11)), 0⟩ : Canonical) :=
  angular_of_middle_map prepared middleOriented rfl time lower upper

/-- The retained actual angular coefficient starts at six elevenths, rather than the zero line-source value. -/
example : Cell.Oriented.angularCoefficient prepared middleOriented 0 = (⟨6 / 11, 0⟩ : Canonical) := by
  rewrite [middleAngular 0 (by decide) (by decide),
    Circle.Logarithm.restored_eta 1 (by decide) prepared.differential (1 / 3) (0 * (3 / 11)) (by decide),
    Circle.kernel_eval]
  decide

/-- Select the original middle minus-imaginary scaled program without constructing an equal copy. -/
private def middleReal := realPrograms[1]'(by decide)

/-- The selected program is the exact original middle-edge scaling. -/
private theorem middleReal_original : middleReal = middleEdge.program.scale (⟨0, -1⟩ : Canonical) := rfl

/-- Select the already materialized old bounded middle observation. -/
private def middleRealOutput := realObservations ⟨1, by decide⟩

/-- The bounded observation retains the same original selected real program. -/
private theorem middleRealOutput_original : middleRealOutput = middleReal.output :=
  realObservation_original ⟨1, by decide⟩

/-- The actual old middle models have their original single source cell at every finite stage. -/
private theorem middleSingletons (stage : Nat) : ∃ model, (middleEdge.program.model stage).cells = [model] := by
  rewrite [(original_cells stage).2.1]
  exact ⟨(middleStages stage).pullback.model, rfl⟩

/-- The original selected scaled program genuinely admits the same physical angular coefficient. -/
private theorem middleRealAdmitted : middleReal.Admits (Cell.Oriented.angularCoefficient prepared middleOriented) := by
  rewrite [middleReal_original]
  apply (middleRestored.real_admits middleSingletons).congr
  intro time lower upper
  exact (middleAngular time lower upper).symm

/-- Retain the missing original middle source output once; the old edge did not store this controller separately. -/
private def middleOutput := middleEdge.program.output

/-- Retain the original middle source's same-stage geometric observation once. -/
private def middleGeometric := middleEdge.program.geometric

/-- Retain the selected real target's missing geometric observation without recreating its output. -/
private def middleRealGeometric := middleReal.geometric

/-- Retain the actual angular projection of the same original middle source sample stream. -/
private def middleProjection :=
  (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
    (middleGeometric.sub middleGeometric.conj)

/-- Compare the old source/head with its actual angular projection and old selected target output. -/
private def middleAngularOutputs := Cell.Oriented.angular_outputs_ofObservations prepared middleOriented
  (fun stage => by
    change ∃ model, ((Cell.primitive middlePhysical).program.model stage).cells = [model]
    rewrite [middlePhysical_program]
    exact middleSingletons stage)
  middleReal middleRealAdmitted middleGeometric middleRealGeometric middleProjection middleOutput middleRealOutput
  (by change middleGeometric = (Cell.primitive middlePhysical).program.geometric
      rewrite [middlePhysical_program]; rfl)
  rfl rfl
  (by change middleOutput = (Cell.primitive middlePhysical).program.output
      rewrite [middlePhysical_program]; rfl)
  middleRealOutput_original

/-- Adopt the original middle edge's completed FTC beside the same retained source geometric observation. -/
private def middleAnchoredFTC : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed middleGeometric).name (primitiveDifference first.output middle.output).name :=
  middleAngularOutputs.1.symm.trans middleEdge.integral_eq_difference

/-- Construct the missing genuine affine kernel source on the same physical middle interval once. -/
private def middleInterval := Circle.Source.interval (1 / 3) (2 / 3)

/-- The actual interval source admits its original signed affine kernel pullback. -/
private theorem middleIntervalAdmitted : middleInterval.program.Admits (fun time =>
    (⟨(2 / 3 : Rational) - 1 / 3, 0⟩ : Canonical) *
      Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate ((1 / 3) + ((2 / 3) - 1 / 3) * time))) :=
  middleInterval.admits (fun _ _ _ => Circle.kernel_defined _)

/-- The actual middle angular source is the kernel's genuine restoring pullback with its formal tangent. -/
private theorem middleKernelChain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cell.Oriented.angularCoefficient prepared middleOriented time =
      Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate (Circle.Parameter.windowValue (1 / 3) (3 / 11) time)) *
        (⟨Circle.Parameter.windowTangent (1 / 3) (3 / 11) time, 0⟩ : Canonical) := by
  rewrite [middleAngular time lower upper]
  have guard : 1 - (1 / 3 : Rational) * (time * (3 / 11)) ≠ 0 := by
    intro zero
    apply (middleRestored 0 time lower upper).1
    rewrite [Circle.Parameter.restore_denominator, zero]
    rfl
  rewrite [Circle.Logarithm.restored_eta 1 (by decide) prepared.differential (1 / 3) (time * (3 / 11)) guard]
  exact Circle.Parameter.window_kernel (by decide) (by decide) (by decide) (by decide) lower upper

/-- The original primitive estimates pay the actual affine-versus-restoring middle-source discrepancy. -/
private theorem middleInterval_sample_le (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((middleInterval.program.model stage).integralSample -
      (middleReal.model stage).integralSample) ≤
        quarterRadius
          (8 * ((64 + ((2 / 3 : Rational) - 1 / 3) ^ 2) * Circle.Source.program.errorScale +
            middleInterval.program.errorScale + middleReal.errorScale)) stage := by
  exact RefinementProgram.Admits.interval_reparameterization_sample_le
    Circle.Source.admitted middleIntervalAdmitted middleRealAdmitted
    (Circle.Parameter.windowValue (1 / 3) (3 / 11)) (Circle.Parameter.windowTangent (1 / 3) (3 / 11))
    (1 / 3) (2 / 3) (Circle.Parameter.window_zero _ _)
    ((Circle.Parameter.window_one _ _).trans (by decide))
    (fun _ lower upper => Circle.Parameter.window_inside
      (by decide) (by decide) (by decide) (by decide) (by decide) lower upper)
    64 64 256 (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
    (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)).le
    (fun _ lower upper => Circle.Parameter.window_tangent_bound
      (by decide) (by decide) (by decide) (by decide) lower upper)
    (fun _ _ xLower xUpper yLower yUpper => Circle.Parameter.window_displacement
      (by decide) (by decide) (by decide) (by decide) xLower xUpper yLower yUpper)
    (fun _ _ xLower xUpper yLower yUpper => Circle.Parameter.window_remainder
      (by decide) (by decide) (by decide) (by decide) xLower xUpper yLower yUpper)
    (fun _ _ _ => Gaussian.Basic.mul_comm _ _) middleKernelChain stage

/-- Retain the exact primitive-comparison payment without unfolding source caches in order goals. -/
private def middlePayment : Rational :=
  8 * ((64 + ((2 / 3 : Rational) - 1 / 3) ^ 2) * Circle.Source.program.errorScale +
    middleInterval.program.errorScale + middleReal.errorScale)

/-- Nonnegative scalar factors and original allowances give a nonnegative primitive payment. -/
private theorem primitivePayment_nonnegative (factor tangent width first second third : Rational)
    (factorNonnegative : 0 ≤ factor) (tangentNonnegative : 0 ≤ tangent)
    (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) (thirdNonnegative : 0 ≤ third) :
    0 ≤ factor * ((tangent + width ^ 2) * first + second + third) :=
  Arithmetic.mul_nonneg_direct factorNonnegative
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.add_le_add_direct tangentNonnegative (Arithmetic.sq_nonneg_direct width)) firstNonnegative)
        secondNonnegative) thirdNonnegative)

/-- The retained finite comparison payment is nonnegative from those same original program allowances. -/
private theorem middlePayment_nonnegative : 0 ≤ middlePayment :=
  primitivePayment_nonnegative 8 64 ((2 / 3) - 1 / 3) _ _ _ (by decide)
    (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le Circle.Source.program.errorScale_nonneg
    middleInterval.program.errorScale_nonneg middleReal.errorScale_nonneg

/-- Retain the independent affine interval source's actual output once. -/
private def middleIntervalOutput := middleInterval.program.output

/-- Retain that same affine interval's geometric sample cache once. -/
private def middleIntervalGeometric := middleInterval.program.geometric

/-- Complete the genuine original interval head-to-stream controller once beside its retained observations. -/
private def middleIntervalHeadComparison := Comparison.output_equivalent_geometric_ofObservations
  middleInterval.program middleIntervalOutput middleIntervalGeometric rfl rfl

/-- The genuine finite estimates compare both retained physical-interval and original angular source outputs. -/
private def middleIntervalOutputComparison :
    Equivalence.NamedEquivalent middleIntervalOutput.name middleRealOutput.name :=
  middleIntervalHeadComparison.trans
    ((Comparison.geometricNamed_equivalent_of_samples_close middleIntervalGeometric middleRealGeometric
      middlePayment middlePayment_nonnegative
      (fun stage => middleInterval_sample_le stage)).trans
      (Comparison.output_equivalent_geometric_ofObservations middleReal middleRealOutput
        middleRealGeometric middleRealOutput_original rfl).symm)

/-- The actual anchored source's angular projection has the same physical middle-interval source meaning. -/
private def middleProjectedInterval : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed middleProjection).name middleIntervalOutput.name :=
  middleAngularOutputs.2.trans middleIntervalOutputComparison.symm

/-- A genuine finite request retains the same old middle source target and independent interval controller. -/
private def middleIntervalRequest (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  middleIntervalOutputComparison.compare sourceStart targetStart tolerance positive

/-- Both independently supplied starting indices survive the actual nonzero middle-source request. -/
example (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (middleIntervalRequest sourceStart targetStart tolerance positive).leftIndex ∧
      targetStart ≤ (middleIntervalRequest sourceStart targetStart tolerance positive).rightIndex :=
  ⟨(middleIntervalRequest sourceStart targetStart tolerance positive).left_ge,
    (middleIntervalRequest sourceStart targetStart tolerance positive).right_ge⟩

/-- Restrict the same original preparation to the genuine middle physical endpoints without rebuilding derivatives. -/
private def middlePrepared := prepared.restrict (1 / 3) (2 / 3)

/-- Compute the missing original finite scanner once from the same circle's genuine whole-interval clearance. -/
private def middleScan := Circle.comparison 1 (by decide) middlePrepared (by decide)

/-- The retained independent scanner has no positive-cut crossings on the actual upper-half-plane middle arc. -/
private theorem middleScan_crossings : middleScan.traversal.crossings = 0 := by
  apply middleScan.traversal.crossings_eq.trans
  apply middleScan.traversal.cover.crossings_of_imaginary_nonnegative
  intro time contained
  have initialTime : middleScan.interval.lower = (1 / 3 : Rational) :=
    middleScan.start_eq.trans middlePrepared.edge_start
  have lower : (1 / 3 : Rational) ≤ time := initialTime.symm ▸ contained.1
  have actual := congrArg Purelib.Algebra.Quadratic.Pair.im
    (middlePrepared.value_eq 1 time (Circle.circle_denominator_ne 1 time))
  change middlePrepared.edge.imagPart.eval time =
    ((Circle.circle 1).denominatorAt time).normSq * ((Circle.circle 1).point time).im at actual
  rewrite [actual]
  exact Arithmetic.mul_nonneg_direct (middlePrepared.scale_positive time (Circle.circle_denominator_ne 1 time)).le
    (Circle.point_imaginary_nonnegative time ((by decide : (0 : Rational) ≤ 1 / 3).trans lower))

/-- The same independent scanner keeps exact positive-cut endpoint phases and raw factor-four normalization. -/
private theorem middleScan_raw : middlePrepared.edge.doubledWinding =
    Purelib.Geometry.Rational.Plane.Turn.Path.Winding.quarterPhase middlePrepared.edge middlePrepared.edge.stop -
      Purelib.Geometry.Rational.Plane.Turn.Path.Winding.quarterPhase middlePrepared.edge middlePrepared.edge.start := by
  have actual := middleScan.raw_eq
  rewrite [middleScan_crossings] at actual
  exact actual.trans (by omega0)

/-- Retain the same independently scanned middle cover's original ordered strict leaves once. -/
private def middleLeaves := middleScan.traversal.cover.leaves

/-- Materialize each actual retained pivot floor once in the same original leaf order. -/
private def middleLeafFloors := middleLeaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)

/-- Retain the genuine whole-cover norm floor computed from those exact original leaf readings. -/
private def middleFloor := Minimum.positiveMinimum middleLeafFloors

/-- Cache the missing cleared-edge formal partial bank once without rebuilding the physical differential. -/
private def middlePartials := middlePrepared.edge.derivatives

/-- Cache the original cleared determinant/norm expression once for the actual physical middle interval. -/
private def middleRaw := middlePrepared.turningExpression middlePartials 1

/-- Retain the actual original real-coordinate Horner cache on the same independent scanner interval. -/
private def middleRealBounds := Lipschitz.denseHornerSqBounds middlePrepared.edge.realPart middleScan.interval

/-- Retain the actual original imaginary-coordinate Horner cache on the same independent scanner interval. -/
private def middleImaginaryBounds := Lipschitz.denseHornerSqBounds middlePrepared.edge.imagPart middleScan.interval

/-- Retain the actual original real-partial Horner cache once. -/
private def middleRealDerivativeBounds := Lipschitz.denseHornerSqBounds (middlePartials.get 0) middleScan.interval

/-- Retain the actual original imaginary-partial Horner cache once. -/
private def middleImaginaryDerivativeBounds := Lipschitz.denseHornerSqBounds (middlePartials.get 1) middleScan.interval

/-- The actual source endpoint is inside the same original closed scan interval. -/
private theorem middleInitialInside : middleScan.interval.Contains (1 / 3) := by
  have initial := middleScan.start_eq.trans middlePrepared.edge_start
  change middleScan.interval.lower ≤ (1 / 3 : Rational) ∧ (1 / 3 : Rational) ≤ middleScan.interval.upper
  exact ⟨Eq.mp (congrArg (fun time : Rational => middleScan.interval.lower ≤ time) initial)
      (Basic.le_refl _),
    Eq.mp (congrArg (fun time : Rational => time ≤ middleScan.interval.upper) initial) middleScan.interval.valid⟩

/-- The actual target endpoint is inside the same original closed scan interval. -/
private theorem middleTerminalInside : middleScan.interval.Contains (2 / 3) := by
  have terminal := middleScan.stop_eq.trans middlePrepared.edge_stop
  change middleScan.interval.lower ≤ (2 / 3 : Rational) ∧ (2 / 3 : Rational) ≤ middleScan.interval.upper
  exact ⟨Eq.mp (congrArg (fun time : Rational => middleScan.interval.lower ≤ time) terminal)
      middleScan.interval.valid,
    Eq.mp (congrArg (fun time : Rational => time ≤ middleScan.interval.upper) terminal) (Basic.le_refl _)⟩

/-- Construct the missing physical affine turning source using the same retained cover/floors and polynomial caches.

The original independent scanner supplies its actual strict leaves. Their
cached minimum, four original Horner caches and actual raw table construct
one genuine rational source. No original chart, preparation, program head,
FTC stage, output observation or scanner is replayed.
-/
private def middleWhole := middlePrepared.cover_source middleScan.interval middlePartials
  middleRealBounds middleImaginaryBounds middleRealDerivativeBounds middleImaginaryDerivativeBounds
  rfl rfl rfl rfl middleInitialInside middleTerminalInside
  middleScan.traversal.cover middleLeafFloors rfl middleFloor rfl middleRaw rfl

/-- The actual original signed middle cell supplies physical domain on its complete retained endpoint interval. -/
private theorem middlePhysicalDomain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Circle.circle 1).denominatorAt ((1 / 3) + ((2 / 3) - 1 / 3) * time) ≠ 0 := by
  apply Cell.Oriented.curve_defined_on middleOriented
  change (1 / 3 : Rational) ≤ (1 / 3) + ((2 / 3) - 1 / 3) * time ∧
    (1 / 3) + ((2 / 3) - 1 / 3) * time ≤ (2 / 3 : Rational)
  have inside := Box.coordinate_between
    (show (⟨1 / 3, 2 / 3, by decide⟩ : Rat.Interval.Bounds).Contains (1 / 3) from ⟨Basic.le_refl _, by decide⟩)
    (show (⟨1 / 3, 2 / 3, by decide⟩ : Rat.Interval.Bounds).Contains (2 / 3) from ⟨by decide, Basic.le_refl _⟩)
    ⟨lower, upper⟩
  exact (show (1 / 3 : Rational) + time * ((2 / 3) - 1 / 3) =
    (1 / 3) + ((2 / 3) - 1 / 3) * time by ring1) ▸ inside

/-- Genuine cover-derived whole-cell bounds and the same original signed cell derive the physical source admission. -/
private theorem middleWholeAdmitted : middleWhole.program.Admits (middlePrepared.turningCoefficient 1) :=
  middlePrepared.turningExpression_affineSource_admitted_of_domain
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    middlePartials rfl middleRaw rfl
    _ _ _ middleWhole middlePhysicalDomain

/-- The same independently admitted original kernel interval has the actual physical angular coefficient. -/
private theorem middleKernelPhysical : middleInterval.program.Admits (middlePrepared.turningCoefficient 1) := by
  apply middleIntervalAdmitted.congr
  intro time _lower _upper
  rewrite [Circle.kernel_eval]
  apply Canonical.ext
  · change ((2 / 3 : Rational) - 1 / 3) * (2 / (1 + ((1 / 3) + ((2 / 3) - 1 / 3) * time) ^ 2)) - 0 * 0 =
      ((2 / 3 : Rational) - 1 / 3) * Plane.Turn.Differential.eta
        ⟨((Circle.circle 1).point ((1 / 3) + ((2 / 3) - 1 / 3) * time)).re,
          ((Circle.circle 1).point ((1 / 3) + ((2 / 3) - 1 / 3) * time)).im⟩
        ⟨(middlePrepared.differential.tangent ((1 / 3) + ((2 / 3) - 1 / 3) * time)).re,
          (middlePrepared.differential.tangent ((1 / 3) + ((2 / 3) - 1 / 3) * time)).im⟩
    rewrite [Circle.turning_pullback 1 (by decide) middlePrepared.differential]
    ring1
  · change _ * 0 + 0 * _ = 0
    ring1

/-- The two actual whole programs have a genuine paid same-stage finite sample discrepancy. -/
private theorem middleWhole_sample_le (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((middleWhole.program.model stage).integralSample -
      (middleInterval.program.model stage).integralSample) ≤
        quarterRadius
          (4 * (middleWhole.program.errorScale + middleInterval.program.errorScale)) stage :=
  middleWholeAdmitted.difference_sample_le middleKernelPhysical stage

/-- Retain only the newly constructed physical source's missing output observation once. -/
private def middleWholeOutput := middleWhole.program.output

/-- Retain only the newly constructed physical source's missing geometric sample cache once. -/
private def middleWholeGeometric := middleWhole.program.geometric

/-- Actual finite source estimates compare the new physical whole source with the same old anchored angular output.

The original kernel interval, original selected anchored program/head and
its completed FTC remain unchanged. Both geometric/sample observations
and the actual new whole source are reused; the independently retained
scanner and its raw endpoint law are separate geometric evidence.
-/
private def middleWholeOutputComparison :
    Equivalence.NamedEquivalent middleWholeOutput.name middleRealOutput.name :=
  (Comparison.output_equivalent_geometric_ofObservations middleWhole.program
    middleWholeOutput middleWholeGeometric rfl rfl).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close middleWholeGeometric middleIntervalGeometric
      (4 * (middleWhole.program.errorScale + middleInterval.program.errorScale))
      (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct middleWhole.program.errorScale_nonneg middleInterval.program.errorScale_nonneg))
      middleWhole_sample_le).trans
        ((Comparison.output_equivalent_geometric_ofObservations middleInterval.program middleIntervalOutput
          middleIntervalGeometric rfl rfl).symm.trans middleIntervalOutputComparison))

/-- Independent source/target start indices are paid against the retained physical whole and original anchored heads. -/
private def middleWholeRequest (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  middleWholeOutputComparison.compare sourceStart targetStart tolerance positive

/-- The physical source comparison retains both actual independent starting indices. -/
example (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (middleWholeRequest sourceStart targetStart tolerance positive).leftIndex ∧
      targetStart ≤ (middleWholeRequest sourceStart targetStart tolerance positive).rightIndex :=
  ⟨(middleWholeRequest sourceStart targetStart tolerance positive).left_ge,
    (middleWholeRequest sourceStart targetStart tolerance positive).right_ge⟩

/-- Read each original strict leaf by its actual bounded occurrence. -/
private def middleLeafAt (index : Fin middleLeaves.length) := middleLeaves[index.val]'index.isLt

/-- Retain the physical interval of each same original scanner leaf. -/
private def middleLeafInterval (index : Fin middleLeaves.length) :=
  Plane.Turn.Path.Cover.Leaf.interval (middleLeafAt index)

/-- Each retained leaf's two physical endpoints belong to the original closed scan interval. -/
private theorem middleLeafInside (index : Fin middleLeaves.length) :
    middleScan.interval.Contains (middleLeafInterval index).start ∧
      middleScan.interval.Contains (middleLeafInterval index).finish := by
  have actual := middleScan.traversal.cover.leaves_bounds (middleLeafAt index) (List.getElem_mem index.isLt)
  exact ⟨⟨actual.1, (middleLeafAt index).1.valid.trans actual.2⟩,
    ⟨actual.1.trans (middleLeafAt index).1.valid, actual.2⟩⟩

/-- Materialize the missing physical leaf preparations with the same original derivative and coordinate banks. -/
private def middleLeafPreparations := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  middlePrepared.restrict (middleLeafInterval index).start (middleLeafInterval index).finish)

/-- Cache the one shared upper reciprocal outside the physical leaf factory. -/
private def middleLeafReciprocal := (middleRealBounds.value + middleImaginaryBounds.value)⁻¹

/-- Cache the one shared contraction schedule outside the physical leaf factory. -/
private def middleLeafBlock := Rat.Geometric.Contraction.block middleFloor
  (middleRealBounds.value + middleImaginaryBounds.value)

/-- Construct the same actual physical leaf source bank once through the original shared indexed factory. -/
private def middleLeafSources := middlePrepared.interval_horner_sources middleScan.interval middlePartials
  middleRealBounds middleImaginaryBounds middleRealDerivativeBounds middleImaginaryDerivativeBounds
  rfl rfl rfl rfl middleLeafInterval (fun index => (middleLeafInside index).1)
  (fun index => (middleLeafInside index).2)
  middleFloor (middleScan.traversal.cover.leaves_floor_positive middleLeafFloors rfl)
  (fun _ inside => middleScan.traversal.cover.norm_one_lower middleLeafFloors rfl inside)
  middleRaw rfl middleLeafReciprocal rfl middleLeafBlock rfl

/-- Each saved entry retains its exact old physical parameter, pullback and program construction. -/
private theorem middleLeafSourceOriginal (index : Fin middleLeaves.length) :
    middleLeafSources.get index =
      middlePrepared.interval_horner_source middleScan.interval middlePartials
        middleRealBounds middleImaginaryBounds middleRealDerivativeBounds middleImaginaryDerivativeBounds
        rfl rfl rfl rfl (middleLeafInterval index) (middleLeafInside index).1 (middleLeafInside index).2
        middleFloor (middleScan.traversal.cover.leaves_floor_positive middleLeafFloors rfl)
        (fun _ inside => middleScan.traversal.cover.norm_one_lower middleLeafFloors rfl inside)
        middleRaw rfl middleLeafReciprocal rfl middleLeafBlock rfl :=
  middlePrepared.interval_horner_sources_get middleScan.interval middlePartials
    middleRealBounds middleImaginaryBounds middleRealDerivativeBounds middleImaginaryDerivativeBounds
    rfl rfl rfl rfl middleLeafInterval (fun index => (middleLeafInside index).1)
    (fun index => (middleLeafInside index).2)
    middleFloor (middleScan.traversal.cover.leaves_floor_positive middleLeafFloors rfl)
    (fun _ inside => middleScan.traversal.cover.norm_one_lower middleLeafFloors rfl inside)
    middleRaw rfl middleLeafReciprocal rfl middleLeafBlock rfl index

/-- Read the same original retained leaf program without executing its affine source factory. -/
private def middleLeafPrograms (index : Fin middleLeaves.length) := (middleLeafSources.get index).program

/-- The same saved bank genuinely admits every actual retained original leaf preparation. -/
private theorem middleLeafAdmitted (index : Fin middleLeaves.length) :
    (middleLeafPrograms index).Admits ((middleLeafPreparations.get index).turningCoefficient 1) :=
  middlePrepared.interval_sources_admitted
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    middlePartials rfl middleRaw rfl middleLeafInterval
    middleFloor (middleRealBounds.value + middleImaginaryBounds.value) _ middleLeafSources middleLeafPreparations
    (fun index => DependentVector.ofFn_get _ index) (fun _ _ _ _ => Circle.circle_denominator_ne 1 _) index

/-- The saved program readback preserves its exact old original physical-interval constructor provenance. -/
example (index : Fin middleLeaves.length) :
    middleLeafPrograms index =
      (middlePrepared.interval_horner_source middleScan.interval middlePartials
        middleRealBounds middleImaginaryBounds middleRealDerivativeBounds middleImaginaryDerivativeBounds
        rfl rfl rfl rfl (middleLeafInterval index) (middleLeafInside index).1 (middleLeafInside index).2
        middleFloor (middleScan.traversal.cover.leaves_floor_positive middleLeafFloors rfl)
        (fun _ inside => middleScan.traversal.cover.norm_one_lower middleLeafFloors rfl inside)
        middleRaw rfl middleLeafReciprocal rfl middleLeafBlock rfl).program :=
  congrArg RefinementProgram.AffineSource.program (middleLeafSourceOriginal index)

/-- Every actual saved physical leaf program retains its original preparation's genuine angular admission. -/
example (index : Fin middleLeaves.length) :
    (middleLeafPrograms index).Admits ((middleLeafPreparations.get index).turningCoefficient 1) :=
  middleLeafAdmitted index

/-- Keep every original bounded occurrence in its retained leaf order. -/
private def middleLeafPositions := List.ofFn (fun index : Fin middleLeaves.length => index)

/-- The same actual physical endpoint inventory exhausts the original cover in order. -/
private theorem middleLeafInventory : middleLeafPositions.map middleLeafInterval =
    middleLeaves.map Plane.Turn.Path.Cover.Leaf.interval :=
  (map_ofFn (function := fun index : Fin middleLeaves.length => index)
    (transform := middleLeafInterval)).trans
      (ofFn_map_cast middleLeaves rfl Plane.Turn.Path.Cover.Leaf.interval)

/-- The actual nonunit physical leaf bank forms the same original scanner's endpoint chain. -/
private theorem middleLeafChain : Partition.Interval.Chain (1 / 3) (2 / 3)
    (middleLeafPositions.map middleLeafInterval) := by
  have actual := middleScan.traversal.cover.leaves_chain
  rewrite [middleScan.start_eq.trans middlePrepared.edge_start,
    middleScan.stop_eq.trans middlePrepared.edge_stop] at actual
  exact Eq.mp (congrArg (Partition.Interval.Chain (1 / 3) (2 / 3)) middleLeafInventory.symm) actual

/-- Every original physical leaf lies within the same nonunit outer interval. -/
private theorem middleLeafWithin (index : Fin middleLeaves.length) :
    (middleLeafInterval index).Within (1 / 3) (2 / 3) := by
  have actual := middleLeafInside index
  refine ⟨?_, (middleLeafAt index).1.valid, ?_⟩
  · exact Eq.mp (congrArg (fun first : Rational => first ≤ (middleLeafInterval index).start)
      (middleScan.start_eq.trans middlePrepared.edge_start)) actual.1.1
  · exact Eq.mp (congrArg (fun last : Rational => (middleLeafInterval index).finish ≤ last)
      (middleScan.stop_eq.trans middlePrepared.edge_stop)) actual.2.2

/-- Retain the same ordered materialized leaf-program word once. -/
private def middleLeafWord := middleLeafPositions.map middleLeafPrograms

/-- Materialize each missing original leaf output once from the retained program bank. -/
private def middleLeafHeads := vectorOfFn (fun index : Fin middleLeaves.length => (middleLeafPrograms index).output)

/-- Every cached leaf head is the same original source observation. -/
private theorem middleLeafHeadOriginal (index : Fin middleLeaves.length) :
    middleLeafHeads index = (middleLeafPrograms index).output := vectorOfFn_apply _ index

/-- Build the missing whole leaf-output fold once from the saved original heads. -/
private def middleLeafOutput := Coherent.Additive.Sum.sumList (middleLeafPositions.map middleLeafHeads)

/-- The retained whole leaf fold has the exact original ordered program-output provenance. -/
private theorem middleLeafOutputOriginal : middleLeafOutput = RefinementProgram.outputSum middleLeafWord := by
  have original : middleLeafPositions.map middleLeafHeads =
      middleLeafPositions.map (fun index => (middleLeafPrograms index).output) :=
    Data.List.Map.map_congr_left (fun index _ => middleLeafHeadOriginal index)
  have mapped := (Data.List.Map.map_map (fun program : RefinementProgram => program.output)
    middleLeafPrograms middleLeafPositions).symm
  exact (congrArg Coherent.Additive.Sum.sumList (original.trans mapped)).trans
    (RefinementProgram.outputSum_eq_sumList middleLeafWord).symm

/-- Retain the new leaf-word's original geometric model fold once. -/
private def middleLeafGeometric := RefinementProgram.geometricSum middleLeafWord

/-- Cache the signed physical-to-unit normalization reciprocal once. -/
private def middlePhysicalReciprocal := ((2 / 3 : Rational) - 1 / 3)⁻¹

/-- Materialize both normalized endpoint readings of each original physical leaf once in the same order. -/
private def middleNormalizedLeaves := List.ofFn (fun index : Fin middleLeaves.length =>
  Partition.Affine.normalize ⟨1 / 3, 2 / 3⟩ middlePhysicalReciprocal rfl (middleLeafInterval index))

/-- The normalized bank has exactly the original exhaustive bounded occurrence count. -/
private theorem middleNormalizedLength : middleNormalizedLeaves.length = middleLeaves.length := length_ofFn

/-- Genuine physical chain/admissions compare the same original whole observation with its actual retained leaf fold. -/
private def middleLeafWholeComparison :
    Equivalence.NamedEquivalent middleWholeOutput.name middleLeafOutput.name :=
  middlePrepared.cover_affineSources_output_equivalent_ofObservations
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    middleScan.interval (middleScan.start_eq.trans middlePrepared.edge_start)
    (middleScan.stop_eq.trans middlePrepared.edge_stop) (by decide)
    middleScan.traversal.cover middleLeaves rfl middleLeafInterval (fun _ => rfl)
    (fun index => middleLeafPreparations.get index) middlePartials rfl middleRaw rfl
    _ _ _ middleWhole (fun _ _ _ => Circle.circle_denominator_ne 1 _)
    (fun _ => middleFloor) (fun _ => middleRealBounds.value + middleImaginaryBounds.value)
    (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value)))
    (fun index => middleLeafSources.get index) middlePhysicalReciprocal rfl middleLeafPositions rfl
    middleNormalizedLeaves (fun index => Fin.cast middleNormalizedLength index)
    (ofFn_cast middleNormalizedLength (fun index => index)).symm
    (fun index => getElem_ofFn _ (Fin.cast middleNormalizedLength index) index.isLt)
    middleLeafWord rfl middleLeafHeads middleLeafHeadOriginal middleWholeOutput middleLeafOutput rfl
    middleLeafOutputOriginal middleWholeGeometric middleLeafGeometric rfl rfl
/-- Genuine finite primitive bounds identify the physical leaf fold with the same saved anchored middle output. -/
private def middleLeafAnchored : Equivalence.NamedEquivalent middleLeafOutput.name middleRealOutput.name :=
  middleLeafWholeComparison.symm.trans middleWholeOutputComparison

/-- A paid request retains the actual leaf fold and same old anchored head without replaying FTC or scans. -/
private def middleLeafRequest (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  middleLeafAnchored.compare sourceStart targetStart tolerance positive

/-- Both actual independent request starts survive the nonunit physical leaf-to-anchored comparison. -/
example (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (middleLeafRequest sourceStart targetStart tolerance positive).leftIndex ∧
      targetStart ≤ (middleLeafRequest sourceStart targetStart tolerance positive).rightIndex :=
  ⟨(middleLeafRequest sourceStart targetStart tolerance positive).left_ge,
    (middleLeafRequest sourceStart targetStart tolerance positive).right_ge⟩

/-- Retain the physical interval table in the same original bounded leaf order. -/
private def middlePhysicalIntervals := List.ofFn middleLeafInterval

/-- The same physical interval table has its actual original chain provenance. -/
private theorem middlePhysicalChain : Partition.Interval.Chain (1 / 3) (2 / 3) middlePhysicalIntervals :=
  Eq.mp (congrArg (Partition.Interval.Chain (1 / 3) (2 / 3))
    (map_ofFn (function := fun index : Fin middleLeaves.length => index) (transform := middleLeafInterval)))
      middleLeafChain

/-- The cached physical table retains precisely the original bounded occurrence count. -/
private theorem middlePhysicalCount : middlePhysicalIntervals.length = middleLeaves.length := length_ofFn

/-- Each true physical endpoint is read once through the original chain endpoint operation. -/
private def middleCutParameters := vectorOfFn (fun index : Fin (middlePhysicalIntervals.length + 1) =>
  Partition.Interval.Chain.endpoint middlePhysicalIntervals (2 / 3) index)

/-- Materialize each missing physical cut point once and share it between its two incident leaf occurrences. -/
private def middleCutPoints := vectorOfFn (fun index : Fin (middlePhysicalIntervals.length + 1) =>
  (Circle.circle 1).point (middleCutParameters index))

/-- Read the same original captured initial point of a retained physical leaf. -/
private def middleChordFirst (index : Fin middleLeaves.length) :=
  middleCutPoints (Fin.cast middlePhysicalCount.symm index).castSucc

/-- Read the same original captured terminal point shared with the following leaf. -/
private def middleChordLast (index : Fin middleLeaves.length) :=
  middleCutPoints (Fin.cast middlePhysicalCount.symm index).succ

/-- The same actual initial cut point has its original source-curve endpoint provenance. -/
private theorem middleChordFirstOriginal (index : Fin middleLeaves.length) :
    middleChordFirst index = (Circle.circle 1).point (middleLeafInterval index).start := by
  have actual := Partition.Interval.Chain.endpoint_start middlePhysicalIntervals (2 / 3)
    (Fin.cast middlePhysicalCount.symm index)
  have original := getElem_ofFn middleLeafInterval index (Fin.cast middlePhysicalCount.symm index).isLt
  exact (vectorOfFn_apply _ _).trans (congrArg (fun time => (Circle.circle 1).point time)
    ((vectorOfFn_apply _ _).trans (actual.trans (congrArg Partition.Interval.start original))))

/-- Genuine chain adjacency identifies the same actual terminal cut point with this original source endpoint. -/
private theorem middleChordLastOriginal (index : Fin middleLeaves.length) :
    middleChordLast index = (Circle.circle 1).point (middleLeafInterval index).finish := by
  have actual := Partition.Interval.Chain.endpoint_finish middlePhysicalChain
    (Fin.cast middlePhysicalCount.symm index)
  have original := getElem_ofFn middleLeafInterval index (Fin.cast middlePhysicalCount.symm index).isLt
  exact (vectorOfFn_apply _ _).trans (congrArg (fun time => (Circle.circle 1).point time)
    ((vectorOfFn_apply _ _).trans (actual.trans (congrArg Partition.Interval.finish original))))

/-- Adopt every actual source strict leaf on the same already-retained original physical preparation. -/
private def middleSourceCells := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  middlePrepared.coverLeaf (middleLeafAt index) (middleLeafPreparations.get index) rfl rfl)

/-- Build each missing physical endpoint chord from its shared original cut-point objects exactly once. -/
private def middleChords := vectorOfFn (fun index : Fin middleLeaves.length =>
  Line.segment (middleChordFirst index) (middleChordLast index))

/-- Each target curve has the genuine actual physical endpoint-segment provenance. -/
private theorem middleChordOriginal (index : Fin middleLeaves.length) :
    middleChords index = Line.segment (middleChordFirst index) (middleChordLast index) := vectorOfFn_apply _ _

/-- Cache each new physical chord's original derivative and cleared-coordinate preparation once. -/
private def middleChordPreparations := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  Turning.Prepared.ofCurve (middleChords index) 0 1)

/-- The actual source certificate chooses the physical chord's cached coordinate table. -/
private def middleChordPivots := vectorOfFn (fun index : Fin middleLeaves.length =>
  if (middleSourceCells.get index).axis then (middleChordPreparations.get index).edge.imagPart else
    (middleChordPreparations.get index).edge.realPart)

/-- Retain the actual same-coordinate endpoint-square minimum once, before its genuine positivity proof is used. -/
private def middleChordFloors := vectorOfFn (fun index : Fin middleLeaves.length =>
  min ((if (middleSourceCells.get index).axis then (middleChordFirst index).im else
    (middleChordFirst index).re) ^ 2)
    ((if (middleSourceCells.get index).axis then (middleChordLast index).im else
      (middleChordLast index).re) ^ 2))

/-- Genuine endpoint quadrances supply each original target chord's whole-cell denominator ceiling. -/
private def middleChordCeilings := vectorOfFn (fun index : Fin middleLeaves.length =>
  (middleChordFirst index).normSq + (middleChordLast index).normSq)

/-- Construct every new target chord's actual original rational turning expression once. -/
private def middleChordExpressions := vectorOfFn (fun index : Fin middleLeaves.length =>
  Line.turningExpression (middleChordFirst index) (middleChordLast index) 1 0 1)

/-- Retain the actual original constant-numerator square budgets once. -/
private def middleChordNumeratorBounds := vectorOfFn (fun index : Fin middleLeaves.length =>
  (((1 : Rational) - 0) * ((middleChordFirst index).re * (middleChordLast index).im -
    (middleChordFirst index).im * (middleChordLast index).re)) ^ 2)

/-- Cache each distinct new chord upper reciprocal before program construction. -/
private def middleChordReciprocals := vectorOfFn (fun index : Fin middleLeaves.length =>
  (middleChordCeilings index)⁻¹)

/-- Cache each distinct original contraction schedule before the chord program factory. -/
private def middleChordBlocks := vectorOfFn (fun index : Fin middleLeaves.length =>
  Rat.Geometric.Contraction.block (middleChordFloors index) (middleChordCeilings index))

/-- Scale each supplied original target numerator once using its actual cached reciprocal. -/
private def middleChordScaledNumerators := vectorOfFn (fun index : Fin middleLeaves.length =>
  Polynomial.Ascending.Rational.Basic.scale (middleChordReciprocals index) (middleChordExpressions index).numerator)

/-- Construct each original target residual once from the same retained denominator and reciprocal caches. -/
private def middleChordResiduals := vectorOfFn (fun index : Fin middleLeaves.length =>
  Polynomial.Ascending.Rational.Reciprocal.residual (middleChordExpressions index).denominator
    (middleChordReciprocals index))

/-- Construct ordered chord programs, complete source views and heads once from their saved cache tables. -/
private def middleSegmentSources := Turning.Prepared.SegmentSources.prepare
  (fun _ : Fin middleLeaves.length => Circle.circle 1) (fun index => (middleLeafAt index).1)
  (fun index => middleLeafPreparations.get index) (fun index => middleSourceCells.get index)
  middleChordFirst middleChordLast middleChordFirstOriginal middleChordLastOriginal
  (fun _ time _ => Circle.circle_denominator_ne 1 time) middleChords middleChordOriginal
  (fun index => middleChordPreparations.get index) middleChordPivots (fun index => vectorOfFn_apply _ index)
  middleChordFloors middleChordCeilings (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
  middleChordExpressions (fun index => vectorOfFn_apply _ index)
  middleChordNumeratorBounds (fun index => vectorOfFn_apply _ index)
  middleChordReciprocals (fun index => vectorOfFn_apply _ index) middleChordScaledNumerators middleChordResiduals
  (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
  middleChordBlocks (fun index => vectorOfFn_apply _ index)

/-- Read the same original whole-chord program vector retained before the source views and output heads. -/
private def middleChordPrograms := middleSegmentSources.programs

/-- Read the same complete original RationalSource bank without executing another program constructor. -/
private def middleChordSources := middleSegmentSources.sources

/-- The same retained chord-source view reads the actual previously constructed program. -/
private theorem middleChordSourceProgramOriginal (index : Fin middleLeaves.length) :
    (middleChordSources.get index).program = middleChordPrograms index :=
  middleSegmentSources.source_program index

/-- Actual retained source views derive each original chord program's genuine angular admission. -/
private theorem middleChordAdmitted (index : Fin middleLeaves.length) :
    (middleChordPrograms index).Admits ((middleChordPreparations.get index).turningCoefficient 1) :=
  middleSegmentSources.admitted index

/-- The retained chord program has its exact original physical-cell factory and coefficient caches. -/
private theorem middleChordProgramOriginal (index : Fin middleLeaves.length) :
    Turning.Prepared.segmentProgramOriginal (middleLeafPreparations.get index) (middleSourceCells.get index)
      (middleChordFirst index) (middleChordLast index) (middleChordFirstOriginal index) (middleChordLastOriginal index)
      (fun time _ => Circle.circle_denominator_ne 1 time)
      (middleChords index) (middleChordOriginal index) (middleChordPreparations.get index)
      (middleChordPivots index) (vectorOfFn_apply _ index)
      (middleChordFloors index) (middleChordCeilings index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
      (middleChordExpressions index) (vectorOfFn_apply _ index)
      (middleChordNumeratorBounds index) (vectorOfFn_apply _ index)
      (middleChordReciprocals index) (vectorOfFn_apply _ index)
      (middleChordScaledNumerators index) (middleChordResiduals index)
      (vectorOfFn_apply _ index) (vectorOfFn_apply _ index) (middleChordBlocks index) (vectorOfFn_apply _ index)
      (middleChordPrograms index) := middleSegmentSources.program_original index

/-- Retain the actual missing chord source heads once from their original materialized program bank. -/
private def middleChordHeads := middleSegmentSources.heads

/-- Every retained chord head is the same original whole program's completed output. -/
private theorem middleChordHeadOriginal (index : Fin middleLeaves.length) :
    middleChordHeads index = (middleChordPrograms index).output := middleSegmentSources.head_original index

/-- Every paired side is one of its two executable finite coordinates. -/
private theorem middlePairCases (side : Fin 2) : side = 0 ∨ side = 1 :=
  (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side

/-- Select the original physical source or the same already-materialized target curve without reconstruction. -/
private def middlePairCurves (index : Fin middleLeaves.length) (side : Fin 2) : RationalCurve :=
  if side = 0 then Circle.circle 1 else middleChords index

/-- Select the same original physical leaf bounds or actual target unit interval. -/
private def middlePairIntervals (index : Fin middleLeaves.length) (side : Fin 2) : Rat.Interval.Bounds :=
  if side = 0 then (middleLeafAt index).1 else ⟨0, 1, by decide⟩

/-- Adopt both original preparations through their exact selected source and interval indices. -/
private def middlePairPreparations (index : Fin middleLeaves.length) (side : Fin 2) :
    Turning.Prepared (middlePairCurves index side) (middlePairIntervals index side).lower
      (middlePairIntervals index side).upper := by
  if same : side = 0 then
    cases same
    exact middleLeafPreparations.get index
  else
    have other : side = 1 := (middlePairCases side).resolve_left same
    cases other
    exact middleChordPreparations.get index

/-- Compute only the new target cleared-coordinate derivative tables once. -/
private def middleChordPartials := vectorOfFn (fun index : Fin middleLeaves.length =>
  (middleChordPreparations.get index).edge.derivatives)

/-- Both sides retain their actual existing original cleared derivative banks. -/
private def middlePairPartials := vectorOfFn (fun index : Fin middleLeaves.length =>
  vectorOfFn (fun side : Fin 2 => if side = 0 then middlePartials else middleChordPartials index))

/-- Every selected derivative bank has its exact original preparation provenance. -/
private theorem middlePairPartialsOriginal (index : Fin middleLeaves.length) (side : Fin 2) :
    (middlePairPartials index) side = (middlePairPreparations index side).edge.derivatives := by
  dsimp only [middlePairPartials]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rcases middlePairCases side with rfl | rfl
  · rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    change middlePartials = (middleLeafPreparations.get index).edge.derivatives
    rewrite [show middleLeafPreparations.get index = _ from DependentVector.ofFn_get _ index]
    rfl
  · rewrite [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact vectorOfFn_apply _ index

/-- Read the same actual retained source cell's coordinate choice once. -/
private def middlePairAxes := vectorOfFn (fun index : Fin middleLeaves.length => (middleSourceCells.get index).axis)

/-- Materialize both selected pivot-table views from the retained physical preparations. -/
private def middlePairPivots := vectorOfFn (fun index : Fin middleLeaves.length => vectorOfFn (fun side : Fin 2 =>
  if middlePairAxes index then (middlePairPreparations index side).edge.imagPart else
    (middlePairPreparations index side).edge.realPart))

/-- Materialize both actual oriented transverse tables once. -/
private def middlePairTransverses := vectorOfFn (fun index : Fin middleLeaves.length => vectorOfFn
  (fun side : Fin 2 => if middlePairAxes index then -(middlePairPreparations index side).edge.realPart else
    (middlePairPreparations index side).edge.imagPart))

/-- Read each pivot derivative from the same original coordinate-derivative bank. -/
private def middlePairPivotDerivatives := vectorOfFn (fun index : Fin middleLeaves.length => vectorOfFn
  (fun side : Fin 2 => if middlePairAxes index then ((middlePairPartials index) side).get 1 else
    ((middlePairPartials index) side).get 0))

/-- Read the positive transverse derivative or differentiate its newly materialized negative table once.

The original positive coordinate derivatives are not recomputed. The
negative transverse is a distinct retained table for the same ratio chart.
-/
private def middlePairTransverseDerivatives := vectorOfFn (fun index : Fin middleLeaves.length => vectorOfFn
  (fun side : Fin 2 => if middlePairAxes index then
    Polynomial.Dense.Derivative.derivative ((middlePairTransverses index) side) else
    ((middlePairPartials index) side).get 1))

/-- The cached pivot retains its exact selected original coordinate-table identity. -/
private theorem middlePairPivotsOriginal (index : Fin middleLeaves.length) (side : Fin 2) :
    (middlePairPivots index) side =
      if middlePairAxes index then (middlePairPreparations index side).edge.imagPart else
        (middlePairPreparations index side).edge.realPart := by
  dsimp only [middlePairPivots]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The cached transverse retains its exact original oriented-coordinate identity. -/
private theorem middlePairTransversesOriginal (index : Fin middleLeaves.length) (side : Fin 2) :
    (middlePairTransverses index) side =
      if middlePairAxes index then -(middlePairPreparations index side).edge.realPart else
        (middlePairPreparations index side).edge.imagPart := by
  dsimp only [middlePairTransverses]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The original cached real-coordinate derivative is its literal finite formal derivative table. -/
private theorem middlePairRealPartial (index : Fin middleLeaves.length) (side : Fin 2) :
    ((middlePairPartials index) side).get 0 =
      Polynomial.Dense.Derivative.derivative (middlePairPreparations index side).edge.realPart := by
  rewrite [middlePairPartialsOriginal]
  dsimp only [Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_left (by decide)]
  rfl

/-- The original cached imaginary-coordinate derivative is its literal finite formal derivative table. -/
private theorem middlePairImaginaryPartial (index : Fin middleLeaves.length) (side : Fin 2) :
    ((middlePairPartials index) side).get 1 =
      Polynomial.Dense.Derivative.derivative (middlePairPreparations index side).edge.imagPart := by
  rewrite [middlePairPartialsOriginal]
  dsimp only [Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_right (by decide)]
  rfl

/-- Each supplied pivot derivative retains its genuine original formal derivative identity. -/
private theorem middlePairPivotDerivativesOriginal (index : Fin middleLeaves.length) (side : Fin 2) :
    (middlePairPivotDerivatives index) side =
      Polynomial.Dense.Derivative.derivative ((middlePairPivots index) side) := by
  dsimp only [middlePairPivotDerivatives]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, middlePairPivotsOriginal]
  cases same : middlePairAxes index with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
      exact middlePairRealPartial index side
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (rfl : (true : Bool) = true)]
      exact middlePairImaginaryPartial index side

/-- The supplied transverse derivative retains its actual finite formal identity, including the negative table. -/
private theorem middlePairTransverseDerivativesOriginal (index : Fin middleLeaves.length) (side : Fin 2) :
    (middlePairTransverseDerivatives index) side =
      Polynomial.Dense.Derivative.derivative ((middlePairTransverses index) side) := by
  dsimp only [middlePairTransverseDerivatives]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  cases same : middlePairAxes index with
  | false =>
      simp only [-eq_self, -iff_self, ite_eq_right (by decide : (false : Bool) ≠ true)]
      rewrite [middlePairTransversesOriginal, same]
      exact middlePairImaginaryPartial index side
  | true =>
      simp only [-eq_self, -iff_self, ite_eq_left (rfl : (true : Bool) = true)]
      rfl

/-- The original saved floor list has one reading per retained physical source leaf. -/
private theorem middleLeafFloorCount : middleLeafFloors.length = middleLeaves.length :=
  Data.List.Map.length_map _ _

/-- Read the already-materialized original pivot floor at the same physical leaf occurrence. -/
private def middleSavedLeafFloor (index : Fin middleLeaves.length) : Rational :=
  middleLeafFloors[index.val]'(middleLeafFloorCount.symm ▸ index.isLt)

/-- The bounded cached floor reading belongs to the same original strict leaf certificate. -/
private theorem middleSavedLeafFloorOriginal (index : Fin middleLeaves.length) :
    middleSavedLeafFloor index = (middleSourceCells.get index).pivotCertificate.squaredFloor := by
  have saved := Data.List.Map.getElem_map (fun leaf => leaf.2.pivotCertificate.squaredFloor)
    middleLeaves index.val index.isLt (middleLeafFloorCount.symm ▸ index.isLt)
  have cell := DependentVector.ofFn_get
    (fun index : Fin middleLeaves.length =>
      middlePrepared.coverLeaf (middleLeafAt index) (middleLeafPreparations.get index) rfl rfl) index
  exact saved.trans ((congrArg (fun cell => cell.pivotCertificate.squaredFloor) cell).trans
    (middlePrepared.coverLeaf_squaredFloor (middleLeafAt index)
      (middleLeafPreparations.get index) rfl rfl)).symm

/-- Construct one original indexed local source bank from the same saved tables and physical floors. -/
private def middleSlopeSources := Turning.Prepared.SlopeSources.ofCaches
  middlePairCurves middlePairIntervals middlePairPreparations (fun index => middleSourceCells.get index)
  middleChordFirst middleChordLast middlePairAxes middlePairPivots middlePairTransverses
  middlePairPivotDerivatives middlePairTransverseDerivatives (fun index => vectorOfFn_apply _ index)
  middlePairPivotsOriginal middlePairTransversesOriginal
  middlePairPivotDerivativesOriginal middlePairTransverseDerivativesOriginal
  middleSavedLeafFloor middleChordFloors middleSavedLeafFloorOriginal (fun index => by
    rewrite [show middlePairAxes index = _ from vectorOfFn_apply _ index]
    exact vectorOfFn_apply _ index)

/-- Read the one retained four-Horner/two-Taylor bank on the same original polynomial tables. -/
private def middlePairValues := middleSlopeSources.values

/-- Read the same certified source and chord floors from the retained local bank. -/
private def middlePairFloors := middleSlopeSources.floors

/-- Read each original source-derived finite radius without repeating its bound arithmetic. -/
private def middlePairRadii := middleSlopeSources.radii

/-- Read the original reciprocal factors cached before all source comparison requests. -/
private def middlePairFactors := middleSlopeSources.factors

/-- Reuse the genuine symmetric circle sources retained by the one original local construction. -/
private def middlePairCircleSources := middleSlopeSources.sources

/-- Reuse the original circle differential and coordinate banks for each common-primitive interval. -/
private def middlePairCirclePreparations := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  middlePrepared.restrict (-middlePairRadii index) (middlePairRadii index))

/-- Cache each actual half-scaled common circle program once. -/
private def middlePairCommon := vectorOfFn (fun index : Fin middleLeaves.length =>
  (middlePairCircleSources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical))

/-- Select the same original source and target program owners without any new factory. -/
private def middlePairPrograms (index : Fin middleLeaves.length) (side : Fin 2) :=
  if side = 0 then middleLeafPrograms index else middleChordPrograms index

/-- The original selected source pivot is the SAME retained strict cell's actual polynomial. -/
private theorem middleSourcePivotOriginal (index : Fin middleLeaves.length) :
    (middlePairPivots index) 0 = (middleSourceCells.get index).pivot := by
  rewrite [middlePairPivotsOriginal,
    show middlePairAxes index = _ from vectorOfFn_apply _ index]
  exact (middleSourceCells.get index).pivot_axis.symm

/-- The original selected source transverse is the SAME retained strict cell's actual oriented table. -/
private theorem middleSourceTransverseOriginal (index : Fin middleLeaves.length) :
    (middlePairTransverses index) 0 = (middleSourceCells.get index).transverse := by
  rewrite [middlePairTransversesOriginal,
    show middlePairAxes index = _ from vectorOfFn_apply _ index]
  exact (middleSourceCells.get index).transverse_axis.symm

/-- The actual physical side retains the same strict source certificate floor. -/
private theorem middleSourceFloorOriginal (index : Fin middleLeaves.length) :
    (middlePairFloors index) 0 = (middleSourceCells.get index).pivotCertificate.squaredFloor :=
  middleSlopeSources.sourceFloor_original index

/-- The target side retains its actual endpoint-square minimum and SAME selected source axis. -/
private theorem middleTargetFloorOriginal (index : Fin middleLeaves.length) :
    (middlePairFloors index) 1 =
      min ((if middlePairAxes index then (middleChordFirst index).im else (middleChordFirst index).re) ^ 2)
        ((if middlePairAxes index then (middleChordLast index).im else (middleChordLast index).re) ^ 2) :=
  middleSlopeSources.targetFloor_original index

/-- Both selected source and chord geometric observations are retained before local primitive comparison. -/
private def middleSourceGeometries := vectorOfFn (fun index : Fin middleLeaves.length =>
  (middleLeafPrograms index).geometric)

/-- Cache the new target program geometric views once, preserving the same original models and allowances. -/
private def middleChordGeometries := vectorOfFn (fun index : Fin middleLeaves.length =>
  (middleChordPrograms index).geometric)

/-- Retain the exact ordered word of independently constructed physical endpoint-chord sources. -/
private def middleChordWord := middleLeafPositions.map (fun index => middleChordPrograms index)

/-- Build the missing target whole fold once from those same retained actual output heads. -/
private def middleChordOutput :=
  Coherent.Additive.Sum.sumList (middleLeafPositions.map (fun index => middleChordHeads index))

/-- The actual target head fold has its exact original ordered program-output provenance. -/
private theorem middleChordOutputOriginal : middleChordOutput = RefinementProgram.outputSum middleChordWord := by
  have original : middleLeafPositions.map (fun index => middleChordHeads index) =
      middleLeafPositions.map (fun index => (middleChordPrograms index).output) :=
    Data.List.Map.map_congr_left (fun index _ => middleChordHeadOriginal index)
  have mapped := (Data.List.Map.map_map (fun program : RefinementProgram => program.output)
    (fun index => middleChordPrograms index) middleLeafPositions).symm
  exact (congrArg Coherent.Additive.Sum.sumList (original.trans mapped)).trans
    (RefinementProgram.outputSum_eq_sumList middleChordWord).symm

/-- The selected physical source retains the original whole preparation's same raw angular expression. -/
private theorem middlePairRawOriginal (index : Fin middleLeaves.length) :
    middleRaw = (middlePairPreparations index 0).turningExpression ((middlePairPartials index) 0) 1 := by
  dsimp only [middlePairPartials]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, ite_eq_left (rfl : (0 : Fin 2) = 0)]
  change middleRaw = (middleLeafPreparations.get index).turningExpression middlePartials 1
  rewrite [show middleLeafPreparations.get index = _ from DependentVector.ofFn_get _ index]
  exact (middlePrepared.turningExpression_restrict middlePartials 1
    (middleLeafInterval index).start (middleLeafInterval index).finish).symm

/-- The actual source/chord comparison retains both previously supplied whole-output owners exactly. -/
private def MiddleChordComparison :=
  { actual : RefinementProgram.OutputSumComparison middleLeafWord middleChordWord //
    actual.first = middleLeafOutput ∧ actual.last = middleChordOutput }

/-- Genuine leaf/chord coordinate bounds and a shared finite kernel primitive derive the actual source comparison.

All geometry, original source and target programs, output heads, quotient
bounds and common circle sources are retained actual caches. Only the
missing local comparison vector and original proper-tail presentations are
constructed here; neither a source-output equality nor a winding count is
an input. The same supplied whole folds are adopted directly.
-/
private def middleLeafChordComparison : MiddleChordComparison :=
  let actual := Turning.Prepared.segment_word_compare_ofSources
    middlePairCurves middlePairIntervals middlePairPreparations middlePairAxes
    (fun index side => (middlePairPartials index) side) middlePairPartialsOriginal
    (fun index side => (middlePairPivots index) side) (fun index side => (middlePairTransverses index) side)
    (fun index side => (middlePairPivotDerivatives index) side)
    (fun index side => (middlePairTransverseDerivatives index) side)
    middlePairPivotsOriginal middlePairTransversesOriginal
    middlePairPivotDerivativesOriginal middlePairTransverseDerivativesOriginal
    middlePairRadii middlePairFactors middleSlopeSources.factor_original
    (fun index => middleSourceCells.get index) middleSourcePivotOriginal middleSourceTransverseOriginal
    middleChordFirst middleChordLast middleChordFirstOriginal middleChordLastOriginal
    (fun _ time _ => Circle.circle_denominator_ne 1 time) middleChordOriginal (fun _ => rfl)
    (fun index side => (middlePairValues.get index).get side) (fun index side => (middlePairFloors index) side)
    middleSourceFloorOriginal middleTargetFloorOriginal (fun index => by
      rewrite [show middlePairRadii index = _ from middleSlopeSources.radius_original index]
      exact Basic.le_refl _)
    middlePairPrograms middlePairCommon
    middleLeafHeads middleChordHeads middleSourceGeometries middleChordGeometries
    middleLeafHeadOriginal middleChordHeadOriginal
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    (fun _ => middleRaw) middlePairRawOriginal
    (fun _ => middleFloor) (fun _ => middleRealBounds.value + middleImaginaryBounds.value)
    (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value)))
    (fun index => middleLeafSources.get index) (fun _ => rfl)
    (fun index => middleChordPreparations.get index) middleChordPivots (fun index => vectorOfFn_apply _ index)
    middleChordFloors middleChordCeilings (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index)
    middleChordExpressions (fun index => vectorOfFn_apply _ index)
    middleChordNumeratorBounds (fun index => vectorOfFn_apply _ index)
    middleChordReciprocals (fun index => vectorOfFn_apply _ index)
    middleChordScaledNumerators middleChordResiduals (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index) middleChordBlocks (fun index => vectorOfFn_apply _ index)
    middleChordProgramOriginal _ _ _ (fun index => middlePairCircleSources.get index)
    (fun index => vectorOfFn_apply _ index)
    middleLeafPositions middleLeafOutput middleChordOutput middleLeafOutputOriginal middleChordOutputOriginal
  ⟨actual, Turning.Prepared.segment_word_compare_ofSources_original
    middlePairCurves middlePairIntervals middlePairPreparations middlePairAxes
    (fun index side => (middlePairPartials index) side) middlePairPartialsOriginal
    (fun index side => (middlePairPivots index) side) (fun index side => (middlePairTransverses index) side)
    (fun index side => (middlePairPivotDerivatives index) side)
    (fun index side => (middlePairTransverseDerivatives index) side)
    middlePairPivotsOriginal middlePairTransversesOriginal
    middlePairPivotDerivativesOriginal middlePairTransverseDerivativesOriginal
    middlePairRadii middlePairFactors middleSlopeSources.factor_original
    (fun index => middleSourceCells.get index) middleSourcePivotOriginal middleSourceTransverseOriginal
    middleChordFirst middleChordLast middleChordFirstOriginal middleChordLastOriginal
    (fun _ time _ => Circle.circle_denominator_ne 1 time) middleChordOriginal (fun _ => rfl)
    (fun index side => (middlePairValues.get index).get side) (fun index side => (middlePairFloors index) side)
    middleSourceFloorOriginal middleTargetFloorOriginal (fun index => by
      rewrite [show middlePairRadii index = _ from middleSlopeSources.radius_original index]
      exact Basic.le_refl _)
    middlePairPrograms middlePairCommon
    middleLeafHeads middleChordHeads middleSourceGeometries middleChordGeometries
    middleLeafHeadOriginal middleChordHeadOriginal
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    (fun _ => middleRaw) middlePairRawOriginal
    (fun _ => middleFloor) (fun _ => middleRealBounds.value + middleImaginaryBounds.value)
    (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value)))
    (fun index => middleLeafSources.get index) (fun _ => rfl)
    (fun index => middleChordPreparations.get index) middleChordPivots (fun index => vectorOfFn_apply _ index)
    middleChordFloors middleChordCeilings (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index)
    middleChordExpressions (fun index => vectorOfFn_apply _ index)
    middleChordNumeratorBounds (fun index => vectorOfFn_apply _ index)
    middleChordReciprocals (fun index => vectorOfFn_apply _ index)
    middleChordScaledNumerators middleChordResiduals (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index) middleChordBlocks (fun index => vectorOfFn_apply _ index)
    middleChordProgramOriginal _ _ _ (fun index => middlePairCircleSources.get index)
    (fun index => vectorOfFn_apply _ index)
    middleLeafPositions middleLeafOutput middleChordOutput middleLeafOutputOriginal middleChordOutputOriginal⟩

/-- Read the same actual source/chord comparison on the two retained whole-output owners. -/
private def middleLeafChordMeaning : Equivalence.NamedEquivalent middleLeafOutput.name middleChordOutput.name :=
  middleLeafChordComparison.val.onOutputs middleLeafOutput middleChordOutput
    middleLeafChordComparison.property.1 middleLeafChordComparison.property.2

/-- Actual source estimates connect the SAME old anchored middle head to the retained physical endpoint-chord word. -/
private def middleAnchoredChordMeaning :
    Equivalence.NamedEquivalent middleRealOutput.name middleChordOutput.name :=
  middleWholeOutputComparison.symm.trans (middleLeafWholeComparison.trans middleLeafChordMeaning)

/-- Pay an actual finite comparison request on both original anchored/chord output owners without source replay. -/
private def middleAnchoredChordRequest (sourceStart targetStart : Nat)
    (tolerance : Rational) (positive : 0 < tolerance) :=
  middleAnchoredChordMeaning.compare sourceStart targetStart tolerance positive

/-- The genuine anchored-to-chord request preserves both independent actual start indices. -/
example (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (middleAnchoredChordRequest sourceStart targetStart tolerance positive).leftIndex ∧
      targetStart ≤ (middleAnchoredChordRequest sourceStart targetStart tolerance positive).rightIndex :=
  ⟨(middleAnchoredChordRequest sourceStart targetStart tolerance positive).left_ge,
    (middleAnchoredChordRequest sourceStart targetStart tolerance positive).right_ge⟩

/-- Adopt the original middle-window resolution and its two saved normalization samples without another source scan. -/
private def middleComparedLeaves := middleScan.resolution.comparedLeaves (by decide : (0 : Rational) < 1)
  middleScan.traversal.initial middleScan.traversal.terminal

/-- The compared event occurrences are precisely the SAME saved original strict source leaves. -/
private theorem middleComparedInventory :
    middleComparedLeaves.map (fun entry => entry.1.coverLeaf) = middleLeaves := by
  have actual := middleScan.resolution.comparedLeaves_cover (by decide : (0 : Rational) < 1)
    middleScan.traversal.initial middleScan.traversal.terminal
  exact actual.trans (congrArg (fun cover => cover.leaves) middleScan.cover_eq).symm

/-- The saved source positions retain their original bounded occurrence count in the compared event list. -/
private theorem middleComparedCount : middleLeaves.length = middleComparedLeaves.length := by
  have actual := congrArg List.length middleComparedInventory
  rewrite [Data.List.Map.length_map] at actual
  exact actual.symm

/-- Read each actual original compared event once at its same saved source occurrence position. -/
private def middleComparedEntries := vectorOfFn (fun index : Fin middleLeaves.length =>
  middleComparedLeaves[(Fin.cast middleComparedCount index).val]'(Fin.cast middleComparedCount index).isLt)

/-- Every saved event occurrence retains exactly its original physical leaf and strict certificate. -/
private theorem middleComparedEntryOriginal (index : Fin middleLeaves.length) :
    (middleComparedEntries index).1.coverLeaf = middleLeafAt index := by
  have bound : (Fin.cast middleComparedCount index).val <
      (middleComparedLeaves.map (fun entry => entry.1.coverLeaf)).length := by
    rewrite [Data.List.Map.length_map]
    exact (Fin.cast middleComparedCount index).isLt
  have mapped := Data.List.Map.getElem_map (fun entry => entry.1.coverLeaf) middleComparedLeaves
    (Fin.cast middleComparedCount index).val (Fin.cast middleComparedCount index).isLt bound
  have retained := getElem_congr middleComparedInventory (Eq.refl (Fin.cast middleComparedCount index).val) bound
  exact (congrArg (fun entry : Plane.Turn.Path.Winding.Resolution.LeafComparison middlePrepared.edge 1 =>
    entry.1.coverLeaf) (vectorOfFn_apply _ index)).trans (mapped.symm.trans retained)

/-- The actual local comparison has the same already-retained source preparation edge. -/
private theorem middleComparedEdge (index : Fin middleLeaves.length) :
    middlePrepared.edge.restrict (middleComparedEntries index).1.1.lower
      (middleComparedEntries index).1.1.upper = (middleLeafPreparations.get index).edge := by
  have actual := congrArg (fun leaf : Plane.Turn.Path.Cover.Leaf middlePrepared.edge =>
    middlePrepared.edge.restrict leaf.1.lower leaf.1.upper) (middleComparedEntryOriginal index)
  rewrite [show middleLeafPreparations.get index =
    middlePrepared.restrict (middleLeafInterval index).start (middleLeafInterval index).finish from
      DependentVector.ofFn_get _ _]
  exact actual

/-- Adopt every original event comparison on the SAME saved physical source preparation without another scan. -/
private def middleSourceComparisons := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  (middleComparedEntries index).2.cast (middleComparedEdge index))

/-- Each original source comparison keeps the actual same physical leaf interval. -/
private theorem middleSourceComparisonInterval (index : Fin middleLeaves.length) :
    (middleSourceComparisons.get index).interval = (middleLeafAt index).1 := by
  have member : middleComparedEntries index ∈ middleComparedLeaves := by
    rewrite [show middleComparedEntries index =
      middleComparedLeaves[(Fin.cast middleComparedCount index).val]'(Fin.cast middleComparedCount index).isLt from
        vectorOfFn_apply _ _]
    exact List.getElem_mem _
  have actual := middleScan.resolution.comparedLeaves_entry (by decide : (0 : Rational) < 1)
    middleScan.traversal.initial middleScan.traversal.terminal (middleComparedEntries index) member
  rewrite [show middleSourceComparisons.get index =
    (middleComparedEntries index).2.cast (middleComparedEdge index) from DependentVector.ofFn_get _ _]
  exact (Plane.Turn.Path.Winding.Comparison.cast_interval _ _).trans
    (actual.1.trans (congrArg (fun leaf : Plane.Turn.Path.Cover.Leaf middlePrepared.edge => leaf.1)
      (middleComparedEntryOriginal index)))

/-- The SAME original source cells adopt only their comparison interval indices. -/
private def middleComparisonCells : DependentVector (fun index : Fin middleLeaves.length =>
    Plane.Turn.Path.HalfPlane (middleLeafPreparations.get index).edge
      (middleSourceComparisons.get index).interval) :=
  DependentVector.ofFn (fun index => Eq.mp
    (congrArg (Plane.Turn.Path.HalfPlane (middleLeafPreparations.get index).edge)
      (middleSourceComparisonInterval index).symm) (middleSourceCells.get index))

/-- Construct actual whole-chord clearance from original source certificates and the already-saved endpoint minima. -/
private def middleChordClearances := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  Turning.Prepared.halfPlane_segment_clearance (middleLeafPreparations.get index) (middleSourceCells.get index)
    (middleChordFirst index) (middleChordLast index) (middleChordFirstOriginal index) (middleChordLastOriginal index)
    (fun time _ => Circle.circle_denominator_ne 1 time) (middleChords index) (middleChordOriginal index)
    (middleChordPreparations.get index) (middleChordPivots index) (vectorOfFn_apply _ _)
    (middleChordFloors index) (vectorOfFn_apply _ _))

/-- Each missing target resolution is independently scanned once on the SAME cached physical chord. -/
private def middleChordResolutions := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  Plane.Turn.Path.Winding.Resolution.scan (middleChordClearances.get index) (by decide : (0 : Rational) < 1))

/-- Each actual chord comparison retains its independent resolution and its own missing endpoint normalizations. -/
private def middleChordComparisons := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  Plane.Turn.Path.Winding.Comparison.ofResolution (by decide : (0 : Rational) < 1)
    (middleChordPreparations.get index).edge_start.symm (middleChordPreparations.get index).edge_stop.symm
    (middleChordResolutions.get index))

/-- Genuine physical endpoints and the same strict source certificates identify both independent scan readings.

The target scanner has its own original clearance/resolution and missing
endpoint normalizations. Actual point equations identify its normalized
directions with the retained source samples. The original coordinate-product
laws derive full signed crossing, lifted turn and raw-path agreement.
-/
private theorem middleChordScanReadbacks (index : Fin middleLeaves.length) :
    (middleChordComparisons.get index).traversal.crossings =
        (middleSourceComparisons.get index).traversal.crossings ∧
      (middleChordComparisons.get index).traversal.turn =
        (middleSourceComparisons.get index).traversal.turn ∧
      (middleChordPreparations.get index).edge.doubledWinding =
        (middleLeafPreparations.get index).edge.doubledWinding := by
  let chord := (middleChordPreparations.get index).cast (middleChordOriginal index)
  have edge := ((middleChordPreparations.get index).cast_edge (middleChordOriginal index)).symm
  let scanned := (middleChordComparisons.get index).cast edge
  have first : middleChordFirst index =
      (Circle.circle 1).point (middleSourceComparisons.get index).interval.lower :=
    (middleChordFirstOriginal index).trans (congrArg (fun time => (Circle.circle 1).point time)
      (congrArg Rat.Interval.Bounds.lower (middleSourceComparisonInterval index)).symm)
  have last : middleChordLast index =
      (Circle.circle 1).point (middleSourceComparisons.get index).interval.upper :=
    (middleChordLastOriginal index).trans (congrArg (fun time => (Circle.circle 1).point time)
      (congrArg Rat.Interval.Bounds.upper (middleSourceComparisonInterval index)).symm)
  have defined (time : Rational) (_ : (middleSourceComparisons.get index).interval.Contains time) :
      (Circle.circle 1).denominatorAt time ≠ 0 := Circle.circle_denominator_ne 1 time
  have actual : scanned.traversal.crossings = (middleSourceComparisons.get index).traversal.crossings ∧
      scanned.traversal.turn = (middleSourceComparisons.get index).traversal.turn ∧
        chord.edge.doubledWinding = (middleLeafPreparations.get index).edge.doubledWinding := by
    cases retained : middleComparisonCells.get index with
    | real certificate =>
        exact (middleLeafPreparations.get index).segment_scan_readbacks (middleSourceComparisons.get index)
          false (middleLeafPreparations.get index).edge.realPart rfl (.sampled certificate) defined
          (middleChordFirst index) (middleChordLast index) first last chord scanned
    | imaginary certificate =>
        exact (middleLeafPreparations.get index).segment_scan_readbacks (middleSourceComparisons.get index)
          true (middleLeafPreparations.get index).edge.imagPart rfl (.sampled certificate) defined
          (middleChordFirst index) (middleChordLast index) first last chord scanned
    | realBound bound =>
        exact (middleLeafPreparations.get index).segment_scan_readbacks (middleSourceComparisons.get index)
          false (middleLeafPreparations.get index).edge.realPart rfl (.bounded bound rfl) defined
          (middleChordFirst index) (middleChordLast index) first last chord scanned
    | imaginaryBound bound =>
        exact (middleLeafPreparations.get index).segment_scan_readbacks (middleSourceComparisons.get index)
          true (middleLeafPreparations.get index).edge.imagPart rfl (.bounded bound rfl) defined
          (middleChordFirst index) (middleChordLast index) first last chord scanned
  have raw := actual.2.2
  dsimp only [chord] at raw
  rewrite [Turning.Prepared.cast_edge] at raw
  exact ⟨((middleChordComparisons.get index).cast_crossings edge).symm.trans actual.1,
    (Plane.Turn.Path.Winding.Comparison.cast_turn edge _).symm.trans actual.2.1, raw⟩

/-- The supplied source scans exhaust the same original whole comparison's retained compared-leaf inventory. -/
private theorem middleComparedEntriesOriginal : List.ofFn middleComparedEntries =
    middleScan.resolution.comparedLeaves middleScan.traversal.positive middleScan.traversal.initial
      middleScan.traversal.terminal := by
  change List.ofFn (fun index => middleComparedEntries index) = middleComparedLeaves
  have identity (entries : List (Plane.Turn.Path.Winding.Resolution.LeafComparison middlePrepared.edge 1)) :
      entries.map (fun entry => entry) = entries := by
    induction entries with
    | nil => rfl
    | cons entry remaining retained =>
        change entry :: remaining.map (fun value => value) = entry :: remaining
        exact congrArg (fun tail => entry :: tail) retained
  exact (ofFn_congr (fun index => vectorOfFn_apply _ index)).trans
    ((ofFn_map_cast middleComparedLeaves middleComparedCount (fun entry => entry)).trans (identity _))

/-- The complete actual physical chord word has the SAME independently retained source scanner's signed crossing sum. -/
private theorem middleChordCrossings :
    (middleLeafPositions.map (fun index => (middleChordComparisons.get index).traversal.crossings)).foldr Int.add 0 =
      middleScan.traversal.crossings := by
  apply middlePrepared.cover_segment_crossings middleScan middleComparedEntries ?_
    (fun _ : Fin middleLeaves.length => Circle.circle 1)
    (fun index => (middleLeafInterval index).start) (fun index => (middleLeafInterval index).finish)
    middleLeafPreparations middleComparedEdge middleSourceComparisons
    (fun index => DependentVector.ofFn_get _ index) middleComparisonCells
    (fun _ time _ => Circle.circle_denominator_ne 1 time)
    middleChordFirst middleChordLast
    (fun index => (middleChordFirstOriginal index).trans (congrArg (fun time => (Circle.circle 1).point time)
      (congrArg Rat.Interval.Bounds.lower (middleSourceComparisonInterval index)).symm))
    (fun index => (middleChordLastOriginal index).trans (congrArg (fun time => (Circle.circle 1).point time)
      (congrArg Rat.Interval.Bounds.upper (middleSourceComparisonInterval index)).symm))
    middleChords middleChordOriginal middleChordPreparations middleChordComparisons
  exact middleComparedEntriesOriginal

/-- The independently retained local scans also preserve their complete original lifted turns and raw indices. -/
example (index : Fin middleLeaves.length) :
    (middleChordComparisons.get index).traversal.turn = (middleSourceComparisons.get index).traversal.turn ∧
      (middleChordPreparations.get index).edge.doubledWinding =
        (middleLeafPreparations.get index).edge.doubledWinding :=
  (middleChordScanReadbacks index).2

example :
    (middleLeafPositions.map (fun index => (middleChordComparisons.get index).traversal.crossings)).foldr
      Int.add 0 = 0 :=
  middleChordCrossings.trans middleScan_crossings

/-- The original source certificate proves the saved chord floor and common-sign physical endpoint evidence. -/
private theorem middleChordEndpointBounds (index : Fin middleLeaves.length) :
    0 < middleChordFloors index ∧
      middleChordFloors index ≤
        (if (middleSourceCells.get index).axis then (middleChordFirst index).im else (middleChordFirst index).re) ^ 2 ∧
      middleChordFloors index ≤
        (if (middleSourceCells.get index).axis then (middleChordLast index).im else (middleChordLast index).re) ^ 2 ∧
      0 < (if (middleSourceCells.get index).axis then (middleChordFirst index).im else (middleChordFirst index).re) *
        (if (middleSourceCells.get index).axis then (middleChordLast index).im else (middleChordLast index).re) :=
  (middleLeafPreparations.get index).segment_endpoint_floor (middleSourceCells.get index).axis
    (middleSourceCells.get index).pivot (middleSourceCells.get index).pivot_axis
    (middleSourceCells.get index).pivotCertificate (middleChordFirst index) (middleChordLast index)
    (middleChordFirstOriginal index) (middleChordLastOriginal index) (Circle.circle_denominator_ne 1 _)
    (Circle.circle_denominator_ne 1 _) (middleChordFloors index) (vectorOfFn_apply _ _)

/-- Genuine saved endpoint geometry bounds the same original chord preparation on its whole unit interval. -/
private theorem middleChordNormBounds (index : Fin middleLeaves.length) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    middleChordFloors index ≤ ((middleChordPreparations.get index).position 1 time).norm ∧
      ((middleChordPreparations.get index).position 1 time).norm ≤ middleChordCeilings index := by
  have floor := middleChordEndpointBounds index
  have actual := Turning.Prepared.segment_interval_norm_bounds (middleChords index)
    (middleChordFirst index) (middleChordLast index) (middleChordOriginal index)
    (middleChordPreparations.get index) (middleSourceCells.get index).axis (middleChordPivots index)
    (vectorOfFn_apply _ _) (middleChordFloors index) (middleChordCeilings index) floor.1.le
    floor.2.1 floor.2.2.1 floor.2.2.2.le (vectorOfFn_apply _ _) 0 1
    (by constructor <;> decide) (by constructor <;> decide) (middleChordPreparations.get index) time lower upper
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
  exact actual

/-- Each physical chord retains its own original exhaustive coordinate-axis partition once. -/
private def middleChordPartitions := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  Line.Radial.partition (middleChordFirst index) (middleChordLast index))

/-- Exact dependent radial-cell caches retain the same source curves, partitions and unit turning parameter. -/
private abbrev MiddleChordCellBanks := DependentVector (fun index : Fin middleLeaves.length =>
  CellPrograms (middleChords index) (middleChordFirst index) (middleChordLast index) 1
    (middleChordPartitions.get index))

/-- Construct each missing radial row through the SAME general factory used by original metric face sources.

The actual source floor/ceiling, reciprocal and block already exist outside
all row callbacks. Each new cell retains its physical and projected
preparations, rational tables, genuine admitted program and completed head.
-/
private def middleChordCellBanks : MiddleChordCellBanks := DependentVector.ofFn (fun index =>
  Turning.Prepared.halfPlane_segment_cellPrograms
    (middleLeafPreparations.get index) (middleSourceCells.get index)
    (middleChordFirst index) (middleChordLast index) (middleChordFirstOriginal index) (middleChordLastOriginal index)
    (fun time _ => Circle.circle_denominator_ne 1 time) (middleChords index) (middleChordOriginal index)
    (middleChordPreparations.get index) (middleChordPivots index) (vectorOfFn_apply _ _)
    (middleChordFloors index) (middleChordCeilings index) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
    (middleChordReciprocals index) (middleChordBlocks index) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
    (middleChordPartitions.get index) ⟨middleChords index, rfl⟩)

/-- Each saved radial row retains the complete original factory on all its actual original cache inputs. -/
private theorem middleChordCellBankOriginal (index : Fin middleLeaves.length) :
    middleChordCellBanks.get index =
      CellPrograms.ofBounds (middleChords index) (middleChordFirst index) (middleChordLast index)
        (middleChordOriginal index) 1 (middleChordPartitions.get index) ⟨middleChords index, rfl⟩
        (middleChordPreparations.get index) (middleChordFloors index) (middleChordCeilings index)
        (middleChordReciprocals index) (middleChordBlocks index) (middleChordEndpointBounds index).1
        (middleChordNormBounds index) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) := by
  rewrite [show middleChordCellBanks.get index = _ from DependentVector.ofFn_get _ index]
  exact Turning.Prepared.halfPlane_segment_cellPrograms_original
    (middleLeafPreparations.get index) (middleSourceCells.get index)
    (middleChordFirst index) (middleChordLast index) (middleChordFirstOriginal index) (middleChordLastOriginal index)
    (fun time _ => Circle.circle_denominator_ne 1 time) (middleChords index) (middleChordOriginal index)
    (middleChordPreparations.get index) (middleChordPivots index) (vectorOfFn_apply _ _)
    (middleChordFloors index) (middleChordCeilings index) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
    (middleChordReciprocals index) (middleChordBlocks index) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
    (middleChordPartitions.get index) ⟨middleChords index, rfl⟩
    (middleChordEndpointBounds index).1 (middleChordNormBounds index)

/-- Exact original preparation ownership survives the geometry-derived radial source supplier. -/
example (index : Fin middleLeaves.length) (cell : Fin (middleChordPartitions.get index).count) :
    ((middleChordCellBanks.get index).get cell).1 =
      (middleChordPreparations.get index).restrict
        (Line.Radial.cellAt (middleChordPartitions.get index) cell).lower
        (Line.Radial.cellAt (middleChordPartitions.get index) cell).upper := by
  rewrite [middleChordCellBankOriginal index]
  exact CellPrograms.ofBounds_physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cell

/-- Physical-piece views read the same stored preparations without rebuilding any derivative cache. -/
private def middleRadialPhysical := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  DependentVector.ofFn (CellPrograms.physical (middleChordCellBanks.get index)))

/-- The original bounded cell-program rows read only the programs stored by that same retained factory. -/
private def middleRadialPrograms := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  vectorOfFn (CellPrograms.program (middleChordCellBanks.get index)))

/-- Each actual radial source genuinely admits its SAME retained physical preparation coefficient. -/
private theorem middleRadialAdmitted (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    ((middleRadialPrograms.get index) cell).Admits
      (((middleRadialPhysical.get index).get cell).turningCoefficient 1) := by
  dsimp only [middleRadialPrograms, middleRadialPhysical]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get, vectorOfFn_apply, DependentVector.ofFn_get]
  exact CellPrograms.admitted (middleChordCellBanks.get index) cell

/-- The actual radial heads read the SAME completed original outputs already stored by the shared factory. -/
private def middleRadialHeads := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  vectorOfFn (CellPrograms.head (middleChordCellBanks.get index)))

/-- Each supplied head has its exact original stored program provenance without a second output construction. -/
private theorem middleRadialHeadsOriginal (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialHeads.get index) cell = ((middleRadialPrograms.get index) cell).output := by
  dsimp only [middleRadialHeads, middleRadialPrograms]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  exact CellPrograms.head_original (middleChordCellBanks.get index) cell

/-- Each physical chord starts at its same original bounded shared cut point. -/
private def middleChordStarts (index : Fin middleLeaves.length) :=
  (Fin.cast middlePhysicalCount.symm index).castSucc

/-- Each physical chord finishes at the next original bounded shared cut point. -/
private def middleChordFinishes (index : Fin middleLeaves.length) :=
  (Fin.cast middlePhysicalCount.symm index).succ

/-- The actual radial occurrence word retains every bounded cell in the SAME original physical chord order. -/
private def middleRadialOccurrences := Source.Primitive.wordCells (point := middleCutPoints)
  (starts := middleChordStarts) (finishes := middleChordFinishes) middleChordPartitions middleLeafPositions

/-- The actual flattened source-program word reads the same retained programme at each original cell occurrence. -/
private def middleRadialWord := middleRadialOccurrences.map
  (fun occurrence => (middleRadialPrograms.get occurrence.1) occurrence.2)

/-- Build the missing complete radial output once from the already completed stored original heads. -/
private def middleRadialOutput := Coherent.Additive.Sum.sumList
  (middleRadialOccurrences.map (fun occurrence => (middleRadialHeads.get occurrence.1) occurrence.2))

/-- The complete cached radial output has its exact original flattened program-word provenance. -/
private theorem middleRadialOutputOriginal : middleRadialOutput = RefinementProgram.outputSum middleRadialWord := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList _ = Coherent.Additive.Sum.sumList
    ((middleRadialOccurrences.map (fun occurrence => (middleRadialPrograms.get occurrence.1) occurrence.2)).map
      (fun program => program.output))
  rewrite [Data.List.Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Data.List.Map.map_congr_left
  intro occurrence _
  exact middleRadialHeadsOriginal occurrence.1 occurrence.2

/-- Cache the missing complete radial geometric fold once on the same actual program word. -/
private def middleRadialGeometric := RefinementProgram.geometricSum middleRadialWord

/-- Cache the missing whole-chord geometric fold separately, retaining the original chord programs and order. -/
private def middleChordWholeGeometric := RefinementProgram.geometricSum middleChordWord

/-- The genuine whole-sample comparison adopts the original physical and chord output/geometric folds.

All original programs, heads, coordinate bounds, common primitives and
source-constructor witnesses are shared with the existing leaf comparison.
Only this missing whole-sample comparison is constructed; it consumes the
two saved whole geometric observations and creates no per-head geometry.
-/
private def middleLeafChordWholeComparison : MiddleChordComparison :=
  let actual := Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations
    middlePairCurves middlePairIntervals middlePairPreparations middlePairAxes
    (fun index side => (middlePairPartials index) side) middlePairPartialsOriginal
    (fun index side => (middlePairPivots index) side) (fun index side => (middlePairTransverses index) side)
    (fun index side => (middlePairPivotDerivatives index) side)
    (fun index side => (middlePairTransverseDerivatives index) side)
    middlePairPivotsOriginal middlePairTransversesOriginal
    middlePairPivotDerivativesOriginal middlePairTransverseDerivativesOriginal
    middlePairRadii middlePairFactors middleSlopeSources.factor_original
    (fun index => middleSourceCells.get index) middleSourcePivotOriginal middleSourceTransverseOriginal
    middleChordFirst middleChordLast middleChordFirstOriginal middleChordLastOriginal
    (fun _ time _ => Circle.circle_denominator_ne 1 time) middleChordOriginal (fun _ => rfl)
    (fun index side => (middlePairValues.get index).get side) (fun index side => (middlePairFloors index) side)
    middleSourceFloorOriginal middleTargetFloorOriginal (fun index => by
      rewrite [show middlePairRadii index = _ from middleSlopeSources.radius_original index]
      exact Basic.le_refl _)
    middlePairPrograms middlePairCommon
    middleLeafHeads middleChordHeads middleLeafHeadOriginal middleChordHeadOriginal
    (fun _ => middleRaw) middlePairRawOriginal
    (fun _ => middleFloor) (fun _ => middleRealBounds.value + middleImaginaryBounds.value)
    (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value)))
    (fun index => middleLeafSources.get index) (fun _ => rfl)
    (fun index => middleChordPreparations.get index) middleChordPivots (fun index => vectorOfFn_apply _ index)
    middleChordFloors middleChordCeilings (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index)
    middleChordExpressions (fun index => vectorOfFn_apply _ index)
    middleChordNumeratorBounds (fun index => vectorOfFn_apply _ index)
    middleChordReciprocals (fun index => vectorOfFn_apply _ index)
    middleChordScaledNumerators middleChordResiduals (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index) middleChordBlocks (fun index => vectorOfFn_apply _ index)
    middleChordProgramOriginal _ _ _ (fun index => middlePairCircleSources.get index)
    (fun index => vectorOfFn_apply _ index)
    middleLeafPositions middleLeafOutput middleChordOutput middleLeafOutputOriginal middleChordOutputOriginal
    middleLeafGeometric middleChordWholeGeometric rfl rfl
  ⟨actual, Turning.Prepared.segment_word_compare_ofSourcesAndWholeObservations_original
    middlePairCurves middlePairIntervals middlePairPreparations middlePairAxes
    (fun index side => (middlePairPartials index) side) middlePairPartialsOriginal
    (fun index side => (middlePairPivots index) side) (fun index side => (middlePairTransverses index) side)
    (fun index side => (middlePairPivotDerivatives index) side)
    (fun index side => (middlePairTransverseDerivatives index) side)
    middlePairPivotsOriginal middlePairTransversesOriginal
    middlePairPivotDerivativesOriginal middlePairTransverseDerivativesOriginal
    middlePairRadii middlePairFactors middleSlopeSources.factor_original
    (fun index => middleSourceCells.get index) middleSourcePivotOriginal middleSourceTransverseOriginal
    middleChordFirst middleChordLast middleChordFirstOriginal middleChordLastOriginal
    (fun _ time _ => Circle.circle_denominator_ne 1 time) middleChordOriginal (fun _ => rfl)
    (fun index side => (middlePairValues.get index).get side) (fun index side => (middlePairFloors index) side)
    middleSourceFloorOriginal middleTargetFloorOriginal (fun index => by
      rewrite [show middlePairRadii index = _ from middleSlopeSources.radius_original index]
      exact Basic.le_refl _)
    middlePairPrograms middlePairCommon
    middleLeafHeads middleChordHeads middleLeafHeadOriginal middleChordHeadOriginal
    (fun _ => middleRaw) middlePairRawOriginal
    (fun _ => middleFloor) (fun _ => middleRealBounds.value + middleImaginaryBounds.value)
    (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value)))
    (fun index => middleLeafSources.get index) (fun _ => rfl)
    (fun index => middleChordPreparations.get index) middleChordPivots (fun index => vectorOfFn_apply _ index)
    middleChordFloors middleChordCeilings (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index)
    middleChordExpressions (fun index => vectorOfFn_apply _ index)
    middleChordNumeratorBounds (fun index => vectorOfFn_apply _ index)
    middleChordReciprocals (fun index => vectorOfFn_apply _ index)
    middleChordScaledNumerators middleChordResiduals (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index) middleChordBlocks (fun index => vectorOfFn_apply _ index)
    middleChordProgramOriginal _ _ _ (fun index => middlePairCircleSources.get index)
    (fun index => vectorOfFn_apply _ index)
    middleLeafPositions middleLeafOutput middleChordOutput middleLeafOutputOriginal middleChordOutputOriginal
    middleLeafGeometric middleChordWholeGeometric rfl rfl⟩

/-- Retain each exact bounded radial row in its original physical chord order. -/
private def middleRadialRows := vectorOfFn (fun index : Fin middleLeaves.length =>
  List.ofFn (fun cell : Fin (middleChordPartitions.get index).count => (middleRadialPrograms.get index) cell))

/-- The whole/chord-cell comparison retains the same two completed supplied output folds. -/
private def MiddleRadialComparison :=
  { actual : RefinementProgram.OutputSumComparison middleChordWord middleRadialWord //
    actual.first = middleChordOutput ∧ actual.last = middleRadialOutput }

/-- True whole and cell admissions derive the ordered chord-to-radial source comparison.

The original chord programs, heads and complete output are supplied caches.
Every target source is the actual bounded cell of its same partition, with
its genuine admission derived by the shared whole-bound factory. Both
materialized geometric folds and both whole outputs enter the comparison;
no scanner count or source equality is a premise.
-/
private def middleChordRadialComparison : MiddleRadialComparison :=
  let actual := Turning.Prepared.partition_word_compare middleChords
    (fun index => Line.Radial.cuts (middleChordFirst index) (middleChordLast index))
    middleChordPartitions (fun index => Line.Radial.cellAt (middleChordPartitions.get index))
    (fun _ _ => rfl) middleChordPreparations middleRadialPhysical middleChordPrograms middleRadialPrograms
    1 middleChordAdmitted middleRadialAdmitted middleRadialRows (fun index => vectorOfFn_apply _ index)
    middleLeafPositions middleRadialOccurrences (Source.Primitive.wordCells_eq _ _)
    middleChordHeads middleChordHeadOriginal middleRadialHeads middleRadialHeadsOriginal
    middleChordOutput middleRadialOutput middleChordWholeGeometric middleRadialGeometric
    middleChordOutputOriginal middleRadialOutputOriginal rfl rfl
  ⟨actual, Turning.Prepared.partition_word_compare_original middleChords
    (fun index => Line.Radial.cuts (middleChordFirst index) (middleChordLast index))
    middleChordPartitions (fun index => Line.Radial.cellAt (middleChordPartitions.get index))
    (fun _ _ => rfl) middleChordPreparations middleRadialPhysical middleChordPrograms middleRadialPrograms
    1 middleChordAdmitted middleRadialAdmitted middleRadialRows (fun index => vectorOfFn_apply _ index)
    middleLeafPositions middleRadialOccurrences (Source.Primitive.wordCells_eq _ _)
    middleChordHeads middleChordHeadOriginal middleRadialHeads middleRadialHeadsOriginal
    middleChordOutput middleRadialOutput middleChordWholeGeometric middleRadialGeometric
    middleChordOutputOriginal middleRadialOutputOriginal rfl rfl⟩

/-- Read the derived source comparison on the same retained whole chord and radial outputs. -/
private def middleChordRadialMeaning : Equivalence.NamedEquivalent middleChordOutput.name middleRadialOutput.name :=
  middleChordRadialComparison.val.onOutputs middleChordOutput middleRadialOutput
    middleChordRadialComparison.property.1 middleChordRadialComparison.property.2

/-- The same original anchored source head reaches the genuinely admitted exhaustive radial-cell source word. -/
private def middleAnchoredRadialMeaning :
    Equivalence.NamedEquivalent middleRealOutput.name middleRadialOutput.name :=
  middleAnchoredChordMeaning.trans middleChordRadialMeaning

/-- Read each same stored original radial matrix into its exact bounded row view. -/
private def middleRadialMatrices := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  vectorOfFn (CellPrograms.matrix (middleChordCellBanks.get index)))

/-- The bounded matrix view retains its same original stored matrix entry. -/
private theorem middleRadialMatrixRead (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialMatrices.get index) cell = CellPrograms.matrix (middleChordCellBanks.get index) cell := by
  dsimp only [middleRadialMatrices]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- The stored physical endpoints and selected cell determine that same actual radial matrix. -/
private theorem middleRadialMatrixOriginal (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialMatrices.get index) cell = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (middleChordFirst index) (middleChordLast index)
        (Line.Radial.cellAt (middleChordPartitions.get index) cell)) (middleChordFirst index) (middleChordLast index) :=
  (middleRadialMatrixRead index cell).trans (CellPrograms.matrix_original (middleChordCellBanks.get index) cell)

/-- Read the original stored affine-restricted radial matrices once. -/
private def middleRadialRestricted := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  vectorOfFn (CellPrograms.restricted (middleChordCellBanks.get index)))

/-- Each restricted view retains the same original matrix and actual physical cell endpoints. -/
private theorem middleRadialRestrictedOriginal (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialRestricted.get index) cell = Homography.Parameter.restrict ((middleRadialMatrices.get index) cell)
      (Line.Radial.cellAt (middleChordPartitions.get index) cell).lower
      (Line.Radial.cellAt (middleChordPartitions.get index) cell).upper := by
  dsimp only [middleRadialRestricted]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, middleRadialMatrixRead]
  exact CellPrograms.restricted_original (middleChordCellBanks.get index) cell

/-- Read the same stored whole-cell radial projection denominator floors once. -/
private def middleRadialMinimum := DependentVector.ofFn (fun index : Fin middleLeaves.length =>
  vectorOfFn (CellPrograms.minimum (middleChordCellBanks.get index)))

/-- Each original projection floor has its same retained endpoint, quadrant and physical-cell provenance. -/
private theorem middleRadialMinimumOriginal (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialMinimum.get index) cell = Line.Radial.floor
      (Line.Radial.quadrant (middleChordFirst index) (middleChordLast index)
        (Line.Radial.cellAt (middleChordPartitions.get index) cell))
      (middleChordFirst index) (middleChordLast index) (Line.Radial.cellAt (middleChordPartitions.get index) cell) := by
  dsimp only [middleRadialMinimum]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  exact CellPrograms.minimum_original (middleChordCellBanks.get index) cell

/-- Adopt the original projected preparations under their exact already-stored matrix readbacks. -/
private def middleRadialProjected : DependentVector (fun index : Fin middleLeaves.length =>
    DependentVector (fun cell : Fin (middleChordPartitions.get index).count =>
      Turning.Prepared (Line.Radial.project (middleChords index) ((middleRadialMatrices.get index) cell))
        (Line.Radial.cellAt (middleChordPartitions.get index) cell).lower
        (Line.Radial.cellAt (middleChordPartitions.get index) cell).upper)) :=
  DependentVector.ofFn (fun index => DependentVector.ofFn (fun cell =>
    (CellPrograms.projected (middleChordCellBanks.get index) cell).cast
      (congrArg (Line.Radial.project (middleChords index)) (middleRadialMatrixRead index cell).symm)))

/-- Each adopted projected entry retains the complete same original preparation and its derivative caches. -/
private theorem middleRadialProjectedOriginal (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    HEq ((middleRadialProjected.get index).get cell)
      (CellPrograms.projected (middleChordCellBanks.get index) cell) := by
  dsimp only [middleRadialProjected]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact Turning.Prepared.cast_original _ _

/-- The actual cut-point word is an exact endpoint path in the same retained original occurrence order. -/
private theorem middleChordPath : PathBoundary.PathEndpoints middleChordStarts middleChordFinishes middleLeafPositions
    (0 : Fin (middlePhysicalIntervals.length + 1)) (Fin.last middlePhysicalIntervals.length) := by
  let vertex (entry : Fin (middleLeaves.length + 1)) : Fin (middlePhysicalIntervals.length + 1) :=
    ⟨entry.val, by rewrite [middlePhysicalCount]; exact entry.isLt⟩
  dsimp only [middleLeafPositions]
  have actual := PathBoundary.pathEndpoints_consecutive middleLeaves.length vertex
    middleChordStarts middleChordFinishes
    (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
  exact (actual.castStart (Fin.ext rfl)).castFinish (Fin.ext middlePhysicalCount.symm)

/-- The first shared cut point is the physical point at the SAME retained source scanner's initial sample. -/
private theorem middleInitialCutOriginal : middleCutPoints 0 = (Circle.circle 1).point middleScan.interval.lower := by
  have actual := Partition.Interval.Chain.endpoint_initial middlePhysicalChain
  have scanned : middleScan.interval.lower = (1 / 3 : Rational) :=
    middleScan.start_eq.trans middlePrepared.edge_start
  exact (vectorOfFn_apply _ _).trans (congrArg (Circle.circle 1).point
    ((vectorOfFn_apply _ _).trans (actual.trans scanned.symm)))

/-- The final shared cut point is the physical point at the SAME retained source scanner's terminal sample. -/
private theorem middleTerminalCutOriginal : middleCutPoints (Fin.last middlePhysicalIntervals.length) =
    (Circle.circle 1).point middleScan.interval.upper := by
  have actual := Partition.Interval.Chain.endpoint_last middlePhysicalIntervals (2 / 3)
  have scanned : middleScan.interval.upper = (2 / 3 : Rational) :=
    middleScan.stop_eq.trans middlePrepared.edge_stop
  exact (vectorOfFn_apply _ _).trans (congrArg (Circle.circle 1).point
    ((vectorOfFn_apply _ _).trans (actual.trans scanned.symm)))

/-- Read the same original initial sample's completed normalization without constructing another direction. -/
private def middleFirstPhase := middleScan.traversal.initial.direction

/-- Read the same original terminal sample's completed normalization without constructing another direction. -/
private def middleLastPhase := middleScan.traversal.terminal.direction

/-- Positive original denominator scaling identifies the saved initial normalization with its actual cut point. -/
private theorem middleFirstPhaseOriginal : middleFirstPhase.value =
    Direction.normalizedPair (⟨(middleCutPoints 0).re, (middleCutPoints 0).im⟩ : Pair Rational 1) := by
  have original := congrArg Direction.value middleScan.traversal.initial.direction_eq
  change Direction.normalizedPair _ = middleFirstPhase.value at original
  have physical : middlePrepared.position 1 middleScan.interval.lower =
      (⟨(middleCutPoints 0).re, (middleCutPoints 0).im⟩ : Pair Rational 1) :=
    Pair.ext (congrArg Gaussian.Basic.re middleInitialCutOriginal).symm
      (congrArg Gaussian.Basic.im middleInitialCutOriginal).symm
  exact original.symm.trans ((middlePrepared.normalized_sample 1 _ middleScan.traversal.initial
    (Circle.circle_denominator_ne 1 _)).trans (congrArg Direction.normalizedPair physical))

/-- The same original terminal normalization has the true final cut-point provenance. -/
private theorem middleLastPhaseOriginal : middleLastPhase.value =
    Direction.normalizedPair (⟨(middleCutPoints (Fin.last middlePhysicalIntervals.length)).re,
      (middleCutPoints (Fin.last middlePhysicalIntervals.length)).im⟩ : Pair Rational 1) := by
  have original := congrArg Direction.value middleScan.traversal.terminal.direction_eq
  change Direction.normalizedPair _ = middleLastPhase.value at original
  have physical : middlePrepared.position 1 middleScan.interval.upper =
      (⟨(middleCutPoints (Fin.last middlePhysicalIntervals.length)).re,
        (middleCutPoints (Fin.last middlePhysicalIntervals.length)).im⟩ : Pair Rational 1) :=
    Pair.ext (congrArg Gaussian.Basic.re middleTerminalCutOriginal).symm
      (congrArg Gaussian.Basic.im middleTerminalCutOriginal).symm
  exact original.symm.trans ((middlePrepared.normalized_sample 1 _ middleScan.traversal.terminal
    (Circle.circle_denominator_ne 1 _)).trans (congrArg Direction.normalizedPair physical))

/-- Cache the missing four actual canonical diamond curves in their original quadrant order. -/
private def middleCanonicalCurves := vectorOfFn Line.Radial.diamondSide

/-- Cache each same original canonical curve's actual derivative and preparation once. -/
private def middleCanonicalPreparations := DependentVector.ofFn (fun entry : Fin 4 =>
  Turning.Prepared.ofCurve (middleCanonicalCurves entry) 0 1)

/-- Construct one genuine positive-D1 source bank adopting those same retained canonical curves and preparations. -/
private def middleCanonical := Source.ofPrepared 1 (by decide) middleCanonicalCurves (vectorOfFn_apply _)
  middleCanonicalPreparations

/-- The same genuine four-program source supplies one retained certified period program. -/
private def middleCanonicalPeriod := middleCanonical.periodProgram

/-- Complete each same original canonical quarter output once. -/
private def middleCanonicalHeads := vectorOfFn (fun entry : Fin 4 => (middleCanonical.programs entry).output)

/-- Fold the same retained four completed heads in the original source-program order. -/
private def middleCanonicalOutput := Coherent.Additive.Sum.sumList
  [middleCanonicalHeads 0, middleCanonicalHeads 1, middleCanonicalHeads 2, middleCanonicalHeads 3]

/-- The retained period output has its literal same-source ordered program-fold provenance. -/
private theorem middleCanonicalOutputOriginal : middleCanonicalOutput =
    RefinementProgram.outputSum middleCanonical.word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList [middleCanonicalHeads 0, middleCanonicalHeads 1,
    middleCanonicalHeads 2, middleCanonicalHeads 3] = Coherent.Additive.Sum.sumList
    [(middleCanonical.programs 0).output, (middleCanonical.programs 1).output,
      (middleCanonical.programs 2).output, (middleCanonical.programs 3).output]
  rewrite [show middleCanonicalHeads 0 = _ from vectorOfFn_apply _ _,
    show middleCanonicalHeads 1 = _ from vectorOfFn_apply _ _,
    show middleCanonicalHeads 2 = _ from vectorOfFn_apply _ _,
    show middleCanonicalHeads 3 = _ from vectorOfFn_apply _ _]
  rfl

/-- Materialize the missing canonical whole geometric fold on the same original four-program word. -/
private def middleCanonicalGeometric := RefinementProgram.geometricSum middleCanonical.word

/-- Retain the two same-source complete period folds without another construction. -/
private def middleCanonicalFolds := (middleCanonicalOutput, middleCanonicalGeometric)

/-- Construct only the missing initial canonical prefix from the SAME saved physical endpoint normalization. -/
private def middleFirstPrefix := Source.Endpoint.Prefix.ofDirection middleCanonical middleFirstPhase

/-- Construct only the missing terminal canonical prefix from the SAME saved physical endpoint normalization. -/
private def middleLastPrefix := Source.Endpoint.Prefix.ofDirection middleCanonical middleLastPhase

/-- Retain the completed initial prefix output once. -/
private def middleFirstPrefixOutput := middleFirstPrefix.program.output

/-- Retain the completed terminal prefix output once. -/
private def middleLastPrefixOutput := middleLastPrefix.program.output

/-- Materialize the genuine preceding-quarter and initial-prefix folds from retained original heads. -/
private def middleFirstRaw := Source.Endpoint.folds middleCanonical middleFirstPrefix.quadrant
  middleFirstPrefix.program middleCanonicalHeads middleFirstPrefixOutput

/-- Materialize the genuine preceding-quarter and terminal-prefix folds from retained original heads. -/
private def middleLastRaw := Source.Endpoint.folds middleCanonical middleLastPrefix.quadrant
  middleLastPrefix.program middleCanonicalHeads middleLastPrefixOutput

/-- Apply the original included-cut convention to the same retained initial endpoint and period folds. -/
private def middleFirstEndpoint := Source.Endpoint.ofFolds middleFirstPrefix.quadrant middleFirstPrefix.time
  middleFirstRaw middleCanonicalFolds

/-- Apply the original included-cut convention to the same retained terminal endpoint and period folds. -/
private def middleLastEndpoint := Source.Endpoint.ofFolds middleLastPrefix.quadrant middleLastPrefix.time
  middleLastRaw middleCanonicalFolds

/-- The actual initial cut point is nonzero by the SAME original scanner and true quotient domain. -/
private theorem middleFirstNonzero :
    (⟨(middleCutPoints 0).re, (middleCutPoints 0).im⟩ : Pair Rational 1) ≠ 0 := by
  have inside : middlePrepared.edge.start ≤ middleScan.interval.lower ∧
      middleScan.interval.lower ≤ middlePrepared.edge.stop := by
    rewrite [← middleScan.start_eq, ← middleScan.stop_eq]
    exact ⟨Basic.le_refl _, middleScan.interval.valid⟩
  have actual := middlePrepared.point_nonzero_of_comparison 1 middleScan _ inside
    (Circle.circle_denominator_ne 1 _)
  intro zero
  apply actual
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change (middleCutPoints 0).re = 0 at real
  change (middleCutPoints 0).im = 0 at imaginary
  exact middleInitialCutOriginal.symm.trans (Gaussian.Basic.ext real imaginary)

/-- The actual terminal cut point remains nonzero through the same original scanner and domain. -/
private theorem middleLastNonzero :
    (⟨(middleCutPoints (Fin.last middlePhysicalIntervals.length)).re,
      (middleCutPoints (Fin.last middlePhysicalIntervals.length)).im⟩ : Pair Rational 1) ≠ 0 := by
  have inside : middlePrepared.edge.start ≤ middleScan.interval.upper ∧
      middleScan.interval.upper ≤ middlePrepared.edge.stop := by
    rewrite [← middleScan.start_eq, ← middleScan.stop_eq]
    exact ⟨middleScan.interval.valid, Basic.le_refl _⟩
  have actual := middlePrepared.point_nonzero_of_comparison 1 middleScan _ inside
    (Circle.circle_denominator_ne 1 _)
  intro zero
  apply actual
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change (middleCutPoints (Fin.last middlePhysicalIntervals.length)).re = 0 at real
  change (middleCutPoints (Fin.last middlePhysicalIntervals.length)).im = 0 at imaginary
  exact middleTerminalCutOriginal.symm.trans (Gaussian.Basic.ext real imaginary)

/-- The exact canonical source statement preserves both endpoint folds and its genuine signed period coefficient. -/
private def MiddleCanonicalMeaning (coefficient : Int) :=
  Equivalence.NamedEquivalent middleRadialOutput.name
    (CoherentNamed.add
      (Coherent.Additive.subtractName middleLastEndpoint.1 middleFirstEndpoint.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (coefficient : Canonical)) middleCanonicalFolds.1)).name

/-- Actual retained radial programs and endpoint primitives derive the complete canonical source expression.

Every physical occurrence retains its original matrix, restricted map,
denominator floor, preparations, genuinely admitted program and completed
head. Both endpoint prefixes come from the original retained source samples.
One same-bank certified period and its four heads/folds supply all primitive
stages. Its coefficient is the computed independent chord scan fold;
no target admission, proposed count or desired source equality is supplied.
-/
private def middleCanonicalMeaning :
    MiddleCanonicalMeaning (Source.Primitive.wordCrossings middleChordComparisons middleLeafPositions) :=
  Source.Primitive.word_output_equivalent_of_prefixes middleCanonical middleCanonicalPeriod rfl
    middleCutPoints middleChordStarts middleChordFinishes middleChords middleChordOriginal
    middleChordPreparations middleChordComparisons middleChordPartitions
    middleRadialMatrices middleRadialRestricted middleRadialMinimum
    middleRadialMatrixOriginal middleRadialRestrictedOriginal middleRadialMinimumOriginal
    middleRadialPhysical middleRadialProjected middleRadialPrograms middleRadialAdmitted middleChordPath
    middleRadialOccurrences rfl middleRadialGeometric rfl middleFirstPhase middleLastPhase
    middleFirstPrefix middleLastPrefix middleFirstNonzero middleLastNonzero
    middleFirstPhaseOriginal middleLastPhaseOriginal
    middleFirstRaw middleLastRaw middleCanonicalFolds middleFirstEndpoint middleLastEndpoint
    (Source.Endpoint.folds_geometric _ _ _ _ _) (Source.Endpoint.folds_geometric _ _ _ _ _) rfl rfl rfl
    (fun occurrence => (middleRadialHeads.get occurrence.1) occurrence.2)
    (fun occurrence => middleRadialHeadsOriginal occurrence.1 occurrence.2)
    middleCanonicalHeads (fun entry => vectorOfFn_apply _ entry)
    middleFirstPrefixOutput middleLastPrefixOutput rfl rfl middleRadialOutput middleRadialOutputOriginal
    (Source.Endpoint.folds_output _ _ _ _ _ (fun entry => vectorOfFn_apply _ entry) rfl)
    (Source.Endpoint.folds_output _ _ _ _ _ (fun entry => vectorOfFn_apply _ entry) rfl)
    middleCanonicalOutputOriginal

/-- The derived period coefficient is the SAME original whole physical scanner's independently retained count. -/
private theorem middleCanonicalCount :
    Source.Primitive.wordCrossings middleChordComparisons middleLeafPositions = middleScan.traversal.crossings := by
  have fold (word : List (Fin middleLeaves.length)) :
      word.foldr (fun entry total => (middleChordComparisons.get entry).traversal.crossings + total) 0 =
        (word.map (fun entry => (middleChordComparisons.get entry).traversal.crossings)).foldr Int.add 0 := by
    induction word with
    | nil => rfl
    | cons entry remaining previous =>
        change (middleChordComparisons.get entry).traversal.crossings + _ =
          (middleChordComparisons.get entry).traversal.crossings + _
        exact congrArg (fun total => (middleChordComparisons.get entry).traversal.crossings + total) previous
  exact (Source.Primitive.wordCrossings_eq _ _).trans ((fold _).trans middleChordCrossings)

/-- Scalar count transport retains the SAME source comparison and every original primitive/fold cache. -/
private def middleCanonicalScannerMeaning : MiddleCanonicalMeaning middleScan.traversal.crossings :=
  Eq.ndrec (motive := MiddleCanonicalMeaning) middleCanonicalMeaning middleCanonicalCount

/-- The original anchored angular head has the derived endpoint residual plus SAME-scanner signed period source. -/
private def middleAnchoredCanonicalMeaning : Equivalence.NamedEquivalent middleRealOutput.name
    (CoherentNamed.add
      (Coherent.Additive.subtractName middleLastEndpoint.1 middleFirstEndpoint.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (middleScan.traversal.crossings : Canonical))
        middleCanonicalFolds.1)).name :=
  middleAnchoredRadialMeaning.trans middleCanonicalScannerMeaning

/-- This actual open middle arc has zero period correction by its independently proved original geometric scan. -/
private def middleCanonicalOpenMeaning : MiddleCanonicalMeaning 0 :=
  Eq.ndrec (motive := MiddleCanonicalMeaning) middleCanonicalScannerMeaning middleScan_crossings

namespace MiddleReverse

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

/-- Retain only the missing opposite-endpoint view of the original nonzero angular middle arc. -/
private def prepared := middlePrepared.restrict (2 / 3) (1 / 3)

/-- The descending preparation retains the actual original reversed cleared edge. -/
private theorem edge_original : prepared.edge = middlePrepared.edge.reverse := middlePrepared.restrict_reverse_edge

/-- Reverse the same independent original comparison without scanning the curve again. -/
private def reversal := Plane.Turn.Path.Winding.Reversal.ofComparison middleScan

/-- The actual descending cut coefficient is the negative of the same independently retained forward count. -/
private theorem crossings_eq : reversal.crossings = -middleScan.traversal.crossings :=
  Plane.Turn.Path.Winding.Reversal.ofComparison_crossings middleScan

/-- The actual original descending path retains its endpoint phases, cut convention and raw factor four. -/
private theorem raw_eq : prepared.edge.doubledWinding =
    Plane.Turn.Path.Winding.quarterPhase prepared.edge prepared.edge.stop -
      Plane.Turn.Path.Winding.quarterPhase prepared.edge prepared.edge.start + 4 * reversal.crossings := by
  rewrite [edge_original]
  exact reversal.raw_eq

/-- The same retained raw expression has its actual opposite-endpoint preparation and original partial tables. -/
private theorem raw_original : middleRaw = prepared.turningExpression middlePartials 1 :=
  (middlePrepared.turningExpression_restrict middlePartials 1 (2 / 3) (1 / 3)).symm

/-- Construct the genuinely missing reverse source once from the original whole source's reflected bounds. -/
private def source := RefinementProgram.AffineSource.ofInterval middleRaw ⟨2 / 3, 1 / 3⟩ _ _ _
  middleWhole.reverse_bounds

/-- Materialize the missing original descending physical-source output once. -/
private def output := source.program.output

/-- Materialize its missing geometric stream once beside the retained original forward stream. -/
private def geometric := source.program.geometric

/-- Genuine original bounds and complementary coefficients cancel the two actual physical source observations. -/
private def cancellation := middlePrepared.reverse_affineSources_output_zero_ofObservations prepared
  middlePartials middlePartials rfl rfl middleRaw middleRaw rfl raw_original _ _ _ _ _ _ middleWhole source
  middlePhysicalDomain middleWholeOutput output middleWholeGeometric geometric rfl rfl rfl rfl

/-- The descending physical source reads the negative of the same original anchored angular head. -/
private def anchoredMeaning : Equivalence.NamedEquivalent output.name (CoherentNamed.neg middleRealOutput).name :=
  (Coherent.Additive.equivalent_neg_of_add_zero middleWholeOutput output cancellation).trans
    (Coherent.Additive.coherentNeg_respects middleWholeOutput middleRealOutput middleWholeOutputComparison)

/-- Retain only the previously missing arithmetic reading of the same original forward endpoint and period caches. -/
private def forwardReading := CoherentNamed.add
  (Coherent.Additive.subtractName middleLastEndpoint.1 middleFirstEndpoint.1)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact (middleScan.traversal.crossings : Canonical))
    middleCanonicalFolds.1)

/-- The descending reading swaps the same endpoint caches and uses the actual negative independent scanner count. -/
private def reading := CoherentNamed.add
  (Coherent.Additive.subtractName middleFirstEndpoint.1 middleLastEndpoint.1)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact (reversal.crossings : Canonical)) middleCanonicalFolds.1)

/-- Original arithmetic operations read the same endpoint and period caches with the genuine reversed scanner sign. -/
private def readingMeaning : Equivalence.NamedEquivalent (CoherentNamed.neg forwardReading).name reading.name :=
  Source.Primitive.reversal_reading middleScan reversal rfl
    middleFirstEndpoint.1 middleLastEndpoint.1 middleCanonicalFolds.1

/-- Genuine source reversal identifies the original descending source with its same-scanner endpoint/period reading. -/
private def canonicalMeaning : Equivalence.NamedEquivalent output.name reading.name :=
  anchoredMeaning.trans ((Coherent.Additive.coherentNeg_respects middleRealOutput forwardReading
    middleAnchoredCanonicalMeaning).trans readingMeaning)

/-- The actual descending angular coefficient is nonzero, with its signed original Circle units retained. -/
private theorem coefficient : prepared.turningCoefficient 1 0 = (⟨-6 / 13, 0⟩ : Canonical) := by
  apply Canonical.ext
  · change ((1 / 3 : Rational) - 2 / 3) * Plane.Turn.Differential.eta
      ⟨((Circle.circle 1).point (2 / 3)).re, ((Circle.circle 1).point (2 / 3)).im⟩
      ⟨(prepared.differential.tangent (2 / 3)).re, (prepared.differential.tangent (2 / 3)).im⟩ = -6 / 13
    rewrite [Circle.turning_pullback 1 (by decide) prepared.differential]
    decide
  · rfl

/-- Independent starts remain paid against the actual newly retained descending source and original period reading. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (canonicalMeaning.compare first last tolerance positive).leftIndex ∧
      last ≤ (canonicalMeaning.compare first last tolerance positive).rightIndex :=
  ⟨(canonicalMeaning.compare first last tolerance positive).left_ge,
    (canonicalMeaning.compare first last tolerance positive).right_ge⟩

end MiddleReverse

/-- The physical preparation view retains every same original CellPrograms entry exactly. -/
private theorem middleRadialPhysicalRead (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialPhysical.get index).get cell = CellPrograms.physical (middleChordCellBanks.get index) cell := by
  dsimp only [middleRadialPhysical]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The actual program view reads the same saved radial source program without invoking a factory. -/
private theorem middleRadialProgramsRead (index : Fin middleLeaves.length)
    (cell : Fin (middleChordPartitions.get index).count) :
    (middleRadialPrograms.get index) cell = CellPrograms.program (middleChordCellBanks.get index) cell := by
  dsimp only [middleRadialPrograms]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- The general physical-cover facade consumes the same original completed leaf, chord and radial controllers.

The exhaustive original compared-leaf inventory supplies the integer.
All existing source programs, heads, full folds, endpoint prefixes and
independent scans remain the original caches; no stage is constructed again.
-/
private def middleRetainedLeafMeaning : Equivalence.NamedEquivalent middleLeafOutput.name
    MiddleReverse.forwardReading.name :=
  Turning.Prepared.cover_segment_canonical_ofObservations
    (count := middleLeaves.length)
    (curves := middlePairCurves)
    (intervals := middlePairIntervals)
    (preparations := middlePairPreparations)
    (imaginary := middlePairAxes)
    (partials := (fun index side => (middlePairPartials index) side))
    (partials_original := middlePairPartialsOriginal)
    (pivots := (fun index side => (middlePairPivots index) side))
    (transverses := (fun index side => (middlePairTransverses index) side))
    (pivotDerivatives := (fun index side => (middlePairPivotDerivatives index) side))
    (transverseDerivatives := (fun index side => (middlePairTransverseDerivatives index) side))
    (pivots_original := middlePairPivotsOriginal)
    (transverses_original := middlePairTransversesOriginal)
    (pivotDerivatives_original := middlePairPivotDerivativesOriginal)
    (transverseDerivatives_original := middlePairTransverseDerivativesOriginal)
    (radii := middlePairRadii)
    (factors := middlePairFactors)
    (factors_original := middleSlopeSources.factor_original)
    (cells := (fun index => middleSourceCells.get index))
    (sourcePivots_original := middleSourcePivotOriginal)
    (sourceTransverses_original := middleSourceTransverseOriginal)
    (firstPoints := middleChordFirst)
    (lastPoints := middleChordLast)
    (firstPoints_original := middleChordFirstOriginal)
    (lastPoints_original := middleChordLastOriginal)
    (defined := (fun _ time _ => Circle.circle_denominator_ne 1 time))
    (chords_original := middleChordOriginal)
    (chordIntervals_original := (fun _ => rfl))
    (values := (fun index side => (middlePairValues.get index).get side))
    (floors := (fun index side => (middlePairFloors index) side))
    (sourceFloors_original := middleSourceFloorOriginal)
    (chordFloors_original := middleTargetFloorOriginal)
    (radiusBounds := (fun index => by
      rewrite [show middlePairRadii index = _ from middleSlopeSources.radius_original index]
      exact Basic.le_refl _))
    (programs := middlePairPrograms)
    (common := middlePairCommon)
    (sourceHeads := middleLeafHeads)
    (targetHeads := middleChordHeads)
    (sourceGeometric := middleSourceGeometries)
    (targetGeometric := middleChordGeometries)
    (sourceHeads_original := middleLeafHeadOriginal)
    (targetHeads_original := middleChordHeadOriginal)
    (sourceGeometric_original := (fun index => vectorOfFn_apply _ index))
    (targetGeometric_original := (fun index => vectorOfFn_apply _ index))
    (raw := (fun _ => middleRaw))
    (rawOriginal := middlePairRawOriginal)
    (lower := (fun _ => middleFloor))
    (upper := (fun _ => middleRealBounds.value + middleImaginaryBounds.value))
    (numeratorBound := (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value))))
    (sources := (fun index => middleLeafSources.get index))
    (sourceProgramsOriginal := (fun _ => rfl))
    (chords := (fun index => middleChordPreparations.get index))
    (chordPivots := middleChordPivots)
    (chordPivotsOriginal := (fun index => vectorOfFn_apply _ index))
    (chordMinimum := middleChordFloors)
    (chordCeiling := middleChordCeilings)
    (chordMinimumOriginal := (fun index => vectorOfFn_apply _ index))
    (chordCeilingOriginal := (fun index => vectorOfFn_apply _ index))
    (chordExpressions := middleChordExpressions)
    (chordExpressionsOriginal := (fun index => vectorOfFn_apply _ index))
    (chordNumeratorBound := middleChordNumeratorBounds)
    (chordNumeratorBoundOriginal := (fun index => vectorOfFn_apply _ index))
    (chordReciprocal := middleChordReciprocals)
    (chordReciprocalOriginal := (fun index => vectorOfFn_apply _ index))
    (chordScaled := middleChordScaledNumerators)
    (chordResidual := middleChordResiduals)
    (chordScaledOriginal := (fun index => vectorOfFn_apply _ index))
    (chordResidualOriginal := (fun index => vectorOfFn_apply _ index))
    (chordBlock := middleChordBlocks)
    (chordBlockOriginal := (fun index => vectorOfFn_apply _ index))
    (chordConstructorOriginal := middleChordProgramOriginal)
    (commonLower := _)
    (commonUpper := _)
    (commonBound := _)
    (commonSources := (fun index => middlePairCircleSources.get index))
    (commonOriginal := (fun index => vectorOfFn_apply _ index))
    (Vertex := Fin (middlePhysicalIntervals.length + 1))
    (point := middleCutPoints)
    (starts := middleChordStarts)
    (finishes := middleChordFinishes)
    (pointFirstOriginal := (fun _ => rfl))
    (pointLastOriginal := (fun _ => rfl))
    (radialCurves := middleChords)
    (radialCurvesOriginal := middleChordOriginal)
    (radialWhole := middleChordPreparations)
    (radialScans := middleChordComparisons)
    (radialPartitions := middleChordPartitions)
    (radialBanks := middleChordCellBanks)
    (radialPhysical := middleRadialPhysical)
    (radialPhysicalOriginal := middleRadialPhysicalRead)
    (radialPrograms := middleRadialPrograms)
    (radialProgramsOriginal := middleRadialProgramsRead)
    (chordPrograms := middleChordPrograms)
    (chordProgramsOriginal := (fun _ => rfl))
    (word := middleLeafPositions)
    (sourceOutput := middleLeafOutput)
    (chordOutput := middleChordOutput)
    (radialOutput := middleRadialOutput)
    (sourceOutputOriginal := middleLeafOutputOriginal)
    (chordOutputOriginal := middleChordOutputOriginal)
    (radialOccurrences := middleRadialOccurrences)
    (radialInventory := rfl)
    (radialOutputOriginal := middleRadialOutputOriginal)
    (chordHeads := middleChordHeads)
    (chordHeadsOriginal := middleChordHeadOriginal)
    (radialHeads := middleRadialHeads)
    (radialHeadsOriginal := middleRadialHeadsOriginal)
    (radialRows := middleRadialRows)
    (radialRowsOriginal := (fun index => vectorOfFn_apply _ index))
    (chordGeometric := middleChordWholeGeometric)
    (radialGeometric := middleRadialGeometric)
    (chordGeometricOriginal := rfl)
    (radialGeometricOriginal := rfl)
    (canonical := middleCanonical)
    (period := middleCanonicalPeriod)
    (periodOriginal := rfl)
    (radialMatrices := middleRadialMatrices)
    (radialRestricted := middleRadialRestricted)
    (radialMinimum := middleRadialMinimum)
    (radialMatricesOriginal := middleRadialMatrixOriginal)
    (radialRestrictedOriginal := middleRadialRestrictedOriginal)
    (radialMinimumOriginal := middleRadialMinimumOriginal)
    (radialProjected := middleRadialProjected)
    (firstVertex := 0)
    (lastVertex := Fin.last middlePhysicalIntervals.length)
    (path := middleChordPath)
    (firstPhase := middleFirstPhase)
    (lastPhase := middleLastPhase)
    (initial := middleFirstPrefix)
    (terminal := middleLastPrefix)
    (firstNonzero := middleFirstNonzero)
    (lastNonzero := middleLastNonzero)
    (firstOriginal := middleFirstPhaseOriginal)
    (lastOriginal := middleLastPhaseOriginal)
    (firstRaw := middleFirstRaw)
    (lastRaw := middleLastRaw)
    (periodFold := middleCanonicalFolds)
    (firstFold := middleFirstEndpoint)
    (lastFold := middleLastEndpoint)
    (firstRawOriginal := (Source.Endpoint.folds_geometric _ _ _ _ _))
    (lastRawOriginal := (Source.Endpoint.folds_geometric _ _ _ _ _))
    (periodGeometricOriginal := rfl)
    (firstFoldOriginal := rfl)
    (lastFoldOriginal := rfl)
    (quarterHeads := middleCanonicalHeads)
    (quarterHeadsOriginal := (fun entry => vectorOfFn_apply _ entry))
    (firstHead := middleFirstPrefixOutput)
    (lastHead := middleLastPrefixOutput)
    (firstHeadOriginal := rfl)
    (lastHeadOriginal := rfl)
    (firstRawOutput := (Source.Endpoint.folds_output _ _ _ _ _ (fun entry => vectorOfFn_apply _ entry) rfl))
    (lastRawOutput := (Source.Endpoint.folds_output _ _ _ _ _ (fun entry => vectorOfFn_apply _ entry) rfl))
    (periodOutputOriginal := middleCanonicalOutputOriginal)
    (sourceComparison := middleLeafChordComparison.val)
    (sourceComparisonOriginal := rfl)
    (radialComparison := middleChordRadialComparison.val)
    (radialComparisonOriginal := rfl)
    (canonicalComparison := middleCanonicalMeaning)
    (_canonicalComparisonOriginal := rfl)
    (root := middlePrepared)
    (rootScan := middleScan)
    (entries := middleComparedEntries)
    (entriesOriginal := middleComparedEntriesOriginal)
    (scanStarts := (fun index => (middleLeafInterval index).start))
    (scanStops := (fun index => (middleLeafInterval index).finish))
    (sourceScanPreparations := middleLeafPreparations)
    (sourceScanEdges := middleComparedEdge)
    (sourceScans := middleSourceComparisons)
    (sourceScansOriginal := (fun index => DependentVector.ofFn_get _ index))
    (sourceScanCells := middleComparisonCells)
    (sourceScanDefined := (fun _ time _ => Circle.circle_denominator_ne 1 time))
    (sourceScanFirst := (fun index => (middleChordFirstOriginal index).trans
      (congrArg (fun time => (Circle.circle 1).point time)
        (congrArg Rat.Interval.Bounds.lower (middleSourceComparisonInterval index)).symm)))
    (sourceScanLast := (fun index => (middleChordLastOriginal index).trans
      (congrArg (fun time => (Circle.circle 1).point time)
        (congrArg Rat.Interval.Bounds.upper (middleSourceComparisonInterval index)).symm)))
    (wordOriginal := rfl)
    (scanReading := MiddleReverse.forwardReading) (scanReadingOriginal := rfl)

/-- The same saved whole-cover controller joins its canonical leaf controller without repeating either stage.

Every physical source, leaf/chord/radial program, head, endpoint prefix and
whole observation stays with its original completed bank. The original
exhaustive scanner supplies the canonical signed coefficient before the
actual anchored angular head inherits this whole-source reading.
-/
private def middleRetainedWholeMeaning : Equivalence.NamedEquivalent middleWholeOutput.name
    MiddleReverse.forwardReading.name :=
  Turning.Prepared.cover_whole_canonical_ofWholeObservations
    (count := middleLeaves.length)
    (curves := middlePairCurves)
    (intervals := middlePairIntervals)
    (preparations := middlePairPreparations)
    (imaginary := middlePairAxes)
    (partials := (fun index side => (middlePairPartials index) side))
    (partials_original := middlePairPartialsOriginal)
    (pivots := (fun index side => (middlePairPivots index) side))
    (transverses := (fun index side => (middlePairTransverses index) side))
    (pivotDerivatives := (fun index side => (middlePairPivotDerivatives index) side))
    (transverseDerivatives := (fun index side => (middlePairTransverseDerivatives index) side))
    (pivots_original := middlePairPivotsOriginal)
    (transverses_original := middlePairTransversesOriginal)
    (pivotDerivatives_original := middlePairPivotDerivativesOriginal)
    (transverseDerivatives_original := middlePairTransverseDerivativesOriginal)
    (radii := middlePairRadii)
    (factors := middlePairFactors)
    (factors_original := middleSlopeSources.factor_original)
    (cells := (fun index => middleSourceCells.get index))
    (sourcePivots_original := middleSourcePivotOriginal)
    (sourceTransverses_original := middleSourceTransverseOriginal)
    (firstPoints := middleChordFirst)
    (lastPoints := middleChordLast)
    (firstPoints_original := middleChordFirstOriginal)
    (lastPoints_original := middleChordLastOriginal)
    (defined := (fun _ time _ => Circle.circle_denominator_ne 1 time))
    (chords_original := middleChordOriginal)
    (chordIntervals_original := (fun _ => rfl))
    (values := (fun index side => (middlePairValues.get index).get side))
    (floors := (fun index side => (middlePairFloors index) side))
    (sourceFloors_original := middleSourceFloorOriginal)
    (chordFloors_original := middleTargetFloorOriginal)
    (radiusBounds := (fun index => by
      rewrite [show middlePairRadii index = _ from middleSlopeSources.radius_original index]
      exact Basic.le_refl _))
    (programs := middlePairPrograms)
    (common := middlePairCommon)
    (sourceHeads := middleLeafHeads)
    (targetHeads := middleChordHeads)
    (sourceHeads_original := middleLeafHeadOriginal)
    (targetHeads_original := middleChordHeadOriginal)
    (raw := (fun _ => middleRaw))
    (rawOriginal := middlePairRawOriginal)
    (lower := (fun _ => middleFloor))
    (upper := (fun _ => middleRealBounds.value + middleImaginaryBounds.value))
    (numeratorBound := (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value))))
    (sources := (fun index => middleLeafSources.get index))
    (sourceProgramsOriginal := (fun _ => rfl))
    (chords := (fun index => middleChordPreparations.get index))
    (chordPivots := middleChordPivots)
    (chordPivotsOriginal := (fun index => vectorOfFn_apply _ index))
    (chordMinimum := middleChordFloors)
    (chordCeiling := middleChordCeilings)
    (chordMinimumOriginal := (fun index => vectorOfFn_apply _ index))
    (chordCeilingOriginal := (fun index => vectorOfFn_apply _ index))
    (chordExpressions := middleChordExpressions)
    (chordExpressionsOriginal := (fun index => vectorOfFn_apply _ index))
    (chordNumeratorBound := middleChordNumeratorBounds)
    (chordNumeratorBoundOriginal := (fun index => vectorOfFn_apply _ index))
    (chordReciprocal := middleChordReciprocals)
    (chordReciprocalOriginal := (fun index => vectorOfFn_apply _ index))
    (chordScaled := middleChordScaledNumerators)
    (chordResidual := middleChordResiduals)
    (chordScaledOriginal := (fun index => vectorOfFn_apply _ index))
    (chordResidualOriginal := (fun index => vectorOfFn_apply _ index))
    (chordBlock := middleChordBlocks)
    (chordBlockOriginal := (fun index => vectorOfFn_apply _ index))
    (chordConstructorOriginal := middleChordProgramOriginal)
    (commonLower := _)
    (commonUpper := _)
    (commonBound := _)
    (commonSources := (fun index => middlePairCircleSources.get index))
    (commonOriginal := (fun index => vectorOfFn_apply _ index))
    (Vertex := Fin (middlePhysicalIntervals.length + 1))
    (point := middleCutPoints)
    (starts := middleChordStarts)
    (finishes := middleChordFinishes)
    (pointFirstOriginal := (fun _ => rfl))
    (pointLastOriginal := (fun _ => rfl))
    (radialCurves := middleChords)
    (radialCurvesOriginal := middleChordOriginal)
    (radialWhole := middleChordPreparations)
    (radialScans := middleChordComparisons)
    (radialPartitions := middleChordPartitions)
    (radialBanks := middleChordCellBanks)
    (radialPhysical := middleRadialPhysical)
    (radialPhysicalOriginal := middleRadialPhysicalRead)
    (radialPrograms := middleRadialPrograms)
    (radialProgramsOriginal := middleRadialProgramsRead)
    (chordPrograms := middleChordPrograms)
    (chordProgramsOriginal := (fun _ => rfl))
    (word := middleLeafPositions)
    (sourceOutput := middleLeafOutput)
    (chordOutput := middleChordOutput)
    (radialOutput := middleRadialOutput)
    (sourceOutputOriginal := middleLeafOutputOriginal)
    (chordOutputOriginal := middleChordOutputOriginal)
    (radialOccurrences := middleRadialOccurrences)
    (radialInventory := rfl)
    (radialOutputOriginal := middleRadialOutputOriginal)
    (chordHeads := middleChordHeads)
    (chordHeadsOriginal := middleChordHeadOriginal)
    (radialHeads := middleRadialHeads)
    (radialHeadsOriginal := middleRadialHeadsOriginal)
    (radialRows := middleRadialRows)
    (radialRowsOriginal := (fun index => vectorOfFn_apply _ index))
    (chordGeometric := middleChordWholeGeometric)
    (radialGeometric := middleRadialGeometric)
    (chordGeometricOriginal := rfl)
    (radialGeometricOriginal := rfl)
    (canonical := middleCanonical)
    (period := middleCanonicalPeriod)
    (periodOriginal := rfl)
    (radialMatrices := middleRadialMatrices)
    (radialRestricted := middleRadialRestricted)
    (radialMinimum := middleRadialMinimum)
    (radialMatricesOriginal := middleRadialMatrixOriginal)
    (radialRestrictedOriginal := middleRadialRestrictedOriginal)
    (radialMinimumOriginal := middleRadialMinimumOriginal)
    (radialProjected := middleRadialProjected)
    (firstVertex := 0)
    (lastVertex := Fin.last middlePhysicalIntervals.length)
    (path := middleChordPath)
    (firstPhase := middleFirstPhase)
    (lastPhase := middleLastPhase)
    (initial := middleFirstPrefix)
    (terminal := middleLastPrefix)
    (firstNonzero := middleFirstNonzero)
    (lastNonzero := middleLastNonzero)
    (firstOriginal := middleFirstPhaseOriginal)
    (lastOriginal := middleLastPhaseOriginal)
    (firstRaw := middleFirstRaw)
    (lastRaw := middleLastRaw)
    (periodFold := middleCanonicalFolds)
    (firstFold := middleFirstEndpoint)
    (lastFold := middleLastEndpoint)
    (firstRawOriginal := (Source.Endpoint.folds_geometric _ _ _ _ _))
    (lastRawOriginal := (Source.Endpoint.folds_geometric _ _ _ _ _))
    (periodGeometricOriginal := rfl)
    (firstFoldOriginal := rfl)
    (lastFoldOriginal := rfl)
    (quarterHeads := middleCanonicalHeads)
    (quarterHeadsOriginal := (fun entry => vectorOfFn_apply _ entry))
    (firstHead := middleFirstPrefixOutput)
    (lastHead := middleLastPrefixOutput)
    (firstHeadOriginal := rfl)
    (lastHeadOriginal := rfl)
    (firstRawOutput := (Source.Endpoint.folds_output _ _ _ _ _ (fun entry => vectorOfFn_apply _ entry) rfl))
    (lastRawOutput := (Source.Endpoint.folds_output _ _ _ _ _ (fun entry => vectorOfFn_apply _ entry) rfl))
    (periodOutputOriginal := middleCanonicalOutputOriginal)
    (sourceComparison := middleLeafChordWholeComparison.val)
    (radialComparison := middleChordRadialComparison.val)
    (radialComparisonOriginal := rfl)
    (canonicalComparison := middleCanonicalMeaning)
    (_canonicalComparisonOriginal := rfl)
    (root := middlePrepared)
    (rootScan := middleScan)
    (entries := middleComparedEntries)
    (entriesOriginal := middleComparedEntriesOriginal)
    (scanStarts := (fun index => (middleLeafInterval index).start))
    (scanStops := (fun index => (middleLeafInterval index).finish))
    (sourceScanPreparations := middleLeafPreparations)
    (sourceScanEdges := middleComparedEdge)
    (sourceScans := middleSourceComparisons)
    (sourceScansOriginal := (fun index => DependentVector.ofFn_get _ index))
    (sourceScanCells := middleComparisonCells)
    (sourceScanDefined := (fun _ time _ => Circle.circle_denominator_ne 1 time))
    (sourceScanFirst := (fun index => (middleChordFirstOriginal index).trans
      (congrArg (fun time => (Circle.circle 1).point time)
        (congrArg Rat.Interval.Bounds.lower (middleSourceComparisonInterval index)).symm)))
    (sourceScanLast := (fun index => (middleChordLastOriginal index).trans
      (congrArg (fun time => (Circle.circle 1).point time)
        (congrArg Rat.Interval.Bounds.upper (middleSourceComparisonInterval index)).symm)))
    (wordOriginal := rfl)
    (scanReading := MiddleReverse.forwardReading) (scanReadingOriginal := rfl)

    (wholeProper := (by decide))
    (wholeLeaves := middleLeaves) (wholeLeavesOriginal := rfl)
    (wholePhysical := middleLeafInterval) (wholePhysicalOriginal := (fun _ => rfl))
    (wholePieces := (fun index => middleLeafPreparations.get index))
    (wholePartials := middlePartials) (wholePartialsOriginal := rfl)
    (wholeRaw := middleRaw) (wholeRawOriginal := rfl)
    (wholeLower := _) (wholeUpper := _) (wholeBound := _) (wholeSource := middleWhole)
    (wholeDefined := (fun _ _ _ => Circle.circle_denominator_ne 1 _))
    (wholeLeafLower := (fun _ => middleFloor))
    (wholeLeafUpper := (fun _ => middleRealBounds.value + middleImaginaryBounds.value))
    (wholeLeafBound := (fun index => ((middleLeafInterval index).finish - (middleLeafInterval index).start) ^ 2 *
      ((middleRealBounds.value + middleImaginaryBounds.value) *
        (middleRealDerivativeBounds.value + middleImaginaryDerivativeBounds.value))))
    (wholeSources := (fun index => middleLeafSources.get index))
    (wholeReciprocal := middlePhysicalReciprocal) (wholeReciprocalOriginal := rfl)
    (wholeItems := middleLeafPositions) (wholeItemsOriginal := rfl)
    (wholeNormalized := middleNormalizedLeaves)
    (wholeOccurrences := (fun index => Fin.cast middleNormalizedLength index))
    (wholeInventory := (ofFn_cast middleNormalizedLength (fun index => index)).symm)
    (wholeNormalizedOriginal := (fun index => getElem_ofFn _ (Fin.cast middleNormalizedLength index) index.isLt))
    (wholeWord := middleLeafWord) (wholeWordOriginal := rfl) (wholeSourceWordOriginal := rfl)
    (wholeHeads := middleLeafHeads) (wholeHeadsOriginal := middleLeafHeadOriginal)
    (wholeOutput := middleWholeOutput) (wholeOutputOriginal := rfl)
    (wholeGeometric := middleWholeGeometric) (sourceFoldGeometric := middleLeafGeometric)
    (wholeGeometricOriginal := rfl) (sourceFoldGeometricOriginal := rfl)
    (wholeMeaning := middleLeafWholeComparison) (wholeMeaningOriginal := rfl)
    (sourceChordGeometricOriginal := rfl) (sourceComparisonWholeOriginal := rfl)

/-- The same original anchored angular head inherits the general cover's derived endpoint and scanner period meaning. -/
private def middleRetainedCanonicalMeaning : Equivalence.NamedEquivalent middleRealOutput.name
    MiddleReverse.forwardReading.name :=
  middleWholeOutputComparison.symm.trans middleRetainedWholeMeaning

/-- The actual retained source reading has zero correction from its independent original scanner. -/
example : middleScan.traversal.crossings = 0 := middleScan_crossings

/-- Requested comparisons retain both independent starting stages and the same original completed arithmetic reading. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (middleRetainedCanonicalMeaning.compare first last tolerance positive).leftIndex ∧
      last ≤ (middleRetainedCanonicalMeaning.compare first last tolerance positive).rightIndex :=
  ⟨(middleRetainedCanonicalMeaning.compare first last tolerance positive).left_ge,
    (middleRetainedCanonicalMeaning.compare first last tolerance positive).right_ge⟩

namespace ImaginaryPrimitive

open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Ascending.Gaussian

/-- The same original unscaled logarithm middle program supplies its genuine complex source admission. -/
private theorem source_admitted : middleEdge.program.Admits (fun time =>
    (prepared.differential.tangent
      ((Cell.Oriented.map middleOriented).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        (Circle.circle 1).point ((Cell.Oriented.map middleOriented).eval
          (Gaussian.Cast.Path.ofCoordinate time)).re) *
      (Cell.Oriented.map middleOriented).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)) := by
  have original := Cell.Oriented.admits middleOriented (fun stage => by
    change ∃ model, ((Cell.primitive middlePhysical).program.model stage).cells = [model]
    rewrite [middlePhysical_program]
    exact middleSingletons stage)
  have programOriginal : (Cell.Oriented.primitive middleOriented).program = middleEdge.program :=
    (congrArg PrimitiveEdge.program (Cell.Oriented.forward_primitive middlePhysical)).trans middlePhysical_program
  rewrite [programOriginal] at original
  exact original

/-- Read the same original scalar kernel coefficient behind a compact exact function boundary. -/
private def kernelCoefficient (time : Rational) := Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)

/-- The original coefficient tables and retained formal window tangent identify the actual imaginary source chain. -/
private theorem chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((prepared.differential.tangent
      ((Cell.Oriented.map middleOriented).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        (Circle.circle 1).point ((Cell.Oriented.map middleOriented).eval
          (Gaussian.Cast.Path.ofCoordinate time)).re) *
      (Cell.Oriented.map middleOriented).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).im, 0⟩ : Canonical) =
      kernelCoefficient (Circle.Parameter.windowValue (1 / 3) (3 / 11) time) *
        (⟨Circle.Parameter.windowTangent (1 / 3) (3 / 11) time, 0⟩ : Canonical) :=
  (Cell.Oriented.angularCoefficient_logarithmic prepared middleOriented time lower upper).symm.trans
    (middleKernelChain time lower upper)

/-- One genuine kernel model, original singleton cell and primitive are shared at this requested stage. -/
private def ReferenceStage (stage : Nat) : Type :=
  Σ model : { actual : PathModel // actual = Circle.Source.program.model stage },
    Σ cell : { actual : CellModel // model.val.cells = [actual] },
      { actual : DensePrimitive (Primitive.displacedPolynomial cell.val) Primitive.unitBox //
        actual = DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell.val) Primitive.unitBox }

/-- Materialize the missing reference model/cell/primitive once, retaining the original source occurrences. -/
private def referenceStage (stage : Nat) : ReferenceStage stage :=
  let model := Circle.Source.program.model stage
  let cell := Circle.Source.admitted.cellOfModel stage model rfl
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
  ⟨⟨model, rfl⟩, ⟨cell, Circle.Source.admitted.cellOfModel_original stage model rfl⟩, ⟨primitive, rfl⟩⟩

/-- The retained kernel cell has its original model provenance, without requesting another model. -/
private theorem original (stage : Nat) (cache : ReferenceStage stage) :
    (Circle.Source.program.model stage).cells = [cache.2.1.val] :=
  (congrArg PathModel.cells cache.1.property.symm).trans cache.2.1.property

/-- The actual original kernel admission pays precisely the already-retained singleton cell. -/
private theorem paid (stage : Nat) (cache : ReferenceStage stage) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Gaussian.Norm.Basic.normSq (cache.2.1.val.displacement *
      Evaluation.eval cache.2.1.val.polynomial (Gaussian.Cast.Path.ofCoordinate time) -
        kernelCoefficient time) ≤ cache.2.1.val.weightedAllowance := by
  have actual := Circle.Source.admitted.cellOfModel_paid stage cache.1.val cache.1.property time lower upper
  rewrite [Circle.Source.admitted.cellOfModel_eq stage cache.1.val cache.1.property cache.2.1.val cache.2.1.property]
    at actual
  exact actual

/-- The genuine nonzero original middle source reads one retained kernel primitive directly, with no angular target. -/
private theorem sample_le (stage : Nat) (cache : ReferenceStage stage) :
    Gaussian.Norm.Basic.normSq (cache.2.2.val.value.eval (⟨2 / 3, 0⟩ : Canonical) -
      cache.2.2.val.value.eval (⟨1 / 3, 0⟩ : Canonical) -
        (⟨(middleEdge.program.model stage).integralSample.im, 0⟩ : Canonical)) ≤
      quarterRadius (4 * (64 * Circle.Source.program.errorScale + middleEdge.program.errorScale)) stage := by
  have actual := source_admitted.imaginary_reparameterization_cell_sample_le
    (reference := Circle.Source.program) (second := kernelCoefficient)
    (Circle.Parameter.windowValue (1 / 3) (3 / 11)) (Circle.Parameter.windowTangent (1 / 3) (3 / 11))
    (fun _ lower upper => Circle.Parameter.window_inside
      (by decide) (by decide) (by decide) (by decide) (by decide) lower upper)
    64 64 256 (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
    (Rat.Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)).le
    (fun _ lower upper => Circle.Parameter.window_tangent_bound
      (by decide) (by decide) (by decide) (by decide) lower upper)
    (fun _ _ xLower xUpper yLower yUpper => Circle.Parameter.window_displacement
      (by decide) (by decide) (by decide) (by decide) xLower xUpper yLower yUpper)
    (fun _ _ xLower xUpper yLower yUpper => Circle.Parameter.window_remainder
      (by decide) (by decide) (by decide) (by decide) xLower xUpper yLower yUpper)
    chain stage cache.2.1.val (original stage cache) (paid stage cache)
  dsimp only at actual
  have primitiveOriginal := congrArg
    (fun primitive : DensePrimitive (Primitive.displacedPolynomial cache.2.1.val) Primitive.unitBox => primitive.value)
    cache.2.2.property
  rewrite [← primitiveOriginal, Circle.Parameter.window_zero, Circle.Parameter.window_one,
    show ((1 / 3 : Rational) + 3 / 11) / (1 - (1 / 3) * (3 / 11)) = 2 / 3 by decide] at actual
  exact actual

/-- The actual stage builder consumes the same original nonzero source sample and retained kernel program. -/
example (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((referenceStage stage).2.2.val.value.eval (⟨2 / 3, 0⟩ : Canonical) -
      (referenceStage stage).2.2.val.value.eval (⟨1 / 3, 0⟩ : Canonical) -
        (⟨(middleEdge.program.model stage).integralSample.im, 0⟩ : Canonical)) ≤
      quarterRadius (4 * (64 * Circle.Source.program.errorScale + middleEdge.program.errorScale)) stage :=
  sample_le stage (referenceStage stage)

/-- The original nonzero restoring source compares directly with its same retained physical interval observation.

The interval wrapper derives its target admission from the actual original
AffineSource and true kernel domain. The original source/map/derivative
caches, source geometric projection and completed target controller remain
unchanged; no angular program, output, whole fold or FTC is constructed.
-/
private def intervalOutputs := Circle.Source.interval_imaginary_outputs_ofObservations
  (source := middleEdge.program) (reference := Circle.Source.program)
  source_admitted Circle.Source.admitted
  (Circle.Parameter.windowValue (1 / 3) (3 / 11)) (Circle.Parameter.windowTangent (1 / 3) (3 / 11))
  (1 / 3) (2 / 3) (Circle.Parameter.window_zero _ _) ((Circle.Parameter.window_one _ _).trans (by decide))
  (fun _ lower upper => Circle.Parameter.window_inside
    (by decide) (by decide) (by decide) (by decide) (by decide) lower upper)
  64 64 256
  (fun _ lower upper => Circle.Parameter.window_tangent_bound
    (by decide) (by decide) (by decide) (by decide) lower upper)
  (fun _ _ xLower xUpper yLower yUpper => Circle.Parameter.window_displacement
    (by decide) (by decide) (by decide) (by decide) xLower xUpper yLower yUpper)
  (fun _ _ xLower xUpper yLower yUpper => Circle.Parameter.window_remainder
    (by decide) (by decide) (by decide) (by decide) xLower xUpper yLower yUpper)
  chain 1 (1 + 2 * ((1 / 3) ^ 2 + ((2 / 3) - 1 / 3) ^ 2)) (4 * ((2 / 3) - 1 / 3) ^ 2)
  middleInterval middleGeometric middleIntervalGeometric middleProjection middleIntervalOutput
  rfl rfl rfl rfl middleIntervalHeadComparison rfl

/-- The same original projected logarithm source reads its canonical endpoints and independent scanner period.

The direct original-source estimate enters the already-retained physical
interval, source/chord and radial controllers. Their original canonical
coefficient has already been identified by the independent same scanner;
the open middle arc retains that scanner's zero count, separately from
the original twelve-program nonzero full return.
-/
private def canonicalOutputs := intervalOutputs.trans
  (middleIntervalOutputComparison.trans middleRetainedCanonicalMeaning)

/-- Retain the exact original source head comparison and completed FTC beside its derived canonical reading. -/
private def observations := (middleAngularOutputs.1, middleAnchoredFTC, canonicalOutputs)

/-- The original source, original FTC and direct canonical reading keep independently requested finite starts. -/
example (first last : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    first ≤ (observations.1.compare first last tolerance positive).leftIndex ∧
      last ≤ (observations.2.1.compare first last tolerance positive).rightIndex ∧
      last ≤ (observations.2.2.compare first last tolerance positive).rightIndex :=
  ⟨(observations.1.compare first last tolerance positive).left_ge,
    (observations.2.1.compare first last tolerance positive).right_ge,
    (observations.2.2.compare first last tolerance positive).right_ge⟩

end ImaginaryPrimitive

end TestPurelib.Approximation.Gaussian.Logarithm.Circle
