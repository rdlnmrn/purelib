module

import TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Reversal
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Mixed original logarithm source occurrences

The actual affine source on the positive line and the actual nonlinear
polynomial Cayley source retain their separate original curve owners.
Each is followed by its genuine descending cell, with unchanged original
derivative and program caches. Shared endpoints transport the same anchored
output through an empty primitive path; no rational square-root inverse or
identification of the nonlinear curve with a line parameterization is used.

An actual shifted anchored copy retains the same four supplied programs.
Independent original scans select its signed return correction; original
source FTC and a retained clockwise canonical joining path prove its period
meaning. General matching of unequal program words or arbitrary rational
paths still requires additional finite comparison or filling certificates.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.MixedPath

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored (AnchoredChart)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Examples.RationalFunctions
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events

/-- Retain the actual positive real line as a distinct original curve. -/
private def line := Line.imaginaryLine 0

/-- Compute its original quotient differential caches once. -/
private def lineDifferential := Differential.ofCurve line

/-- The original nonlinear source and the actual line source meet at the unit point. -/
private theorem first_meeting : PolynomialPath.curve.point PolynomialPath.source.time = line.point 1 := by
  rw [PolynomialPath.source_time, PolynomialPath.first_point]
  change 1 = (Line.imaginaryLine 0).point 1
  rw [Line.imaginaryLine_point]
  rfl

/-- The original nonlinear target and the actual line target meet at five thirds. -/
private theorem last_meeting : PolynomialPath.curve.point PolynomialPath.target.time = line.point (5 / 3) := by
  rw [PolynomialPath.target_time, PolynomialPath.last_point]
  exact (Line.imaginaryLine_point 0 (5 / 3)).symm

/-- Adopt the exact original source chart/output cache on its actual line endpoint. -/
private def lineSource := BranchAt.onCurve PolynomialPath.source line 1 first_meeting

/-- Adopt the exact original terminal chart/output cache on its actual line endpoint. -/
private def lineTarget := BranchAt.onCurve PolynomialPath.target line (5 / 3) last_meeting

/-- The affine source edge adopts the original supplied program and both original output caches. -/
private def affineEdge : PrimitiveEdge (BranchAt.output lineSource) (BranchAt.output lineTarget) :=
  PolynomialPath.originalEdge.castEndpoints (BranchAt.onCurve_output _ _ _ first_meeting).symm
    (BranchAt.onCurve_output _ _ _ last_meeting).symm

/-- Retain the genuine inverse Cayley map for the original affine reduced coordinate. -/
private def affineMap := Line.Logarithm.parameterMap 1 (1 / 4)

/-- The same actual affine physical map covers the complete original line interval. -/
private theorem affine_parameterization : Parameterization affineMap lineSource.time lineTarget.time :=
  Line.Logarithm.parameterization 1 (1 / 4) (5 / 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The genuine affine source program admits the actual original line differential on its whole physical cell. -/
private theorem affine_admission : Admission lineDifferential affineEdge.program affineMap := by
  have pullback := Line.Logarithm.pullback lineDifferential lineSource (1 / 4) (5 / 3)
    (by decide) (by decide) (by decide) (by decide) affine_parameterization
  intro depth time lower upper
  refine ⟨pullback.defined time lower upper, pullback.nonzero time lower upper, ?_⟩
  intro cell member
  have program : affineEdge.program = PolynomialPath.originalEdge.program :=
    PrimitiveEdge.castEndpoints_program _ _ _
  rw [program] at member
  have estimate := PolynomialPath.original_affine_error depth time lower upper cell member
  have actual := pullback.differential time lower upper
  have error := congrArg (fun coefficient : Canonical => Gaussian.Norm.Basic.normSq
    (cell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval cell.polynomial
      (Gaussian.Cast.Path.ofCoordinate time) - coefficient)) actual
  exact error.symm.le.trans estimate

/-- Adopt the original affine edge and map without rebuilding source stages or anchored outputs. -/
private def affineCell : Cell lineDifferential lineSource lineTarget :=
  Cell.ofData lineDifferential lineSource lineTarget (affineMap, affineEdge)
    ⟨affine_parameterization, affine_admission⟩

/-- Retain the genuine original affine-cell reversal and its actual negative-Jacobian map once. -/
private def affineReverse : Cell.Reversal affineCell :=
  Cell.Reversal.ofMap affineCell (Line.Logarithm.parameterMapReverse 1 (1 / 4))
    (Line.Logarithm.parameterMapReverse_law 1 (1 / 4) (by decide) (by decide))

/-- The retained two-cell affine excursion uses the original forward edge and genuine reversed edge. -/
private def affineExcursion : PrimitivePath (BranchAt.output lineSource) (BranchAt.output lineSource) :=
  .cons (Cell.primitive affineCell)
    (.cons (Cell.Reversal.primitive affineReverse) (.nil (BranchAt.output lineSource)))

/-- Crossing to the actual line occurrence adds no source program and retains its source output. -/
private def entry := BranchAt.pathOnCurve PolynomialPath.source line 1 first_meeting

/-- The actual line source returns to the same original nonlinear physical point. -/
private theorem return_meeting :
    line.point lineSource.time = PolynomialPath.curve.point PolynomialPath.source.time := by
  change line.point 1 = _
  exact first_meeting.symm

/-- Retain the exact on-curve output transport back to the original nonlinear occurrence. -/
private def returnBranch := BranchAt.onCurve lineSource PolynomialPath.curve PolynomialPath.source.time return_meeting

/-- Both actual curve transports retain the identical original anchored output cache. -/
private theorem return_output : BranchAt.output returnBranch = BranchAt.output PolynomialPath.source :=
  (BranchAt.onCurve_output lineSource _ _ return_meeting).trans
    (BranchAt.onCurve_output PolynomialPath.source _ _ first_meeting)

/-- The empty return transport retains the actual shared physical point and exact original output. -/
private def returnPath := (BranchAt.pathOnCurve lineSource PolynomialPath.curve
  PolynomialPath.source.time return_meeting).castEndpoints rfl return_output

/-- Retain the actual complementary physical-parameter map for the original nonlinear curve. -/
private def descendingMap : RationalPolynomial := ⟨Basic.linear 1 (-1), Basic.constant 1⟩

/-- Read the genuine complementary map from its actual original rational coefficient tables. -/
private theorem descendingMap_eval (time : Rational) : descendingMap.eval (Gaussian.Cast.Path.ofCoordinate time) =
    Gaussian.Cast.Path.ofCoordinate (1 - time) := by
  change (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time *
    (Gaussian.Scale.scale (-1) 1 + Gaussian.Cast.Path.ofCoordinate time * 0)) /
      (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) = _
  have one : Gaussian.Scale.scale 1 (1 : Canonical) = 1 := by decide
  have minus : Gaussian.Scale.scale (-1) (1 : Canonical) = -1 := by decide
  rw [one, minus, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.add_zero,
    Algebra.Field.ExplicitField.div_one]
  apply Gaussian.Basic.ext
  · simp only [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Gaussian.Basic.neg_re,
      Gaussian.Basic.neg_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im]
    change 1 + (time * (-1) - 0 * 0) = 1 - time
    ring1
  · simp only [Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Gaussian.Basic.neg_re,
      Gaussian.Basic.neg_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im]
    change 0 + (time * 0 + 0 * (-1)) = 0
    ring1

/-- The complementary map reads its actual negative unit quotient-rule derivative. -/
private theorem descendingMap_derivative (time : Rational) :
    descendingMap.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = -1 := by
  change ((Gaussian.Scale.scale (-1) 1 + Gaussian.Cast.Path.ofCoordinate time * 0) *
    (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) -
    (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time *
      (Gaussian.Scale.scale (-1) 1 + Gaussian.Cast.Path.ofCoordinate time * 0)) * 0) /
      ((Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) *
        (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0)) = _
  have one : Gaussian.Scale.scale 1 (1 : Canonical) = 1 := by decide
  have minus : Gaussian.Scale.scale (-1) (1 : Canonical) = -1 := by decide
  rw [one, minus, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.add_zero,
    Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero, Gaussian.Basic.mul_one, Gaussian.Basic.one_mul,
    Algebra.Field.ExplicitField.div_one]

/-- The supplied complementary map genuinely reverses the original nonlinear cell's physical map and derivative. -/
private theorem descending_relation : Parameterization.ReversalLaw (Cell.map PolynomialPath.cell) descendingMap := by
  intro time lower upper
  refine ⟨?_, ?_, ?_⟩
  · change Gaussian.Scale.scale 1 (1 : Canonical) + Gaussian.Cast.Path.ofCoordinate time * 0 ≠ 0
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    decide
  · rw [PolynomialPath.cell_map, PolynomialPath.map_eval, descendingMap_eval]
  · rw [PolynomialPath.cell_map, PolynomialPath.map_derivative, descendingMap_derivative]

/-- Retain the genuine original nonlinear source-cell reversal, including its actual reversed polynomial models. -/
private def nonlinearReverse := Cell.Reversal.ofMap PolynomialPath.cell descendingMap descending_relation

/-- Retain the nonlinear cell and genuine descending cell at their same original anchored endpoint caches. -/
private def nonlinearExcursion :
    PrimitivePath (BranchAt.output PolynomialPath.source) (BranchAt.output PolynomialPath.source) :=
  .cons (Cell.primitive PolynomialPath.cell)
    (.cons (Cell.Reversal.primitive nonlinearReverse) (.nil (BranchAt.output PolynomialPath.source)))

/-- Sew the four actual affine/nonlinear and descending occurrences with their original physical endpoint transports. -/
private def path := ((entry.append affineExcursion).append returnPath).append nonlinearExcursion

/-- Actual finite source FTC cancels the mixed original excursion without assigning its integral from geometry. -/
def source_zero : Equivalence.NamedEquivalent path.integralSum.name (CoherentNamed.Coherence.exact 0).name :=
  path.integralSum_eq_difference.trans (primitiveDifference_self_zero (BranchAt.output PolynomialPath.source))

/-- The four original source-program occurrences stay in their actual mixed physical order. -/
theorem programs : path.programs =
    [(Cell.primitive affineCell).program, (Cell.Reversal.primitive affineReverse).program,
      (Cell.primitive PolynomialPath.cell).program, (Cell.Reversal.primitive nonlinearReverse).program] := by
  have enter : entry.programs = [] := BranchAt.pathOnCurve_programs _ _ _ _
  have leave : returnPath.programs = [] :=
    (PrimitivePath.castEndpoints_programs _ _ _).trans (BranchAt.pathOnCurve_programs _ _ _ _)
  rewrite (config := {transparency := .default})
    [path, PrimitivePath.append_programs, PrimitivePath.append_programs, PrimitivePath.append_programs,
    enter, leave]
  rfl

/-- Both original forward occurrences admit their own actual curve/differential on their same retained maps. -/
theorem forward_admissions : Admission lineDifferential (Cell.primitive affineCell).program (Cell.map affineCell) ∧
    Admission PolynomialPath.differential (Cell.primitive PolynomialPath.cell).program (Cell.map PolynomialPath.cell) :=
  ⟨Cell.admission affineCell, Cell.admission PolynomialPath.cell⟩

/-- Both genuine descending occurrences admit their original differentials with their actual negative map Jacobians. -/
theorem descending_admissions :
    Admission lineDifferential (Cell.Reversal.primitive affineReverse).program (Cell.Reversal.map affineReverse) ∧
      Admission PolynomialPath.differential (Cell.Reversal.primitive nonlinearReverse).program
        (Cell.Reversal.map nonlinearReverse) := ⟨Cell.Reversal.admission affineReverse,
    Cell.Reversal.admission nonlinearReverse⟩

/-- The actual nonlinear original derivative cache, including its zero initial tangent, remains retained. -/
theorem genuine_nonlinear_tangent : PolynomialPath.differential.tangent 0 = 0 := PolynomialPath.initial_tangent

/-- Every original physical source occurrence excludes zero on its same retained parameter map. -/
theorem zero_exclusions (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    line.point ((Cell.map affineCell).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 ∧
      line.point ((Cell.Reversal.map affineReverse).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 ∧
      PolynomialPath.curve.point ((Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 ∧
      PolynomialPath.curve.point ((Cell.Reversal.map nonlinearReverse).eval
        (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 :=
  ⟨((Cell.admission affineCell) 0 time lower upper).2.1, Cell.Reversal.nonzero affineReverse time lower upper,
    ((Cell.admission PolynomialPath.cell) 0 time lower upper).2.1,
    Cell.Reversal.nonzero nonlinearReverse time lower upper⟩

/-- Both original forward maps and both genuine descending maps retain whole-cell denominator domains. -/
theorem map_domains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Cell.map affineCell).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      (Cell.Reversal.map affineReverse).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      (Cell.map PolynomialPath.cell).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      (Cell.Reversal.map nonlinearReverse).Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  ⟨(Cell.parameterization affineCell).defined time lower upper, Cell.Reversal.defined affineReverse time lower upper,
    (Cell.parameterization PolynomialPath.cell).defined time lower upper,
    Cell.Reversal.defined nonlinearReverse time lower upper⟩

/-- Every original physical curve denominator stays nonzero on its actual retained source map. -/
theorem curve_domains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    line.denominatorAt ((Cell.map affineCell).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 ∧
      line.denominatorAt ((Cell.Reversal.map affineReverse).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 ∧
      PolynomialPath.curve.denominatorAt ((Cell.map PolynomialPath.cell).eval
        (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 ∧
      PolynomialPath.curve.denominatorAt ((Cell.Reversal.map nonlinearReverse).eval
        (Gaussian.Cast.Path.ofCoordinate time)).re ≠ 0 :=
  ⟨((Cell.admission affineCell) 0 time lower upper).1, (Cell.Reversal.admission affineReverse 0 time lower upper).1,
    ((Cell.admission PolynomialPath.cell) 0 time lower upper).1,
    (Cell.Reversal.admission nonlinearReverse 0 time lower upper).1⟩

/-- Both actual affine occurrences cover the same original physical line interval constructively. -/
theorem affine_coverage (time : Rational) (lower : 1 ≤ time) (upper : time ≤ 5 / 3) :
    (∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (Cell.map affineCell).eval (Gaussian.Cast.Path.ofCoordinate parameter) = Gaussian.Cast.Path.ofCoordinate time) ∧
    (∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (Cell.Reversal.map affineReverse).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
        Gaussian.Cast.Path.ofCoordinate time) :=
  ⟨(Cell.parameterization affineCell).covers time lower upper, Cell.Reversal.covers affineReverse time lower upper⟩

/-- Both actual nonlinear occurrences cover their original curve's unit parameter interval constructively. -/
theorem nonlinear_coverage (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
        Gaussian.Cast.Path.ofCoordinate time) ∧
    (∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (Cell.Reversal.map nonlinearReverse).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
        Gaussian.Cast.Path.ofCoordinate time) :=
  ⟨(Cell.parameterization PolynomialPath.cell).covers time
      (PolynomialPath.source_time.symm ▸ lower) (PolynomialPath.target_time.symm ▸ upper),
    Cell.Reversal.covers nonlinearReverse time
      (PolynomialPath.source_time.symm ▸ lower) (PolynomialPath.target_time.symm ▸ upper)⟩

/-- The four actual physical parameter maps retain their original forward and descending endpoint readings. -/
theorem endpoints :
    (Cell.map affineCell).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate 1 ∧
      (Cell.map affineCell).eval (Gaussian.Cast.Path.ofCoordinate 1) = coordinate (5 / 3) ∧
      (Cell.Reversal.map affineReverse).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate (5 / 3) ∧
      (Cell.Reversal.map affineReverse).eval (Gaussian.Cast.Path.ofCoordinate 1) = coordinate 1 ∧
      (Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate 0 ∧
      (Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate 1) = coordinate 1 ∧
      (Cell.Reversal.map nonlinearReverse).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate 1 ∧
      (Cell.Reversal.map nonlinearReverse).eval (Gaussian.Cast.Path.ofCoordinate 1) = coordinate 0 :=
  ⟨(Cell.parameterization affineCell).first, (Cell.parameterization affineCell).last,
    Cell.Reversal.first affineReverse, Cell.Reversal.last affineReverse,
    (Cell.parameterization PolynomialPath.cell).first.trans
      (congrArg Gaussian.Cast.Path.ofCoordinate PolynomialPath.source_time),
    (Cell.parameterization PolynomialPath.cell).last.trans
      (congrArg Gaussian.Cast.Path.ofCoordinate PolynomialPath.target_time),
    (Cell.Reversal.first nonlinearReverse).trans
      (congrArg Gaussian.Cast.Path.ofCoordinate PolynomialPath.target_time),
    (Cell.Reversal.last nonlinearReverse).trans
      (congrArg Gaussian.Cast.Path.ofCoordinate PolynomialPath.source_time)⟩

/-- The actual affine path preparation adopts the same original supplied line differential cache. -/
private def affinePrepared := Turning.Prepared.ofDifferential lineDifferential 1 (5 / 3)

/-- The actual nonlinear path preparation adopts the same original supplied polynomial-curve differential cache. -/
private def nonlinearPrepared := Turning.Prepared.ofDifferential PolynomialPath.differential 0 1

/-- Both independent geometric preparations retain their actual supplied original differential caches. -/
theorem preparation_caches : affinePrepared.differential = lineDifferential ∧
    nonlinearPrepared.differential = PolynomialPath.differential :=
  ⟨Turning.Prepared.ofDifferential_differential _ _ _, Turning.Prepared.ofDifferential_differential _ _ _⟩

/-- Retain the actual forward affine physical interval for the independent scanner. -/
private def affineInterval : Rat.Interval.Bounds := ⟨1, 5 / 3, by decide⟩

/-- Retain the actual nonlinear physical parameter interval for the independent scanner. -/
private def nonlinearInterval : Rat.Interval.Bounds := ⟨0, 1, by decide⟩

/-- Retain the original finite whole-interval scanner attempt without interpreting an unresolved result globally. -/
private def affineAttempt := Prepare.cauchyEventResolution? affinePrepared.edge.realPart affinePrepared.edge.imagPart
  affineInterval

/-- This original coarse scanner attempt is unresolved; its retained result proves no zero or impossibility. -/
theorem affine_attempt_unresolved : affineAttempt = none := by decide

/-- Independently scan both actual subintervals and retain their constructive original whole-path resolution. -/
private def affineComparison : Path.Winding.Comparison affinePrepared.edge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (interval := affineInterval) (by decide) (by rw [affinePrepared.edge_eq]; rfl)
    (by rw [affinePrepared.edge_eq]; rfl)
    (.split (4 / 3) (by decide) (by decide)
      (.cell ((Prepare.cauchyEventResolution? affinePrepared.edge.realPart affinePrepared.edge.imagPart
        ⟨1, 4 / 3, by decide⟩).get (by decide)))
      (.cell ((Prepare.cauchyEventResolution? affinePrepared.edge.realPart affinePrepared.edge.imagPart
        ⟨4 / 3, 5 / 3, by decide⟩).get (by decide))))

/-- Independently scan the complete original nonlinear polynomial occurrence without any source-program reading. -/
private def nonlinearComparison : Path.Winding.Comparison nonlinearPrepared.edge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) (by rw [nonlinearPrepared.edge_eq]; rfl)
    (by rw [nonlinearPrepared.edge_eq]; rfl)
    (.cell ((Prepare.cauchyEventResolution? nonlinearPrepared.edge.realPart nonlinearPrepared.edge.imagPart
      nonlinearInterval).get (by decide)))

/-- Adopt the exact original affine comparison for its genuine descending occurrence without rescanning. -/
private def affineDescending := Path.Winding.Reversal.ofComparison affineComparison

/-- Adopt the exact original nonlinear comparison for its genuine descending occurrence without rescanning. -/
private def nonlinearDescending := Path.Winding.Reversal.ofComparison nonlinearComparison

/-- Read the genuine mixed geometric turn in the same original four-occurrence order. -/
private def turn := Lifted.compose
  (Lifted.compose affineComparison.traversal.turn affineDescending.turn)
  (Lifted.compose nonlinearComparison.traversal.turn nonlinearDescending.turn)

/-- The two actual original forward/reverse geometric pairs cancel before reading any source integral. -/
theorem turn_zero : turn = Lifted.zero (by decide : (0 : Rational) < 1) := by
  have affine : Lifted.compose affineComparison.traversal.turn affineDescending.turn =
      Lifted.zero (by decide : (0 : Rational) < 1) := by
    change Lifted.compose affineComparison.traversal.turn affineComparison.traversal.turn.inverse = _
    exact Lifted.compose_inverse _
  have nonlinear : Lifted.compose nonlinearComparison.traversal.turn nonlinearDescending.turn =
      Lifted.zero (by decide : (0 : Rational) < 1) := by
    change Lifted.compose nonlinearComparison.traversal.turn nonlinearComparison.traversal.turn.inverse = _
    exact Lifted.compose_inverse _
  rw [turn, affine, nonlinear]
  exact Lifted.zero_compose _ _

/-- The original scanners select zero crossings independently on both forward physical occurrences. -/
theorem scanned_crossings : affineComparison.traversal.crossings = 0 ∧ nonlinearComparison.traversal.crossings = 0 := by
  constructor <;> decide

/-- Read the four actual signed cut counts from their supplied original comparison and reversal caches. -/
private def crossings := (affineComparison.traversal.crossings + affineDescending.crossings) +
  (nonlinearComparison.traversal.crossings + nonlinearDescending.crossings)

/-- Read the actual raw Cauchy programs in their original mixed forward/descending order. -/
private def raw := (affinePrepared.edge.doubledWinding + affinePrepared.edge.reverse.doubledWinding) +
  (nonlinearPrepared.edge.doubledWinding + nonlinearPrepared.edge.reverse.doubledWinding)

/-- The closed mixed word's raw normalization retains all four original open-endpoint phases and factor four.

Each forward and reversed raw theorem uses the same original endpoint
normalization caches and complementary cut convention. Their actual phase
terms cancel in the retained paired occurrence order.
-/
theorem raw_normalization : raw = 4 * crossings := by
  have affine := affineComparison.raw_eq
  have affineReverse := affineComparison.reverse_raw_eq
  have nonlinear := nonlinearComparison.raw_eq
  have nonlinearReverse := nonlinearComparison.reverse_raw_eq
  change (affinePrepared.edge.doubledWinding + affinePrepared.edge.reverse.doubledWinding) +
      (nonlinearPrepared.edge.doubledWinding + nonlinearPrepared.edge.reverse.doubledWinding) =
    4 * ((affineComparison.traversal.crossings + -affineComparison.traversal.crossings) +
      (nonlinearComparison.traversal.crossings + -nonlinearComparison.traversal.crossings))
  omega0

/-- The actual composed geometric path begins after the independently scanned positive canonical loop. -/
private def final := Lifted.compose CircleQuarterTurning.turning turn

/-- The computed mixed final lift has the same original unit direction as the chosen zero terminal branch. -/
private theorem final_direction : final.direction = (Lifted.zero (by decide : (0 : Rational) < 1)).direction := by
  rw [final, turn_zero, Lifted.compose_zero, CircleQuarterTurning.original_full_turn]
  rfl

/-- Compute the mixed path's final-to-zero signed correction from its actual retained geometric lifts. -/
private def correction := Lifted.Correction.ofDirections final (Lifted.zero (by decide)) final_direction

/-- The original scanned loop followed by the mixed excursion selects minus one as its return correction. -/
theorem correction_value : correction.value = -1 := by
  rw [correction, Lifted.Correction.ofDirections]
  change (0 : Int) - final.winding = -1
  rw [final, turn_zero, Lifted.compose_zero, CircleQuarterTurning.original_full_turn]
  rfl

/-- Read all actual original canonical-loop raw programs before the retained mixed raw word. -/
private def continuedRaw :=
  ((CircleQuarterTurning.prepared0.edge.doubledWinding + CircleQuarterTurning.prepared1.edge.doubledWinding) +
    (CircleQuarterTurning.prepared2.edge.doubledWinding + CircleQuarterTurning.prepared3.edge.doubledWinding)) + raw

/-- The complete original loop-plus-mixed path retains its actual factor-four signed lifted normalization. -/
theorem continued_raw_normalization : continuedRaw = 4 * final.winding := by
  have circle := Circle.unitTurn_raw_eq CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
  have cancelled : crossings = 0 := by
    change (affineComparison.traversal.crossings + -affineComparison.traversal.crossings) +
      (nonlinearComparison.traversal.crossings + -nonlinearComparison.traversal.crossings) = 0
    omega0
  have reading : final.winding = CircleQuarterTurning.turning.winding :=
    congrArg Lifted.winding (by rw [final, turn_zero, Lifted.compose_zero])
  have actual := congrArg₂ (fun first last : Int => first + last) circle raw_normalization
  change continuedRaw = 4 * CircleQuarterTurning.turning.winding + 4 * crossings at actual
  exact actual.trans (by rw [cancelled, reading]; omega0)

/-- The original nonlinear source branch has the exact physical unit input. -/
private theorem source_unit : PolynomialPath.curve.point PolynomialPath.source.time = 1 := by
  rw [PolynomialPath.source_time, PolynomialPath.first_point]

/-- Adopt the same original source chart at the exact original canonical-loop input. -/
private def seed : AnchoredChart (CoherentNamed.Coherence.exact 1) :=
  (BranchAt.chart PolynomialPath.source).castExact source_unit

/-- Retain the actual original twelve-cell canonical source loop once. -/
private def loop := Circle.Logarithm.unitLoop seed

/-- Retain that actual original source-program period once. -/
private def increment := loop.2.integralSum

/-- Original closed-input source FTC supplies chart validity for the actual retained source increment only. -/
private def increment_unit := Chart.Primitive.closed_increment_unit seed loop.1 loop.2

/-- Materialize the actual shifted original nonlinear source chart and its output cache once. -/
private def shiftedSource := BranchAt.translateUnit PolynomialPath.source increment increment_unit

/-- Materialize the actual shifted original nonlinear target chart and its output cache once. -/
private def shiftedTarget := BranchAt.translateUnit PolynomialPath.target increment increment_unit

/-- The actual shifted source output reads its same original source cache plus the retained source increment. -/
private def shiftedSource_output := BranchAt.translateUnit_output PolynomialPath.source increment increment_unit
  shiftedSource rfl

/-- The actual shifted target output reads its same original target cache plus the retained source increment. -/
private def shiftedTarget_output := BranchAt.translateUnit_output PolynomialPath.target increment increment_unit
  shiftedTarget rfl

/-- The shifted source retains the original actual meeting with the line occurrence. -/
private theorem shifted_first_meeting : PolynomialPath.curve.point shiftedSource.time = line.point 1 := by
  exact (congrArg (fun time : Rational => PolynomialPath.curve.point time)
    (BranchAt.translateUnit_time PolynomialPath.source increment increment_unit)).trans first_meeting

/-- The shifted target retains the original actual meeting with the line occurrence. -/
private theorem shifted_last_meeting : PolynomialPath.curve.point shiftedTarget.time = line.point (5 / 3) := by
  exact (congrArg (fun time : Rational => PolynomialPath.curve.point time)
    (BranchAt.translateUnit_time PolynomialPath.target increment increment_unit)).trans last_meeting

/-- Adopt the actual shifted nonlinear source output on the original line occurrence without recomputing a chart. -/
private def shiftedLineSource := BranchAt.onCurve shiftedSource line 1 shifted_first_meeting

/-- Adopt the actual shifted nonlinear target output on the original line occurrence without recomputing a chart. -/
private def shiftedLineTarget := BranchAt.onCurve shiftedTarget line (5 / 3) shifted_last_meeting

/-- Exact actual point transports preserve the shifted source output comparison to the original line cache. -/
private def shiftedLineSource_output : Equivalence.NamedEquivalent (BranchAt.output shiftedLineSource).name
    (CoherentNamed.add (BranchAt.output lineSource) increment).name := by
  have adopted := BranchAt.onCurve_output shiftedSource line 1 shifted_first_meeting
  have original := BranchAt.onCurve_output PolynomialPath.source line 1 first_meeting
  exact adopted.symm ▸ original.symm ▸ shiftedSource_output

/-- Exact actual point transports preserve the shifted target output comparison to the original line cache. -/
private def shiftedLineTarget_output : Equivalence.NamedEquivalent (BranchAt.output shiftedLineTarget).name
    (CoherentNamed.add (BranchAt.output lineTarget) increment).name := by
  have adopted := BranchAt.onCurve_output shiftedTarget line (5 / 3) shifted_last_meeting
  have original := BranchAt.onCurve_output PolynomialPath.target line (5 / 3) last_meeting
  exact adopted.symm ▸ original.symm ▸ shiftedTarget_output

/-- Retain the original affine program and derive its shifted original anchored endpoint meaning. -/
private def shiftedAffineEdge := ((Cell.primitive affineCell).translate increment).changeEndpoints
  (BranchAt.output shiftedLineSource) (BranchAt.output shiftedLineTarget)
  shiftedLineSource_output.symm shiftedLineTarget_output.symm

/-- The shifted affine source retains its exact original physical parameter. -/
private theorem shifted_line_source_time : shiftedLineSource.time = lineSource.time :=
  (BranchAt.onCurve_time shiftedSource line 1 shifted_first_meeting).trans
    (BranchAt.onCurve_time PolynomialPath.source line 1 first_meeting).symm

/-- The shifted affine target retains its exact original physical parameter. -/
private theorem shifted_line_target_time : shiftedLineTarget.time = lineTarget.time :=
  (BranchAt.onCurve_time shiftedTarget line (5 / 3) shifted_last_meeting).trans
    (BranchAt.onCurve_time PolynomialPath.target line (5 / 3) last_meeting).symm

/-- The shifted affine edge retains its supplied original integration program cache. -/
private theorem shiftedAffineEdge_program : shiftedAffineEdge.program = (Cell.primitive affineCell).program := by
  rw [shiftedAffineEdge, PrimitiveEdge.changeEndpoints_program, PrimitiveEdge.translate_program]

/-- Adopt the same actual original affine cell program on the supplied shifted branch/output caches. -/
private def shiftedAffineCell : Cell lineDifferential shiftedLineSource shiftedLineTarget :=
  Cell.ofProgramEq (oldSource := lineSource) (oldTarget := lineTarget) affineCell shiftedLineSource shiftedLineTarget
    shifted_line_source_time shifted_line_target_time shiftedAffineEdge shiftedAffineEdge_program

/-- Retain the existing original reversed affine program, deriving only its actual shifted endpoint comparison. -/
private def shiftedAffineReverseEdge := ((Cell.Reversal.primitive affineReverse).translate increment).changeEndpoints
  (BranchAt.output shiftedLineTarget) (BranchAt.output shiftedLineSource)
  shiftedLineTarget_output.symm shiftedLineSource_output.symm

/-- Retain the original nonlinear program and derive its shifted original anchored endpoint meaning. -/
private def shiftedNonlinearEdge := ((Cell.primitive PolynomialPath.cell).translate increment).changeEndpoints
  (BranchAt.output shiftedSource) (BranchAt.output shiftedTarget)
  shiftedSource_output.symm shiftedTarget_output.symm

/-- The shifted nonlinear edge retains its supplied original integration program cache. -/
private theorem shiftedNonlinearEdge_program : shiftedNonlinearEdge.program =
    (Cell.primitive PolynomialPath.cell).program := by
  rw [shiftedNonlinearEdge, PrimitiveEdge.changeEndpoints_program, PrimitiveEdge.translate_program]

/-- Adopt the same genuine nonlinear source program on its supplied shifted original anchored branches. -/
private def shiftedNonlinearCell : Cell PolynomialPath.differential shiftedSource shiftedTarget :=
  Cell.ofProgramEq (oldSource := PolynomialPath.source) (oldTarget := PolynomialPath.target)
    PolynomialPath.cell shiftedSource shiftedTarget
    (BranchAt.translateUnit_time _ _ _) (BranchAt.translateUnit_time _ _ _)
    shiftedNonlinearEdge shiftedNonlinearEdge_program

/-- Retain the existing genuinely reversed nonlinear program with its actual shifted endpoint comparison. -/
private def shiftedNonlinearReverseEdge :=
  ((Cell.Reversal.primitive nonlinearReverse).translate increment).changeEndpoints
    (BranchAt.output shiftedTarget) (BranchAt.output shiftedSource)
    shiftedTarget_output.symm shiftedSource_output.symm

/-- Sew both original shifted affine occurrences at their actual retained original target output. -/
private def shiftedAffineExcursion :
    PrimitivePath (BranchAt.output shiftedLineSource) (BranchAt.output shiftedLineSource) :=
  .cons (Cell.primitive shiftedAffineCell)
    (.cons shiftedAffineReverseEdge (.nil (BranchAt.output shiftedLineSource)))

/-- Sew both original shifted nonlinear occurrences at their actual retained original target output. -/
private def shiftedNonlinearExcursion :
    PrimitivePath (BranchAt.output shiftedSource) (BranchAt.output shiftedSource) :=
  .cons (Cell.primitive shiftedNonlinearCell)
    (.cons shiftedNonlinearReverseEdge (.nil (BranchAt.output shiftedSource)))

/-- Retain the actual empty shared-point transport into the shifted line occurrence. -/
private def shiftedEntry := BranchAt.pathOnCurve shiftedSource line 1 shifted_first_meeting

/-- The shifted line source returns to the identical original nonlinear physical point. -/
private theorem shifted_return_meeting : line.point shiftedLineSource.time =
    PolynomialPath.curve.point shiftedSource.time := by
  change line.point 1 = _
  exact shifted_first_meeting.symm

/-- The actual shared-point transports retain the identical shifted source output cache. -/
private theorem shifted_return_output :
    BranchAt.output (BranchAt.onCurve shiftedLineSource PolynomialPath.curve shiftedSource.time
      shifted_return_meeting) = BranchAt.output shiftedSource :=
  (BranchAt.onCurve_output _ _ _ shifted_return_meeting).trans
    (BranchAt.onCurve_output _ _ _ shifted_first_meeting)

/-- Retain the actual empty return transport and the original shifted output cache. -/
private def shiftedReturn := (BranchAt.pathOnCurve shiftedLineSource PolynomialPath.curve
  shiftedSource.time shifted_return_meeting).castEndpoints rfl shifted_return_output

/-- Sew the actual shifted mixed physical occurrences, retaining all original program caches and order. -/
private def shiftedPath := ((shiftedEntry.append shiftedAffineExcursion).append shiftedReturn).append
  shiftedNonlinearExcursion

/-- Both shifted forward physical occurrences preserve the same actual original whole-cell differential admissions. -/
theorem shifted_forward_admissions :
    Admission lineDifferential (Cell.primitive shiftedAffineCell).program (Cell.map affineCell) ∧
      Admission PolynomialPath.differential (Cell.primitive shiftedNonlinearCell).program
        (Cell.map PolynomialPath.cell) := by
  have affine : (Cell.primitive shiftedAffineCell).program = (Cell.primitive affineCell).program :=
    Cell.ofProgramEq_program affineCell shiftedLineSource shiftedLineTarget
      shifted_line_source_time shifted_line_target_time shiftedAffineEdge shiftedAffineEdge_program
  have nonlinear : (Cell.primitive shiftedNonlinearCell).program = (Cell.primitive PolynomialPath.cell).program :=
    Cell.ofProgramEq_program PolynomialPath.cell shiftedSource shiftedTarget
      (BranchAt.translateUnit_time _ _ _) (BranchAt.translateUnit_time _ _ _)
      shiftedNonlinearEdge shiftedNonlinearEdge_program
  exact ⟨affine.symm ▸ Cell.admission affineCell, nonlinear.symm ▸ Cell.admission PolynomialPath.cell⟩

/-- The supplied original descending programs retain their actual negative-Jacobian physical admissions after the shift.

Only anchored endpoint comparisons change. Each program is the actual
retained original reversed program; no new reverse-program producer runs.
-/
theorem shifted_descending_admissions :
    Admission lineDifferential shiftedAffineReverseEdge.program (Cell.Reversal.map affineReverse) ∧
      Admission PolynomialPath.differential shiftedNonlinearReverseEdge.program (Cell.Reversal.map nonlinearReverse) :=
  ⟨Cell.Reversal.admission affineReverse, Cell.Reversal.admission nonlinearReverse⟩

/-- The shifted affine occurrence adopts the same exact original program. -/
private theorem shifted_affine_program : (Cell.primitive shiftedAffineCell).program =
    (Cell.primitive affineCell).program :=
  Cell.ofProgramEq_program affineCell shiftedLineSource shiftedLineTarget
    shifted_line_source_time shifted_line_target_time shiftedAffineEdge shiftedAffineEdge_program

/-- The shifted nonlinear occurrence adopts the same exact original program. -/
private theorem shifted_nonlinear_program : (Cell.primitive shiftedNonlinearCell).program =
    (Cell.primitive PolynomialPath.cell).program :=
  Cell.ofProgramEq_program PolynomialPath.cell shiftedSource shiftedTarget
    (BranchAt.translateUnit_time _ _ _) (BranchAt.translateUnit_time _ _ _)
    shiftedNonlinearEdge shiftedNonlinearEdge_program

/-- The shifted descending affine occurrence adopts the existing genuine original reversed program. -/
private theorem shifted_affine_reverse_program : shiftedAffineReverseEdge.program =
    (Cell.Reversal.primitive affineReverse).program := by
  rw [shiftedAffineReverseEdge, PrimitiveEdge.changeEndpoints_program, PrimitiveEdge.translate_program]

/-- The shifted descending nonlinear occurrence adopts the existing genuine original reversed program. -/
private theorem shifted_nonlinear_reverse_program : shiftedNonlinearReverseEdge.program =
    (Cell.Reversal.primitive nonlinearReverse).program := by
  rw [shiftedNonlinearReverseEdge, PrimitiveEdge.changeEndpoints_program, PrimitiveEdge.translate_program]

/-- The shifted mixed word preserves the exact same four original physical source-program occurrences. -/
private theorem shifted_programs : shiftedPath.programs = path.programs := by
  have enter : shiftedEntry.programs = [] := BranchAt.pathOnCurve_programs _ _ _ _
  have leave : shiftedReturn.programs = [] :=
    (PrimitivePath.castEndpoints_programs _ _ _).trans (BranchAt.pathOnCurve_programs _ _ _ _)
  have affine : shiftedAffineExcursion.programs =
      [(Cell.primitive affineCell).program, (Cell.Reversal.primitive affineReverse).program] :=
    (show shiftedAffineExcursion.programs =
      [(Cell.primitive shiftedAffineCell).program, shiftedAffineReverseEdge.program] from rfl).trans
      (congrArg₂ (fun first last : RefinementProgram => [first, last])
        shifted_affine_program shifted_affine_reverse_program)
  have nonlinear : shiftedNonlinearExcursion.programs =
      [(Cell.primitive PolynomialPath.cell).program, (Cell.Reversal.primitive nonlinearReverse).program] :=
    (show shiftedNonlinearExcursion.programs =
      [(Cell.primitive shiftedNonlinearCell).program, shiftedNonlinearReverseEdge.program] from rfl).trans
      (congrArg₂ (fun first last : RefinementProgram => [first, last])
        shifted_nonlinear_program shifted_nonlinear_reverse_program)
  calc
    shiftedPath.programs =
        ((shiftedEntry.append shiftedAffineExcursion).append shiftedReturn).programs ++
          shiftedNonlinearExcursion.programs := PrimitivePath.append_programs _ _
    _ = ((shiftedEntry.append shiftedAffineExcursion).programs ++ shiftedReturn.programs) ++
          shiftedNonlinearExcursion.programs :=
      congrArg (fun values : List RefinementProgram => values ++ shiftedNonlinearExcursion.programs)
        (PrimitivePath.append_programs _ _)
    _ = ((shiftedEntry.programs ++ shiftedAffineExcursion.programs) ++ shiftedReturn.programs) ++
          shiftedNonlinearExcursion.programs :=
      congrArg (fun values : List RefinementProgram =>
        (values ++ shiftedReturn.programs) ++ shiftedNonlinearExcursion.programs)
        (PrimitivePath.append_programs _ _)
    _ = (([] ++ [(Cell.primitive affineCell).program, (Cell.Reversal.primitive affineReverse).program]) ++ []) ++
          [(Cell.primitive PolynomialPath.cell).program, (Cell.Reversal.primitive nonlinearReverse).program] :=
      congrArg₂ (fun first last : List RefinementProgram => first ++ last)
        (congrArg₂ (fun first last : List RefinementProgram => first ++ last)
          (congrArg₂ (fun first last : List RefinementProgram => first ++ last) enter affine) leave) nonlinear
    _ = path.programs := programs.symm

/-- Adopt the original source chart's exact output cache at the original unit-loop input. -/
private theorem seed_output : seed.output = BranchAt.output PolynomialPath.source :=
  ((BranchAt.chart PolynomialPath.source).castExact_output source_unit).trans (BranchAt.output_eq _).symm

/-- Adopt the exact original source output cache as the retained canonical path's source index. -/
private def basedLoop : PrimitivePath (BranchAt.output PolynomialPath.source) loop.1.output :=
  loop.2.castEndpoints seed_output rfl

/-- Read the same original canonical path's retained terminal endpoint without constructing another chart output. -/
private def retainedLoop : PrimitivePath (BranchAt.output PolynomialPath.source) basedLoop.target :=
  basedLoop.castEndpoints rfl basedLoop.target_eq.symm

/-- Both endpoint cache adoptions retain the complete original canonical program bank. -/
private theorem retainedLoop_programs : retainedLoop.programs = loop.2.programs :=
  (PrimitivePath.castEndpoints_programs _ _ _).trans (PrimitivePath.castEndpoints_programs _ _ _)

/-- Both endpoint cache adoptions retain the exact original canonical source-program sum. -/
private theorem retainedLoop_integral : retainedLoop.integralSum = increment :=
  (PrimitivePath.castEndpoints_integralSum _ _ _).trans (PrimitivePath.castEndpoints_integralSum _ _ _)

/-- Actual original source FTC identifies the shifted output with the retained canonical terminal output.

The unit-exponential proof was used only for chart validity. This output
comparison reconstructs the actual retained canonical source path. Both
endpoint values are supplied original caches.
-/
private def shifted_canonical_output : Equivalence.NamedEquivalent
    (BranchAt.output shiftedSource).name basedLoop.target.name :=
  shiftedSource_output.trans (retainedLoop_integral ▸ retainedLoop.reconstruct)

/-- The actual shifted mixed physical source bank retains four real original program occurrences. -/
private theorem shifted_nonempty : shiftedPath.programs ≠ [] := by
  rw [shifted_programs, programs]
  intro empty
  cases empty

/-- Sew the actual canonical source loop to the retained mixed physical word through its proved output comparison. -/
private def continuedPath := retainedLoop.append
  (shiftedPath.changeStart basedLoop.target shifted_canonical_output shifted_nonempty)

/-- The complete continued source word retains the original twelve canonical and four mixed program occurrences. -/
theorem continued_programs : continuedPath.programs = loop.2.programs ++ path.programs :=
  (PrimitivePath.append_programs _ _).trans
    (congrArg₂ (fun first last : List RefinementProgram => first ++ last) retainedLoop_programs
      ((PrimitivePath.changeStart_programs _ _ _ _).trans shifted_programs))

/-- Actual source FTC gives the complete continued path its original positive canonical source increment. -/
def continued_period : Equivalence.NamedEquivalent continuedPath.integralSum.name increment.name :=
  retainedLoop_integral ▸ continuedPath.integralSum_respects retainedLoop
    (Equivalence.NamedEquivalent.refl _) shifted_canonical_output

/-- Retain the genuine reversed original twelve-cell canonical source path once. -/
private def clockwisePath := retainedLoop.reverseParameter

/-- The actual clockwise source bank retains the original twelve reversed program occurrences. -/
private theorem clockwise_length : clockwisePath.programs.length = 12 := by
  rw [clockwisePath, PrimitivePath.reverseParameter_programs, Data.List.Map.length_map,
    Data.List.Reverse.length_reverse, retainedLoop_programs]
  exact Circle.Logarithm.unitLoop_programs_length seed

/-- The actual original reversed canonical source bank is nonempty. -/
private theorem clockwise_nonempty : clockwisePath.programs ≠ [] := by
  have length := clockwise_length
  intro empty
  rw [empty] at length
  cases length

/-- Adopt the actual shifted source presentation at the first retained clockwise source edge only. -/
private def joiningPath : PrimitivePath (BranchAt.output shiftedSource) (BranchAt.output PolynomialPath.source) :=
  (clockwisePath.changeStart (BranchAt.output shiftedSource) shifted_canonical_output.symm
    clockwise_nonempty)

/-- The actual joining path retains the full original clockwise program bank without adding or rebuilding entries. -/
theorem joining_programs : joiningPath.programs = clockwisePath.programs :=
  PrimitivePath.changeStart_programs _ _ _ _

/-- The actual joining path's source output remains the exact retained original clockwise source sum. -/
private theorem joining_integral : joiningPath.integralSum = clockwisePath.integralSum :=
  PrimitivePath.changeStart_integralSum _ _ _ _

/-- Actual parallel original program banks and retained clockwise joining FTC identify the mixed terminal transition. -/
private def terminal_transition : Equivalence.NamedEquivalent
    (Chart.Transition.transition (BranchAt.chart shiftedSource) (BranchAt.chart PolynomialPath.source)).name
      joiningPath.integralSum.name :=
  Chart.Primitive.transition_of_parallelPrograms (BranchAt.chart shiftedSource) (BranchAt.chart PolynomialPath.source)
    (BranchAt.output shiftedSource) (BranchAt.output PolynomialPath.source)
    (BranchAt.output_eq _) (BranchAt.output_eq _)
    (BranchAt.output shiftedSource) (BranchAt.output PolynomialPath.source)
    shiftedPath path joiningPath shifted_programs

/-- Retain the original clockwise geometric lift from its four actual original comparison caches. -/
private def clockwiseTurn := Circle.unitTurnReverse CircleQuarterTurning.reduction0
  CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
  CircleQuarterTurning.reduction3

/-- Compute the original clockwise displacement correction from that actual retained lift. -/
private def clockwiseCorrection := Circle.unitReverseCorrection CircleQuarterTurning.reduction0
  CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
  CircleQuarterTurning.reduction3 clockwiseTurn rfl

/-- The actual mixed-path return correction agrees with the independently scanned original clockwise displacement. -/
private theorem correction_matches_clockwise : correction.value = clockwiseCorrection.value :=
  correction_value.trans (Circle.unitReverseCorrection_eq_neg_one
    CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
    clockwiseTurn rfl).symm

/-- The mixed word's actual target-minus-source transition is its geometry-selected signed original canonical period.

Both anchored branch copies retain their actual physical source cells,
program banks and zero exclusions. Independent original comparisons select
the signed integer; parallel source FTC and the genuine retained clockwise
joining path establish its source-program period meaning.
-/
def signed_period : Equivalence.NamedEquivalent
    (Chart.Transition.transition (BranchAt.chart shiftedSource) (BranchAt.chart PolynomialPath.source)).name
      (Multiple.intMultiple correction.value increment).name := by
  have reverseMeaning : Equivalence.NamedEquivalent clockwisePath.integralSum.name
      (CoherentNamed.neg increment).name :=
    retainedLoop_integral ▸ retainedLoop.integralSum_reverse_endpoints clockwisePath
  have selected : Equivalence.NamedEquivalent
      (Multiple.intMultiple correction.value increment).name
      (CoherentNamed.neg increment).name :=
    correction_value.symm ▸ Multiple.intMultiple_neg_one increment
  exact terminal_transition.trans (joining_integral.symm ▸ reverseMeaning.trans selected.symm)

/-- Retain the actual continued source word and its genuine clockwise return through the original endpoints. -/
private def returnedPath := continuedPath.append joiningPath

/-- The return retains every original canonical, mixed and clockwise program occurrence in its actual order. -/
theorem returned_programs : returnedPath.programs =
    (loop.2.programs ++ path.programs) ++ clockwisePath.programs :=
  (PrimitivePath.append_programs _ _).trans
    (congrArg₂ (fun first last : List RefinementProgram => first ++ last) continued_programs joining_programs)

/-- The same closed source word retains twelve canonical, four mixed and twelve clockwise occurrences. -/
theorem returned_programs_length : returnedPath.programs.length = 28 := by
  have original : loop.2.programs.length = 12 := Circle.Logarithm.unitLoop_programs_length seed
  rewrite [returned_programs, Data.List.Append.length_append, Data.List.Append.length_append,
    original, clockwise_length, programs]
  rfl

/-- The actual closed source word sums its two independently identified signed period coefficients.

The canonical continuation and clockwise joining retain their actual source
programs and anchored endpoints. Finite operational period addition sums
their geometry-selected coefficients without introducing another source
program or replacing the original canonical increment.
-/
def returned_period : Equivalence.NamedEquivalent returnedPath.integralSum.name
    (Multiple.intMultiple (1 + correction.value) increment).name := by
  have forward : Equivalence.NamedEquivalent continuedPath.integralSum.name
      (Multiple.intMultiple 1 increment).name :=
    continued_period.trans (Arithmetic.Add.coherentAdd_zero_right increment).symm
  have backward := terminal_transition.symm.trans signed_period
  have pair := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _ forward backward
  have extend := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (Multiple.intMultiple 1 increment) (Multiple.intMultiple 1 increment)
    (Multiple.intMultiple correction.value increment)
    (CoherentNamed.add (Multiple.intMultiple correction.value increment) (CoherentNamed.Coherence.exact 0))
    (Equivalence.NamedEquivalent.refl (Multiple.intMultiple 1 increment).name)
    (Arithmetic.Add.coherentAdd_zero_right
      (Multiple.intMultiple correction.value increment)).symm
  have periods := Sum.sumList_intMultiple increment [1, correction.value]
  have count : ([1, correction.value].foldr Int.add 0) = 1 + correction.value := by
    change 1 + (correction.value + 0) = 1 + correction.value
    omega0
  rewrite [count] at periods
  exact (continuedPath.append_integralSum joiningPath).trans (pair.trans (extend.trans periods))

/-- The geometry-computed forward and return coefficients cancel in the same actual closed source output. -/
def returned_zero : Equivalence.NamedEquivalent returnedPath.integralSum.name
    (CoherentNamed.Coherence.exact 0).name := by
  have count : 1 + correction.value = 0 := by rewrite [correction_value]; rfl
  have result := returned_period
  rewrite [count] at result
  exact result

end TestPurelib.Approximation.Gaussian.Logarithm.MixedPath
