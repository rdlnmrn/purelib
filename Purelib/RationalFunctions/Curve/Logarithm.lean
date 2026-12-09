module

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Reanchor
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Integration.Path.Primitive
import Purelib.Data.List.Path
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Projective.Homography.Cayley.Bounds
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Anchored logarithm source words on original rational curves

A local cell retains an original primitive edge and its actual rational
parameter map. Unlike a turning pullback, its admission concerns every
original source-program cell and the full logarithmic differential dz/z,
with its own retained allowance. A finite word uses the original dependent
list path; its source primitive path and geometric branch both retain their
original owners. Local maps and coverage are supplied finite certificates,
not a procedure claiming to find charts or classify arbitrary paths.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Geometry.Rational
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitiveEdge PrimitivePath primitiveDifference)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- An original parameter, original anchored chart and certified cache of that chart's actual output.

The output is retained data, with equality to the original chart operation.
Finite source-word constructors read this same cache for their nominal
primitive endpoints instead of rebuilding the original output program.
-/
structure BranchAt (curve : RationalCurve) where
  /-- The original curve parameter. -/
  time : Rational
  /-- The original retained anchored chart. -/
  chart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (curve.point time))
  /-- The same retained actual anchored output cache. -/
  output : CoherentNamed
  /-- The retained output cache has the original anchored chart's literal meaning. -/
  output_eq : output = chart.output

namespace BranchAt

/-- Adopt an original chart and supplied actual output cache through their literal original equation. -/
@[expose] def ofOutput {curve : RationalCurve} (time : Rational)
    (chart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (curve.point time)))
    (output : CoherentNamed) (output_eq : output = chart.output) : BranchAt curve := ⟨time, chart, output, output_eq⟩

/-- Cache the original anchored output once at this same original curve parameter. -/
@[expose] def ofChart {curve : RationalCurve} (time : Rational)
    (chart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (curve.point time))) : BranchAt curve :=
  ofOutput time chart chart.output rfl

/-- Supplying an original output cache retains that actual data literally. -/
theorem ofOutput_output {curve : RationalCurve} (time : Rational)
    (chart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (curve.point time)))
    (value : CoherentNamed) (output_eq : value = chart.output) :
    output (ofOutput time chart value output_eq) = value := rfl

/-- Adopt the same original anchored branch on another curve at a proved identical physical point.

The original chart is transported only through the exact point equation,
and its actual output cache is retained literally. Curve domains and
physical differential admissions remain with subsequent source cells.
-/
@[expose] def onCurve {curve : RationalCurve} (source : BranchAt curve) (target : RationalCurve) (time : Rational)
    (point_eq : curve.point source.time = target.point time) : BranchAt target :=
  let transported := (chart (curve := curve) source).castExact point_eq
  ofOutput (curve := target) time transported (output (curve := curve) source)
    ((output_eq (curve := curve) source).trans
      (Chart.Anchored.AnchoredChart.castExact_output (chart (curve := curve) source) point_eq).symm)

/-- Point transport retains the supplied target curve parameter. -/
theorem onCurve_time {curve : RationalCurve} (source : BranchAt curve) (target : RationalCurve) (time : Rational)
    (point_eq : curve.point source.time = target.point time) : (onCurve source target time point_eq).time = time := rfl

/-- Point transport adopts the exact original anchored chart through its original exact-input transport. -/
theorem onCurve_chart {curve : RationalCurve} (source : BranchAt curve) (target : RationalCurve) (time : Rational)
    (point_eq : curve.point source.time = target.point time) :
    chart (onCurve source target time point_eq) = (chart source).castExact point_eq := rfl

/-- Changing the curve owner at a shared physical point retains the same actual output cache literally. -/
theorem onCurve_output {curve : RationalCurve} (source : BranchAt curve) (target : RationalCurve) (time : Rational)
    (point_eq : curve.point source.time = target.point time) :
    output (curve := target) (onCurve (curve := curve) source target time point_eq) =
      output (curve := curve) source :=
  ofOutput_output (curve := target) time ((chart (curve := curve) source).castExact point_eq)
    (output (curve := curve) source)
    ((output_eq (curve := curve) source).trans
      (Chart.Anchored.AnchoredChart.castExact_output (chart (curve := curve) source) point_eq).symm)

/-- Sew an unchanged anchored output across a proved meeting of two original curve occurrences.

This is an empty primitive path: point transport retains the exact output
cache, and no source program or physical traversal is inserted. Each
neighboring source cell keeps its own original curve and differential.
-/
@[expose] def pathOnCurve {curve : RationalCurve} (source : BranchAt curve)
    (target : RationalCurve) (time : Rational) (point_eq : curve.point source.time = target.point time) :
    PrimitivePath (output source) (output (onCurve source target time point_eq)) :=
  (PrimitivePath.nil (output source)).castEndpoints rfl (onCurve_output source target time point_eq).symm

/-- Sewing at an actual shared physical point adds no original program occurrence. -/
theorem pathOnCurve_programs {curve : RationalCurve} (source : BranchAt curve)
    (target : RationalCurve) (time : Rational) (point_eq : curve.point source.time = target.point time) :
    (pathOnCurve source target time point_eq).programs = [] :=
  PrimitivePath.castEndpoints_programs _ _ _

/-- Sewing at an actual shared physical point retains the exact empty source sum. -/
theorem pathOnCurve_integralSum {curve : RationalCurve} (source : BranchAt curve)
    (target : RationalCurve) (time : Rational) (point_eq : curve.point source.time = target.point time) :
    (pathOnCurve source target time point_eq).integralSum = CoherentNamed.Coherence.exact 0 :=
  PrimitivePath.castEndpoints_integralSum _ _ _

/-- Original point zero exclusion transfers through the same proved shared physical point. -/
theorem onCurve_nonzero {curve : RationalCurve} (source : BranchAt curve) (target : RationalCurve) (time : Rational)
    (point_eq : curve.point source.time = target.point time) (nonzero : curve.point source.time ≠ 0) :
    target.point (onCurve source target time point_eq).time ≠ 0 := point_eq ▸ nonzero

/-- Shift an original anchored branch by a supplied actual unit-exponential source increment, caching its output once.

The original chart operation retains its factor, denominator and reduced
source guard. The branch keeps the same original curve parameter, and only
its actual correction and output are newly materialized.
-/
@[expose] def translateUnit {curve : RationalCurve} (source : BranchAt curve) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    BranchAt curve :=
  let shifted := (chart source).translateUnit increment unit
  ofChart source.time shifted

/-- Shifting an original branch retains its actual original curve parameter. -/
theorem translateUnit_time {curve : RationalCurve} (source : BranchAt curve) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    (translateUnit source increment unit).time = source.time := rfl

/-- Shifting an original branch retains the exact original chart-translation owner. -/
theorem translateUnit_chart {curve : RationalCurve} (source : BranchAt curve) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1)) :
    chart (translateUnit source increment unit) = (chart source).translateUnit increment unit := rfl

/-- A supplied shifted branch reads the actual source output plus its supplied increment.

The supplied constructor equation is used only in erased proof transport.
The output comparison consumes the original chart law; it does not rebuild
another shifted chart or its output cache.
-/
def translateUnit_output {curve : RationalCurve} (source : BranchAt curve) (increment : CoherentNamed)
    (unit : Equivalence.NamedEquivalent (Exponential.Progressive.Range.Name.named increment.name) (Named.exact 1))
    (shifted : BranchAt curve) (shifted_eq : shifted = translateUnit source increment unit) :
    Equivalence.NamedEquivalent (output shifted).name (CoherentNamed.add (output source) increment).name := by
  have targetOutput : output shifted = ((chart source).translateUnit increment unit).output := by
    cases shifted_eq
    exact output_eq (translateUnit source increment unit)
  have sourceOutput := output_eq source
  exact targetOutput.symm ▸ sourceOutput.symm ▸ (chart source).translateUnit_output increment unit

/-- Continue an actual original branch at a supplied guarded physical target, caching its output once.

The source correction reads the supplied original output cache. Both the
new chart and its one computed output are retained in the original branch
view; subsequent source cells adopt these data through erased equations.
-/
@[expose] def reanchor {curve : RationalCurve} (source : BranchAt curve) (time : Rational)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point time - 1) /
        ((curve.point source.time)⁻¹ * curve.point time + 1)) ≤ 1 / 9) :
    BranchAt curve :=
  let target := (chart source).reanchorExact nonzero (curve.point time) denominator bound
    (some ⟨output source, output_eq source⟩)
  ofChart time target

/-- The cached branch continuation retains its supplied physical target parameter. -/
theorem reanchor_time {curve : RationalCurve} (source : BranchAt curve) (time : Rational)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point time - 1) /
        ((curve.point source.time)⁻¹ * curve.point time + 1)) ≤ 1 / 9) :
    (reanchor source time nonzero denominator bound).time = time := rfl

/-- Cached continuation adopts the exact original reanchored chart, with no branch replacement. -/
theorem reanchor_chart {curve : RationalCurve} (source : BranchAt curve) (time : Rational)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point time - 1) /
        ((curve.point source.time)⁻¹ * curve.point time + 1)) ≤ 1 / 9) :
    chart (reanchor source time nonzero denominator bound) =
      (chart source).reanchorExact nonzero (curve.point time) denominator bound :=
  (chart source).reanchorExact_cache_eq nonzero (curve.point time) denominator bound
    (output source) (output_eq source)

/-- The actual retained continuation reads the original inverse-anchor Cayley endpoint. -/
theorem reanchor_reduced {curve : RationalCurve} (source : BranchAt curve) (time : Rational)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point time - 1) /
        ((curve.point source.time)⁻¹ * curve.point time + 1)) ≤ 1 / 9) :
    Reconstruction.exactReducedValue (curve.point time) (chart (reanchor source time nonzero denominator bound)).chart =
      ((curve.point source.time)⁻¹ * curve.point time - 1) /
        ((curve.point source.time)⁻¹ * curve.point time + 1) := rfl

end BranchAt

/-- The original map's whole unit cell covers exactly its two ordered physical parameter endpoints.

The same retained rational map supplies denominator evidence, actual real
parameter readings, both endpoints, forward Jacobian, range inclusion and a constructive
preimage for every physical parameter in between.
-/
structure Parameterization (map : RationalPolynomial) (start stop : Rational) : Prop where
  /-- The physical endpoints occur in forward order. -/
  ordered : start ≤ stop
  /-- The original map denominator is nonzero throughout the unit cell. -/
  defined : ∀ time, 0 ≤ time → time ≤ 1 → map.Defined (Gaussian.Cast.Path.ofCoordinate time)
  /-- The actual map reads real parameters throughout the cell. -/
  real : ∀ time, 0 ≤ time → time ≤ 1 → (map.eval (Gaussian.Cast.Path.ofCoordinate time)).im = 0
  /-- The actual first parameter is the original start. -/
  first : map.eval (Gaussian.Cast.Path.ofCoordinate 0) = Gaussian.Cast.Path.ofCoordinate start
  /-- The actual final parameter is the original stop. -/
  last : map.eval (Gaussian.Cast.Path.ofCoordinate 1) = Gaussian.Cast.Path.ofCoordinate stop
  /-- Every mapped point lies in the original physical interval. -/
  range : ∀ time, 0 ≤ time → time ≤ 1 →
    start ≤ (map.eval (Gaussian.Cast.Path.ofCoordinate time)).re ∧
      (map.eval (Gaussian.Cast.Path.ofCoordinate time)).re ≤ stop
  /-- Every original physical interval point has a retained constructive unit-cell preimage. -/
  covers : ∀ time, start ≤ time → time ≤ stop → ∃ parameter : Rational,
    0 ≤ parameter ∧ parameter ≤ 1 ∧
      map.eval (Gaussian.Cast.Path.ofCoordinate parameter) = Gaussian.Cast.Path.ofCoordinate time
  /-- The same original quotient-rule Jacobian preserves forward physical orientation. -/
  forward : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ (map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re

namespace Parameterization

open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- A retained rational homography with nonnegative determinant parameterizes its actual closed endpoint image.

Positive endpoint denominators give the whole original domain, real
readings and formal orientation. The actual adjugate supplies bounded
preimages when the determinant is positive; a zero determinant retains
the constant original quotient and the unit-cell parameter zero.
-/
theorem ofHomography (map : RationalPolynomial) (matrix : Matrix2 Rational)
    (original : map = Homography.Parameter.expression matrix)
    (nonnegative : 0 ≤ matrix.determinant)
    (initialPositive : 0 < Homography.Parameter.denominator matrix 0)
    (terminalPositive : 0 < Homography.Parameter.denominator matrix 1) :
    Parameterization map (Homography.Parameter.value matrix 0) (Homography.Parameter.value matrix 1) := by
  have positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 < Homography.Parameter.denominator matrix time :=
    Homography.Parameter.denominator_positive_between matrix 0 1 time initialPositive terminalPositive ⟨lower, upper⟩
  have value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      map.eval (Gaussian.Cast.Path.ofCoordinate time) =
        Gaussian.Cast.Path.ofCoordinate (Homography.Parameter.value matrix time) := by
    rewrite [original]
    exact Homography.Parameter.expression_value matrix time (positive time lower upper).ne'
  have monotone (first last : Rational) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
      (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) (ordered : first ≤ last) :
      Homography.Parameter.value matrix first ≤ Homography.Parameter.value matrix last := by
    apply Arithmetic.le_of_sub_nonneg_direct
    rewrite [Homography.Parameter.difference matrix last first
      (positive last lastLower lastUpper).ne' (positive first firstLower firstUpper).ne']
    exact Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sub_nonneg_direct ordered))
      (Arithmetic.mul_nonneg_direct (positive last lastLower lastUpper).le
        (positive first firstLower firstUpper).le)
  refine ⟨monotone 0 1 (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_,
    value 0 (by decide) (by decide), value 1 (by decide) (by decide), ?_, ?_, ?_⟩
  · intro time lower upper
    rewrite [original]
    exact (Homography.Parameter.expression_defined matrix time).mpr (positive time lower upper).ne'
  · intro time lower upper
    rewrite [value time lower upper]
    rfl
  · intro time lower upper
    rewrite [value time lower upper]
    exact ⟨monotone 0 time (by decide) (by decide) lower upper lower,
      monotone time 1 lower upper (by decide) (by decide) upper⟩
  · intro time lower upper
    by_cases stopped : matrix.determinant = 0
    · have difference := Homography.Parameter.difference matrix 1 0 terminalPositive.ne' initialPositive.ne'
      rewrite [stopped, Rat.Fraction.Field.zero_mul_direct, Rat.Fraction.Field.zero_div_direct] at difference
      have endpoints : Homography.Parameter.value matrix 1 = Homography.Parameter.value matrix 0 := by
        calc
          _ = (Homography.Parameter.value matrix 1 - Homography.Parameter.value matrix 0) +
              Homography.Parameter.value matrix 0 := by ring1
          _ = _ := by rewrite [difference]; ring1
      have reading : time = Homography.Parameter.value matrix 0 := (upper.trans_eq endpoints).antisymm lower
      exact ⟨0, by decide, by decide, (value 0 (by decide) (by decide)).trans
        (congrArg Gaussian.Cast.Path.ofCoordinate reading.symm)⟩
    · have determinant : 0 < matrix.determinant := nonnegative.lt_of_ne (Ne.symm stopped)
      rcases Homography.Parameter.inverse_mem matrix 0 1 time determinant initialPositive terminalPositive
        ⟨lower, upper⟩ with ⟨_defined, first, last, reading⟩
      exact ⟨Homography.Parameter.value matrix.adjugate time, first, last,
        (value _ first last).trans (congrArg Gaussian.Cast.Path.ofCoordinate reading)⟩
  · intro time lower upper
    rewrite [original]
    have derivative := Homography.Parameter.expression_derivative matrix time (positive time lower upper).ne'
    change 0 ≤ ((Homography.Parameter.expression matrix).derivativeEval (⟨time, 0⟩ : Canonical)).re
    rewrite [derivative]
    exact Field.div_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct _)

end Parameterization

/-- Every cell of the same retained program admits the actual original curve differential on the supplied map.

The original denominator, point zero exclusion, quotient-rule tangent,
map Jacobian, source coefficients and weighted allowance all occur at the
same actual mapped parameter. This is a differential admission, not a
premise asserting an integral or a transition-period equality.
-/
@[expose] def Admission {curve : RationalCurve} (differential : Differential curve)
    (program : Integration.Program.Gaussian.Basic.RefinementProgram) (map : RationalPolynomial) : Prop :=
  ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 →
    curve.denominatorAt (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0 ∧
    curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0 ∧
    ∀ cell, cell ∈ (program.model depth).cells →
      Gaussian.Norm.Basic.normSq
        (cell.displacement * Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval cell.polynomial
          (Gaussian.Cast.Path.ofCoordinate parameter) -
          (differential.tangent (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re /
            curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re) *
              map.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter)) ≤ cell.weightedAllowance

/-- A checked actual Cayley reconstruction and differential identity for a supplied physical parameter cell.

The reduced coordinate is the original spatial source coordinate. The
point identity and the full logarithmic differential identity are checked
on the actual curve and original tangent cache, independently of all
source integrals and geometric signed counts.
-/
structure Pullback {curve : RationalCurve} (differential : Differential curve)
    (source : BranchAt curve) (finish : Canonical) (map : RationalPolynomial) : Prop where
  /-- The physical curve denominator remains nonzero on this whole mapped cell. -/
  defined : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
    curve.denominatorAt (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0
  /-- The physical curve itself remains nonzero on the same whole cell. -/
  nonzero : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
    curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0
  /-- The actual inverse-anchor Cayley coordinate equals the retained reduced segment at every point. -/
  point : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
    let actual := (curve.point source.time)⁻¹ * curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re
    (actual - 1) / (actual + 1) = Affine.line 0 finish parameter
  /-- The actual source Cayley differential pulls back to the same original curve quotient tangent and map Jacobian. -/
  differential : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
    finish * (2 / (1 - (Affine.line 0 finish parameter) ^ 2)) =
      (differential.tangent (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re /
        curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re) *
          map.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter)

namespace Pullback

/-- Derive the physical Cayley pullback from actual cleared point and tangent identities.

Both identities use the same original curve, map and quotient-rule tangent.
The guarded reduced disk supplies all cancellations; no logarithm value,
source integral, winding or transition-period relation is an input.
-/
theorem ofCleared {curve : RationalCurve} (differential : Differential curve)
    (source : BranchAt curve) (finish : Canonical) (map : RationalPolynomial)
    (sourceNonzero : curve.point source.time ≠ 0) (finishBound : Gaussian.Norm.Basic.normSq finish ≤ 1 / 9)
    (defined : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      curve.denominatorAt (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0)
    (nonzero : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0)
    (point : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re *
          (1 - Affine.line 0 finish parameter) =
        curve.point source.time * (1 + Affine.line 0 finish parameter))
    (tangent : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      (differential.tangent (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re *
          map.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter)) *
          (1 - Affine.line 0 finish parameter) ^ 2 =
        2 * curve.point source.time * finish) : Pullback differential source finish map := by
  refine ⟨defined, nonzero, ?_, ?_⟩
  · intro parameter lower upper
    let q := Affine.line 0 finish parameter
    let actual := (curve.point source.time)⁻¹ * curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re
    have reconstructed : actual * (1 - q) = 1 + q := by
      dsimp only [actual]
      rw [Gaussian.Basic.mul_assoc, point parameter lower upper, ← Gaussian.Basic.mul_assoc,
        Gaussian.Basic.Canonical.inv_mul_cancel _ sourceNonzero, Gaussian.Basic.one_mul]
    have sum : (actual + 1) * (1 - q) = 2 := by
      calc
        _ = actual * (1 - q) + (1 - q) := by ring1
        _ = _ := by rw [reconstructed]; ring1
    have denominator : actual + 1 ≠ 0 := by
      intro zero
      rw [zero, Gaussian.Basic.zero_mul] at sum
      exact (show (0 : Canonical) ≠ 2 by decide) sum
    apply Gaussian.Field.mul_right_cancel_of_ne denominator
    rw [Gaussian.Division.gaussian_div_mul_cancel _ _ denominator]
    calc
      _ = q * (actual + 1) + (actual * (1 - q) - (1 + q)) := by ring1
      _ = _ := by rw [reconstructed]; ring1
  · intro parameter lower upper
    let q := Affine.line 0 finish parameter
    let z := curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re
    let v := differential.tangent (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re
    let jacobian := map.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter)
    have bound := Affine.normSq_line_le (start := 0) (finish := finish)
      (by decide : Gaussian.Norm.Basic.normSq (0 : Canonical) ≤ 1 / 9) finishBound lower upper
    rw [Gaussian.Basic.sub_zero] at bound
    have unitDenominator : 1 - q ≠ 0 := Geometry.Projective.Homography.Cayley.Bounds.one_sub_ne_zero bound
    have kernelDenominator : 1 - q ^ 2 ≠ 0 := Local.Primitive.Stage.differential_denominator bound
    have cleared : v * jacobian * (1 - q ^ 2) = 2 * finish * z := by
      apply Gaussian.Field.mul_right_cancel_of_ne unitDenominator
      calc
        _ = ((v * jacobian) * (1 - q) ^ 2) * (1 + q) := by ring1
        _ = (2 * curve.point source.time * finish) * (1 + q) := by rw [tangent parameter lower upper]
        _ = 2 * finish * (z * (1 - q)) := by rw [point parameter lower upper]; ring1
        _ = _ := by ring1
    apply Gaussian.Field.mul_right_cancel_of_ne (nonzero parameter lower upper)
    apply Gaussian.Field.mul_right_cancel_of_ne kernelDenominator
    calc
      _ = finish * ((2 / (1 - q ^ 2)) * (1 - q ^ 2)) * z := by ring1
      _ = 2 * finish * z := by
        rw [Gaussian.Division.gaussian_div_mul_cancel _ _ kernelDenominator]
        ring1
      _ = v * jacobian * (1 - q ^ 2) := cleared.symm
      _ = ((v / z) * z) * jacobian * (1 - q ^ 2) := by
        rw [Gaussian.Division.gaussian_div_mul_cancel _ _ (nonzero parameter lower upper)]
      _ = _ := by ring1

end Pullback

/-- The actual physical map and original primitive edge form one retained source-cell payload. -/
@[expose] def CellData {curve : RationalCurve} (source target : BranchAt curve) : Type :=
  RationalPolynomial × PrimitiveEdge (BranchAt.output source) (BranchAt.output target)

/-- Bind a retained source-cell payload to its original parameter coverage and physical differential. -/
@[expose] def CellLaw {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (data : CellData source target) : Prop :=
  Parameterization data.1 source.time target.time ∧ Admission differential data.2.program data.1

/-- A certified view of the actual physical map and original primitive edge.

The primitive edge already owns source FTC. This view adds complete
physical parameter coverage and the same program's differential admission;
it keeps both original owners instead of copying their fields.
-/
abbrev Cell {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve) :=
  { data : CellData source target // CellLaw differential source target data }

namespace Cell

/-- Adopt supplied original map/primitive-edge caches with their complete physical cell certificate.

The original primitive edge already owns its source FTC. The supplied law
binds its actual program to the actual curve/map differential and complete
parameter coverage; no new chart, source model or integral is computed.
-/
@[expose] def ofData {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (data : CellData source target) (law : CellLaw differential source target data) : Cell differential source target :=
  ⟨data, law⟩

/-- Adopt a supplied original-endpoint edge with the same actual physical cell program.

The original curve, physical map, domain, coverage and whole-cell
admission remain those of the supplied cell. The new edge independently
certifies its own actual anchored endpoints and source FTC. Its literal
program equation transfers differential admission without assigning any
transition or integral value.
-/
@[expose] def ofProgramEq {curve : RationalCurve} {differential : Differential curve}
    {oldSource oldTarget : BranchAt curve} (cell : Cell differential oldSource oldTarget)
    (source target : BranchAt curve) (source_time : source.time = oldSource.time)
    (target_time : target.time = oldTarget.time)
    (edge : PrimitiveEdge (BranchAt.output source) (BranchAt.output target))
    (program_eq : edge.program = cell.val.2.program) : Cell differential source target :=
  ofData differential source target (cell.val.1, edge) ⟨by
    rw [source_time, target_time]
    exact cell.property.1, by
    rw [program_eq]
    exact cell.property.2⟩

/-- Read the same retained actual physical parameter map. -/
@[expose] def map {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Cell differential source target) : RationalPolynomial := cell.val.1

/-- Read the same original anchored primitive edge and all its program caches. -/
@[expose] def primitive {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Cell differential source target) :
    PrimitiveEdge (BranchAt.output source) (BranchAt.output target) := cell.val.2

/-- Physical-cell adoption retains the supplied original rational map literally. -/
theorem ofData_map {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (data : CellData source target) (law : CellLaw differential source target data) :
    map (ofData differential source target data law) = data.1 := rfl

/-- Physical-cell adoption retains the supplied complete primitive edge and all original program caches. -/
theorem ofData_primitive {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (data : CellData source target) (law : CellLaw differential source target data) :
    primitive (ofData differential source target data law) = data.2 := rfl

/-- Actual-program adoption retains the supplied original physical map literally. -/
theorem ofProgramEq_map {curve : RationalCurve} {differential : Differential curve}
    {oldSource oldTarget : BranchAt curve} (cell : Cell differential oldSource oldTarget)
    (source target : BranchAt curve) (source_time : source.time = oldSource.time)
    (target_time : target.time = oldTarget.time)
    (edge : PrimitiveEdge (BranchAt.output source) (BranchAt.output target))
    (program_eq : edge.program = cell.val.2.program) :
    map (ofProgramEq cell source target source_time target_time edge program_eq) = map cell := rfl

/-- Actual-program adoption retains the supplied complete anchored primitive edge literally. -/
theorem ofProgramEq_primitive {curve : RationalCurve} {differential : Differential curve}
    {oldSource oldTarget : BranchAt curve} (cell : Cell differential oldSource oldTarget)
    (source target : BranchAt curve) (source_time : source.time = oldSource.time)
    (target_time : target.time = oldTarget.time)
    (edge : PrimitiveEdge (BranchAt.output source) (BranchAt.output target))
    (program_eq : edge.program = cell.val.2.program) :
    primitive (ofProgramEq cell source target source_time target_time edge program_eq) = edge := rfl

/-- Actual-program adoption keeps the same original program cache at the new anchored endpoints. -/
theorem ofProgramEq_program {curve : RationalCurve} {differential : Differential curve}
    {oldSource oldTarget : BranchAt curve} (cell : Cell differential oldSource oldTarget)
    (source target : BranchAt curve) (source_time : source.time = oldSource.time)
    (target_time : target.time = oldTarget.time)
    (edge : PrimitiveEdge (BranchAt.output source) (BranchAt.output target))
    (program_eq : edge.program = cell.val.2.program) :
    (primitive (ofProgramEq cell source target source_time target_time edge program_eq)).program =
      (primitive cell).program :=
  (congrArg PrimitiveEdge.program
    (ofProgramEq_primitive cell source target source_time target_time edge program_eq)).trans program_eq

/-- The retained physical map covers the same original endpoint interval. -/
theorem parameterization {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Cell differential source target) : Parameterization (map cell) source.time target.time := cell.property.1

/-- The same original source program admits the actual mapped physical differential. -/
theorem admission {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Cell differential source target) : Admission differential (primitive cell).program (map cell) :=
  cell.property.2

/-- Adopt the original reanchored target and stages, deriving physical admission from checked algebraic pullbacks.

The target, map and every source-stage cache remain supplied original
owners. The constructor computes only the original reanchored primitive
edge; the actual source derivative remainder proves its whole-cell payment.
-/
@[expose] def ofReanchor {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point target.time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point target.time - 1) /
        ((curve.point source.time)⁻¹ * curve.point target.time + 1)) ≤ 1 / 9)
    (target_eq : BranchAt.chart target =
      (BranchAt.chart source).reanchorExact nonzero (curve.point target.time) denominator bound)
    {coordinate : Spatial.Coordinate 0
      (Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (map : RationalPolynomial) (parameterization : Parameterization map source.time target.time)
    (pullback : Pullback differential source
      (Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart) map) :
    Cell differential source target := by
  let edge := (BranchAt.chart source).reanchorExactEdge nonzero (curve.point target.time) denominator bound
    (BranchAt.chart target) target_eq stages
  let adopted := edge.castEndpoints (BranchAt.output_eq source).symm (BranchAt.output_eq target).symm
  refine ⟨⟨map, adopted⟩, ?_⟩
  unfold CellLaw
  refine ⟨parameterization, ?_⟩
  unfold Admission
  intro depth parameter lower upper
  refine ⟨pullback.defined parameter lower upper, pullback.nonzero parameter lower upper, ?_⟩
  intro cell member
  have model : adopted.program.model depth = (stages depth).path := by
    dsimp only [adopted, edge]
    rw [PrimitiveEdge.castEndpoints_program, Chart.Anchored.AnchoredChart.reanchorExactEdge_program]
    rfl
  rw [model] at member
  change cell ∈ [(stages depth).pullback.model] at member
  cases member with
  | head =>
    have admission := (stages depth).weighted_cell_differential_error_le (by decide)
      (Reconstruction.exactReducedValue_disk (curve.point target.time) (BranchAt.chart target).chart)
      parameter lower upper
    rw [Gaussian.Basic.sub_zero, pullback.differential parameter lower upper] at admission
    exact admission
  | tail _ absent => cases absent

/-- A reanchored physical cell retains the supplied rational map literally. -/
theorem ofReanchor_map {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point target.time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point target.time - 1) /
        ((curve.point source.time)⁻¹ * curve.point target.time + 1)) ≤ 1 / 9)
    (target_eq : BranchAt.chart target =
      (BranchAt.chart source).reanchorExact nonzero (curve.point target.time) denominator bound)
    {coordinate : Spatial.Coordinate 0
      (Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (map : RationalPolynomial) (parameterization : Parameterization map source.time target.time)
    (pullback : Pullback differential source
      (Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart) map) :
    Cell.map (ofReanchor differential source target nonzero denominator bound target_eq stages map
      parameterization pullback) =
      map := by
  unfold ofReanchor Cell.map
  rfl

/-- The retained physical cell consumes the exact supplied original source-stage model at every depth. -/
theorem ofReanchor_model {curve : RationalCurve} (differential : Differential curve) (source target : BranchAt curve)
    (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point target.time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point target.time - 1) /
        ((curve.point source.time)⁻¹ * curve.point target.time + 1)) ≤ 1 / 9)
    (target_eq : BranchAt.chart target =
      (BranchAt.chart source).reanchorExact nonzero (curve.point target.time) denominator bound)
    {coordinate : Spatial.Coordinate 0
      (Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (map : RationalPolynomial) (parameterization : Parameterization map source.time target.time)
    (pullback : Pullback differential source
      (Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart) map) (depth : Nat) :
    (Cell.primitive (ofReanchor differential source target nonzero denominator bound target_eq stages map
      parameterization pullback)).program.model depth = (stages depth).path := by
  unfold ofReanchor Cell.primitive
  rw [PrimitiveEdge.castEndpoints_program, Chart.Anchored.AnchoredChart.reanchorExactEdge_program]
  rfl

/-- Adopt one supplied reduced coordinate and source-stage family through the actual target's reduced-point equation.

The physical target, map and primitive program retain their original
owners. Equality transports only the stage indices, so independent anchored
continuations can consume the same original coordinate and derivative caches.
-/
@[expose] def ofReanchorReduced {curve : RationalCurve} (differential : Differential curve)
    (source target : BranchAt curve) (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point target.time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point target.time - 1) /
        ((curve.point source.time)⁻¹ * curve.point target.time + 1)) ≤ 1 / 9)
    (target_eq : BranchAt.chart target =
      (BranchAt.chart source).reanchorExact nonzero (curve.point target.time) denominator bound)
    (finish : Canonical)
    (reduced_eq : Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart = finish)
    {coordinate : Spatial.Coordinate 0 finish} (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (map : RationalPolynomial) (parameterization : Parameterization map source.time target.time)
    (pullback : Pullback differential source finish map) : Cell differential source target := by
  cases reduced_eq
  exact ofReanchor differential source target nonzero denominator bound target_eq stages map parameterization pullback

/-- Reduced-point index transport retains the exact supplied source program, including every original stage cache. -/
theorem ofReanchorReduced_program {curve : RationalCurve} (differential : Differential curve)
    (source target : BranchAt curve) (nonzero : curve.point source.time ≠ 0)
    (denominator : (curve.point source.time)⁻¹ * curve.point target.time + 1 ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq
      (((curve.point source.time)⁻¹ * curve.point target.time - 1) /
        ((curve.point source.time)⁻¹ * curve.point target.time + 1)) ≤ 1 / 9)
    (target_eq : BranchAt.chart target =
      (BranchAt.chart source).reanchorExact nonzero (curve.point target.time) denominator bound)
    (finish : Canonical)
    (reduced_eq : Reconstruction.exactReducedValue (curve.point target.time) (BranchAt.chart target).chart = finish)
    {coordinate : Spatial.Coordinate 0 finish} (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (map : RationalPolynomial) (parameterization : Parameterization map source.time target.time)
    (pullback : Pullback differential source finish map) (finishBound : Gaussian.Norm.Basic.normSq finish ≤ 1 / 9) :
    (Cell.primitive (ofReanchorReduced differential source target nonzero denominator bound target_eq finish reduced_eq
      stages map parameterization pullback)).program = Local.Primitive.program stages (by decide) finishBound := by
  cases reduced_eq
  unfold ofReanchorReduced ofReanchor Cell.primitive
  rw [PrimitiveEdge.castEndpoints_program, Chart.Anchored.AnchoredChart.reanchorExactEdge_program]

end Cell

/-- An original dependent finite source word on one retained curve and one supplied derivative cache. -/
abbrev Word {curve : RationalCurve} (differential : Differential curve) :=
  Data.List.Path (Cell differential) (fun source : BranchAt curve => curve.point source.time ≠ 0)

namespace Word

variable {curve : RationalCurve} {differential : Differential curve}

/-- Read the retained terminal anchored branch by walking the original finite word. -/
@[expose] def terminal : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    Word differential source targets → BranchAt curve :=
  fun {_ _} word => Data.List.Path.terminal word

/-- Assemble source edges against one supplied original terminal cache without walking suffix endpoints again. -/
@[expose] def primitiveTo : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → (finish : BranchAt curve) → terminal word = finish →
      PrimitivePath (BranchAt.output source) (BranchAt.output finish) :=
  fun {_ _} word finish same => PrimitivePath.ofListPathTo BranchAt.output Cell.primitive word finish same

/-- Supplying a retained original terminal changes no source-program occurrence or order. -/
theorem primitiveTo_programs {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) (finish : BranchAt curve) (same : terminal word = finish) :
    (primitiveTo word finish same).programs = (primitiveTo word (terminal word) rfl).programs := by
  cases same
  rfl

/-- Assemble the existing primitive path with one retained terminal walk and the original cached endpoint outputs. -/
@[expose] def primitive {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) :
    PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)) :=
  let finish := terminal word
  primitiveTo word finish rfl

/-- Read the same actual rational maps in original source-cell order. -/
@[expose] def maps : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    Word differential source targets → List RationalPolynomial :=
  fun {_ _} word => Data.List.Path.readSteps Cell.map word

/-- The original physical source program and map words retain their complete paired whole-cell admissions. -/
theorem admission : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) →
    List.Forall₂ (Admission differential) (primitive word).programs (maps word)
  | _, _, .nil _ _ => .nil
  | _, _, .cons cell tail => .cons (Cell.admission cell) (admission tail)

/-- Every original source word has ordered physical parameter endpoints. -/
theorem ordered : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → source.time ≤ (terminal word).time
  | source, _, .nil _ _ => Basic.le_refl source.time
  | _, _, .cons cell tail => (Cell.parameterization cell).ordered.trans (ordered tail)

/-- The exact ordered map word covers every original physical parameter between its original endpoints.

The witness selects an actual retained map occurrence and a bounded source
cell parameter. The finite proof uses local constructive coverage and the
actual shared source-target parameter at every original step.
-/
theorem covers : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → (time : Rational) → source.time ≤ time →
    time ≤ (terminal word).time →
    time = source.time ∨ ∃ map, map ∈ (maps word) ∧ ∃ parameter : Rational,
      0 ≤ parameter ∧ parameter ≤ 1 ∧
        map.eval (Gaussian.Cast.Path.ofCoordinate parameter) = Gaussian.Cast.Path.ofCoordinate time
  | source, _, .nil _ _, time, lower, upper => .inl (Basic.le_antisymm _ _ upper lower)
  | _, _, .cons (finish := middle) cell tail, time, lower, upper => by
    by_cases before : time ≤ middle.time
    · obtain ⟨parameter, insideLower, insideUpper, reading⟩ := (Cell.parameterization cell).covers time lower before
      exact .inr ⟨(Cell.map cell), .head _, parameter, insideLower, insideUpper, reading⟩
    · have after : middle.time ≤ time := (Basic.le_total middle.time time).resolve_right before
      cases covers tail time after upper with
      | inl equal =>
        obtain ⟨parameter, insideLower, insideUpper, reading⟩ := (Cell.parameterization cell).covers time lower
          (equal ▸ Basic.le_refl _)
        exact .inr ⟨(Cell.map cell), .head _, parameter, insideLower, insideUpper, reading⟩
      | inr witness =>
        obtain ⟨map, member, parameter, insideLower, insideUpper, reading⟩ := witness
        exact .inr ⟨map, .tail _ member, parameter, insideLower, insideUpper, reading⟩

/-- Every physical point of the original source word is nonzero, including the retained endpoints.

Local admissions give pointwise exclusion on each actual mapped cell.
Constructive parameter coverage transfers it to the entire original
physical interval; an empty word uses its retained endpoint certificate.
-/
theorem nonzero : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → (time : Rational) → source.time ≤ time →
      time ≤ (terminal word).time → curve.point time ≠ 0
  | _, _, .nil _ included, time, lower, upper =>
      (Basic.le_antisymm _ _ upper lower).symm ▸ included
  | _, _, .cons (finish := middle) cell tail, time, lower, upper => by
    by_cases before : time ≤ middle.time
    · obtain ⟨parameter, insideLower, insideUpper, reading⟩ :=
        (Cell.parameterization cell).covers time lower before
      have excluded := ((Cell.admission cell) 0 parameter insideLower insideUpper).2.1
      rw [reading] at excluded
      exact excluded
    · exact nonzero tail time ((Basic.le_total middle.time time).resolve_right before) upper

/-- The actual assembled source program output has the original continued anchored endpoint meaning. -/
def integral_eq_difference {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) :
    Equivalence.NamedEquivalent (primitive word).integralSum.name
      (primitiveDifference (BranchAt.output source) (BranchAt.output (terminal word))).name :=
  (primitive word).integralSum_eq_difference

/-- Transport the initial geometric branch along the same supplied original physical-path comparison.

The source word retains complete physical cell coverage and source FTC;
the supplied original comparison independently owns whole-path zero
exclusion, cut conventions, endpoint samples and signed crossings. The
endpoint equations bind both owners without replacing either cache bank.
-/
def branch {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (comparison : Path.Winding.Comparison prepared.edge (1 : Rational))
    (_source_eq : source.time = start) (_terminal_eq : (terminal word).time = stop)
    (_differential_eq : prepared.differential = differential)
    (initial : Lifted (1 : Rational)) (initial_eq : initial.direction = comparison.traversal.initial.direction) :
    Path.Branch comparison.traversal initial := Path.Branch.ofComparison comparison initial initial_eq

end Word

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
