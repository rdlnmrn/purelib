module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.RootLocation
public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Riemann.RootContinuation.CoherentRoot
public import Purelib.Riemann.RootContinuation.CoherentRoot.PointComparison
public import Purelib.Riemann.RootContinuation.CoherentRoot.Refinement
public import Purelib.RootIsolation.FTA.Squarefree.Input
public import Purelib.RootIsolation.FTA.Squarefree.Prepare
public import Purelib.RootIsolation.Track.Refinement
public import TestPurelib.LinearAlgebra.Matrix.HermitianInertia.Basic

import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootIncidence
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Reality
import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Reduction
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Kernel
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Inverse
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Perturbation
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Endpoint
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Prepare
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Reality
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Roots
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Clearance
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Realization
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Readback
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Ownership
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Selection
-- This regression reduces the original ordered RootIndex.enumerate body.
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
public import Purelib.RootIsolation.Subdivision.WindingOne
import Purelib.NumberTheory.SquareClass.Gaussian.Nonsquare
public import TestPurelib.RootIsolation.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.GaussianColumn
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Components.Projection
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Polynomial.Dense.Gaussian.Roots.Certificate
public import Purelib.Polynomial.Power.Gaussian.Squarefree
public import Purelib.Polynomial.Clearance.Box.Line.Bezout
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
public import Purelib.Polynomial.Dense.Rational.Bezout.GCD
import Purelib.Polynomial.Dense.Gaussian.Path.Axis
import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Constant
import Purelib.Geometry.Rational.Box.Point
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Fin

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Exact inertia of a nondiagonal matrix and its sheared congruence. -/

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.Approximation
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity
open Purelib.Riemann
open Purelib.Riemann.RootContinuation.CoherentRoot (PointComparison PointSeparation)
open Purelib.Data.Gaussian.Components
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open TestPurelib.RootIsolation.Power (squarePolynomial ambient powerInput squareInitial)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.Polynomial.Approximation.Gaussian.Localization
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

namespace TestPurelib.LinearAlgebra.Matrix.HermitianInertia

/-- Shared Hermitian inertia test fixture `squareParameterTrack`. -/
@[expose] public def squareParameterTrack : Purelib.RootIsolation.Track.Basic.WindingOneTrack
    squarePolynomial ambient :=
  let input := powerInput ⟨2, by decide⟩ (by decide)
  Purelib.RootIsolation.Subdivision.WindingOne.ofInitial input input.elimination
    squareInitial

/-- Shared Hermitian inertia test fixture `squareParameter`. -/
@[expose] public def squareParameter : RootContinuation.CoherentRoot.CertifiedName squareParameterTrack :=
  let input := powerInput ⟨2, by decide⟩ (by decide)
  RootContinuation.CoherentRoot.certifiedName squareParameterTrack input.degreePositive

/-- The original square-root track is not equivalent to any exact Gaussian rational. -/
private theorem squareParameter_not_exact (point : Canonical) :
    Equivalence.NamedEquivalent squareParameter.value.name
      (CoherentNamed.Coherence.exact point).name → False := by
  intro equivalent
  let polynomial := squarePolynomial
  have readings := Horner.horner_respects squareParameter.value (CoherentNamed.Coherence.exact point)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    equivalent (Equivalence.NamedEquivalent.refl _) polynomial.coeffs
  have exactReading := Horner.polynomialEval_exact polynomial point
  have zero := squareParameter.polynomial_zero
  have comparison := (Equivalence.NamedEquivalent.symm exactReading).trans
    ((Equivalence.NamedEquivalent.symm readings).trans zero)
  have evaluates : polynomial.eval point = 0 :=
    comparison.constant_samples_eq (polynomial.eval point) 0 (fun _ => rfl) (fun _ => rfl)
  change (Power.Gaussian.rootPolynomial 2 ⟨2, by decide⟩).eval point = 0 at evaluates
  rw [Power.Gaussian.rootPolynomial_eval] at evaluates
  have square : point * point = 2 := by
    have := Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero evaluates
    simpa only [pow_two] using this
  exact Purelib.NumberTheory.SquareClass.Gaussian.Nonsquare.mul_self_ne_two point square

/-- Project each original cached root sample to its real coordinate. -/
@[expose] public def squareParameterReal : GeometricApproximation where
  sample index := Projection.realPart (squareParameter.geometric.sample index)
  errorScale := squareParameter.geometric.errorScale
  errorScale_nonneg := squareParameter.geometric.errorScale_nonneg
  later_close := by
    intro earlier later ordered
    rw [← Projection.realPart_sub]
    exact (Projection.normSq_realPart_le _).trans (squareParameter.geometric.later_close ordered)
  centerBound := squareParameter.geometric.centerBound
  centerBound_nonneg := squareParameter.geometric.centerBound_nonneg
  sample_bounded := fun index =>
    (Projection.normSq_realPart_le _).trans (squareParameter.geometric.sample_bounded index)

/-- The discarded imaginary coordinate is paid by the original square residual. -/
public theorem squareParameter_projection_bound (index : Nat) :
    normSq (squareParameter.geometric.sample index - squareParameterReal.sample index) ≤
      quarterRadius
        (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack) index := by
  let z := squareParameter.geometric.sample index
  have inside := squareParameter.sample_inside index
  have xlarge : (1 : Rational) ≤ z.re := inside.1
  have xnonneg : (0 : Rational) ≤ z.re := (by decide : (0 : Rational) ≤ 1).trans xlarge
  have twiceLarge : (1 : Rational) ≤ z.re + z.re := by
    have added := add_le_add_direct xlarge xnonneg
    calc
      _ = 1 + 0 := by ring1
      _ ≤ _ := added
  have squareLarge : (1 : Rational) ≤ (z.re + z.re) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) twiceLarge 2
  have imaginaryNonnegative := sq_nonneg_direct z.im
  have productBound := mul_le_mul_of_nonneg_right_direct squareLarge imaginaryNonnegative
  have realNonnegative := sq_nonneg_direct (z.re * z.re - z.im * z.im - 2)
  have expanded : z.im ^ 2 ≤ (z.re * z.re - z.im * z.im - 2) ^ 2 +
      (z.re * z.im + z.im * z.re) ^ 2 := by
    have product : z.im ^ 2 ≤ (z.re * z.im + z.im * z.re) ^ 2 := by
      calc
        _ = 1 * z.im ^ 2 := by ring1
        _ ≤ (z.re + z.re) ^ 2 * z.im ^ 2 := productBound
        _ = _ := by ring1
    have add := add_le_add_direct realNonnegative product
    simpa only [Purelib.Data.Rat.Fraction.zero_add] using add
  have residual := squareParameter.residual index
  rw [← squareParameter.approximation_eq] at residual
  change normSq (squarePolynomial.eval z) ≤ _ at residual
  change normSq (z - Projection.realPart z) ≤ _
  have pointwise : normSq (z - Projection.realPart z) ≤ normSq (squarePolynomial.eval z) := by
    have projected : normSq (z - Projection.realPart z) = z.im ^ 2 := by
      change (z.re - z.re) ^ 2 + (z.im - 0) ^ 2 = _
      ring1
    have evaluated : normSq (squarePolynomial.eval z) =
        (z.re * z.re - z.im * z.im - 2) ^ 2 + (z.re * z.im + z.im * z.re) ^ 2 := by
      change normSq ((Power.Gaussian.rootPolynomial 2 ⟨2, by decide⟩).eval z) = _
      rw [Power.Gaussian.rootPolynomial_eval, pow_two]
      change (z.re * z.re - z.im * z.im - 2) ^ 2 +
        (z.re * z.im + z.im * z.re - 0) ^ 2 = _
      ring1
    rw [projected, evaluated]
    exact expanded
  exact pointwise.trans residual

/-- The original name agrees with its real projection using the same cached samples. -/
@[expose] public def squareParameter_real_agrees :
    Equivalence.NamedEquivalent squareParameter.value.name squareParameterReal.toApproximation.toNamed :=
  squareParameter.geometric_agrees.trans
    ((squareParameter.geometric.equivalentOfSamplesClose squareParameterReal
      (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack)
      (RootContinuation.CoherentRoot.residualScale_nonneg squarePolynomial ambient squareParameterTrack)
      squareParameter_projection_bound).toNamed)

example (index : Nat) : (squareParameterReal.sample index).im = 0 := rfl

/-- Shared Hermitian inertia test fixture `squareParameter_sample_bounds`. -/
public theorem squareParameter_sample_bounds (index : Nat) :
    nondiagonalSecond.start ≤ (squareParameterReal.sample index).re ∧
      (squareParameterReal.sample index).re ≤ nondiagonalSecond.stop := by
  have inside := squareParameter.sample_inside index
  change (1 : Rational) ≤ (squareParameter.approximation.sample index).re ∧
    (squareParameter.approximation.sample index).re ≤ 2
  exact ⟨inside.1, inside.2.1.trans (by decide)⟩

/-- The checked original two-piece path used by the root incidence. -/
@[expose] public def nondiagonalChain : Chain [nondiagonalFirst, nondiagonalSecond] := by
  have secondHermitian : CoefficientHermitian nondiagonalSecond := by
    change CoefficientHermitian nondiagonalFirst
    exact nondiagonalFirstHermitian
  exact .cons (by decide +kernel) nondiagonalFirstHermitian (by decide +kernel)
    (fun _ _ => rfl) (.single (by decide +kernel) secondHermitian)

/-- The original exact linear root used to test a join. -/
private def exactJoinPolynomial : RootContinuation.CoherentRoot.GaussianPolynomial := ⟨[1, -1]⟩

/-- The same exact polynomial owner and its checked root at the displayed join. -/
private def exactJoinRoot : Gaussian.Roots.Certificate.ExactRoot exactJoinPolynomial :=
  ⟨1, by decide +kernel⟩

/-- Execute the exact-root scan on the checked original two-piece chain. -/
private def exactJoinAttempt := nondiagonalChain.locateExactRootJoin exactJoinRoot

example : (exactJoinAttempt.location.map fun location =>
    (location.leftIndex.val, location.rightIndex.val)) = some (0, 1) := by decide +kernel

/-- Extract the actual successful scan result, retaining the original checked chain. -/
private def exactJoinLocation : ExactRootJoin exactJoinRoot nondiagonalChain := by
  have success : exactJoinAttempt.location.isSome = true := by decide +kernel
  cases found : exactJoinAttempt.location with
  | none => rw [found] at success; cases success
  | some location => exact location

example : exactJoinLocation.leftIndex.val = 0 ∧ exactJoinLocation.rightIndex.val = 1 := by decide +kernel

example : (nondiagonalChain.locateExactRootJoin exactJoinRoot).location.isSome = true := by decide +kernel

/-- Both actual incident characteristic programs agree at the same checked root. -/
private def exactJoinCharacteristicComparison (z : Canonical) :=
  Characteristic.ExactRootJoin.spectral_agrees exactJoinLocation z

/-- The same exact source compares the original pencil determinants on both sides. -/
private def exactJoinPencilComparison (z : Canonical) :=
  let source := Geometric.GeometricApproximation.exact exactJoinRoot.point
  let agreement := Geometric.Coherent.Comparison.exact_agreesWith exactJoinRoot.point source (fun _ => rfl)
  Characteristic.ExactRootJoin.pencil_agrees exactJoinLocation z source agreement

/-- A different exact polynomial root is checked against the same original join. -/
private def offJoinPolynomial : RootContinuation.CoherentRoot.GaussianPolynomial := ⟨[1, -2]⟩

/-- The retained exact root of the off-join polynomial. -/
private def offJoinRoot : Gaussian.Roots.Certificate.ExactRoot offJoinPolynomial :=
  ⟨2, by decide +kernel⟩

example : (nondiagonalChain.locateExactRootJoin offJoinRoot).location.isSome = false := by decide +kernel

/-- The squarefree original polynomial for a track around the rational join. -/
@[expose] public def joinTrackPolynomial : RootContinuation.CoherentRoot.GaussianPolynomial :=
  Power.Gaussian.rootPolynomial 1 ⟨2, by decide⟩

/-- The original squarefree input used by the join track. -/
@[expose] public def joinTrackInput : FTA.Squarefree.Input joinTrackPolynomial where
  squarefree := Power.Gaussian.Squarefree.squarefree (by decide) ⟨2, by decide⟩
  degreeAtLeastTwo := by
    unfold joinTrackPolynomial
    rw [Power.Gaussian.rootPolynomial_degree]

/-- The original local box enclosing the positive root at the path join. -/
@[expose] public def joinTrackBox : RootContinuation.CoherentRoot.Box :=
  ⟨1 / 2, 3 / 2, -1 / 4, 1 / 4, by decide, by decide⟩

/-- The original winding-one state and its four checked ambient lines. -/
@[expose] public def joinTrackInitial : State.WindingOne.Basic.WindingOneState joinTrackPolynomial joinTrackBox := by
  let left := Clearance.Box.Line.Bezout.verticalOfCoprime joinTrackPolynomial joinTrackBox joinTrackBox.xLower
    (Dense.Rational.Bezout.certificateOfConstantGCD
      (Axis.verticalPathReal joinTrackPolynomial joinTrackBox.xLower)
      (Axis.verticalPathImag joinTrackPolynomial joinTrackBox.xLower)
      (by decide +kernel) (by decide +kernel))
  let right := Clearance.Box.Line.Bezout.verticalOfCoprime joinTrackPolynomial joinTrackBox joinTrackBox.xUpper
    (Dense.Rational.Bezout.certificateOfConstantGCD
      (Axis.verticalPathReal joinTrackPolynomial joinTrackBox.xUpper)
      (Axis.verticalPathImag joinTrackPolynomial joinTrackBox.xUpper)
      (by decide +kernel) (by decide +kernel))
  let bottom := Clearance.Box.Line.Bezout.horizontalOfCoprime joinTrackPolynomial joinTrackBox joinTrackBox.yLower
    (Dense.Rational.Bezout.certificateOfConstantGCD
      (Axis.horizontalPathReal joinTrackPolynomial joinTrackBox.yLower)
      (Axis.horizontalPathImag joinTrackPolynomial joinTrackBox.yLower)
      (by decide +kernel) (by decide +kernel))
  let top := Clearance.Box.Line.Bezout.horizontalOfCoprime joinTrackPolynomial joinTrackBox joinTrackBox.yUpper
    (Dense.Rational.Bezout.certificateOfConstantGCD
      (Axis.horizontalPathReal joinTrackPolynomial joinTrackBox.yUpper)
      (Axis.horizontalPathImag joinTrackPolynomial joinTrackBox.yUpper)
      (by decide +kernel) (by decide +kernel))
  exact
    { box := joinTrackBox
      refinesAmbient := Box.refines_refl joinTrackBox
      proper := by constructor <;> decide
      clearance := Clearance.Box.Boundary.Lines.boundaryOfLines left right bottom top
      rawWindingFour := by decide +kernel
      ambientLeftClearance := left
      ambientRightClearance := right
      ambientBottomClearance := bottom
      ambientTopClearance := top }

/-- The original shrinking track and cached coherent root of that same polynomial. -/
@[expose] public def joinTrack : Track.Basic.WindingOneTrack joinTrackPolynomial joinTrackBox :=
  Subdivision.WindingOne.ofInitial joinTrackInput joinTrackInput.elimination joinTrackInitial

/-- Cache the original join track's coherent root. -/
@[expose] public def joinTrackRoot : RootContinuation.CoherentRoot.CertifiedName joinTrack :=
  RootContinuation.CoherentRoot.certifiedName joinTrack joinTrackInput.degreePositive

/-- The exact candidate remains indexed by the same polynomial as the original track. -/
@[expose] public def joinTrackExactRoot : Gaussian.Roots.Certificate.ExactRoot joinTrackPolynomial :=
  ⟨1, by decide +kernel⟩

/-- The actual exact-root join scan uses the same checked chain and polynomial owner. -/
@[expose] public def joinTrackLocation : ExactRootJoin joinTrackExactRoot nondiagonalChain := by
  let attempt := nondiagonalChain.locateExactRootJoin joinTrackExactRoot
  have success : attempt.location.isSome = true := by decide +kernel
  cases found : attempt.location with
  | none => rw [found] at success; cases success
  | some location => exact location

/-- The actual coefficient-computed point comparison retains the original track and checked join. -/
@[expose] public def joinTrackComparison :=
  joinTrackLocation.compareTrack joinTrackRoot joinTrackInput.toPositive 0

/-- Each original sample's distance from one is bounded by its original polynomial residual. -/
public theorem joinTrack_sample_close (index : Nat) :
    normSq (joinTrackRoot.approximation.sample index - 1) ≤
      quarterRadius
        (RootContinuation.CoherentRoot.residualScale joinTrackPolynomial joinTrackBox joinTrack) index := by
  let z := joinTrackRoot.approximation.sample index
  have inside := joinTrackRoot.sample_inside index
  have nonnegative : (0 : Rational) ≤ z.re := (by decide : (0 : Rational) ≤ 1 / 2).trans inside.1
  have large : (1 : Rational) ≤ z.re + 1 := by
    calc
      _ = 0 + 1 := by ring1
      _ ≤ _ := add_le_add_direct nonnegative (by decide)
  have square : (1 : Rational) ≤ (z.re + 1) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) large 2
  have factorBound : (1 : Rational) ≤ normSq (z + 1) := by
    have sum := add_le_add_direct square (sq_nonneg_direct z.im)
    calc
      _ = 1 + 0 := by ring1
      _ ≤ (z.re + 1) ^ 2 + z.im ^ 2 := sum
      _ = normSq (z + 1) := by
        change _ = (z.re + 1) ^ 2 + (z.im + 0) ^ 2
        ring1
  have productBound := mul_le_mul_of_nonneg_left_direct factorBound
    (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg (z - 1))
  have displacement : normSq (z - 1) ≤ normSq (joinTrackPolynomial.eval z) := by
    calc
      _ = normSq (z - 1) * 1 := by ring1
      _ ≤ normSq (z - 1) * normSq (z + 1) := productBound
      _ = normSq ((z - 1) * (z + 1)) := (Purelib.Data.Gaussian.Norm.Basic.normSq_mul _ _).symm
      _ = normSq (joinTrackPolynomial.eval z) := by
        apply congrArg normSq
        change (z - 1) * (z + 1) = (Power.Gaussian.rootPolynomial 1 ⟨2, by decide⟩).eval z
        rw [Power.Gaussian.rootPolynomial_eval, pow_two]
        ring1
  have residual := joinTrackRoot.residual index
  rw [← joinTrackRoot.approximation_eq] at residual
  exact displacement.trans residual

/-- The original tracked root is operationally equivalent to its exact rational point. -/
@[expose] public def joinTrackApproxEquivalent : Equivalence.Equivalent joinTrackRoot.approximation
    (Sequence.Constant.constantApproximation 1) :=
  Sequence.Equivalence.equivalent_constant joinTrackRoot.approximation 1
    (RootContinuation.CoherentRoot.residualScale joinTrackPolynomial joinTrackBox joinTrack)
    (RootContinuation.CoherentRoot.residualScale_nonneg joinTrackPolynomial joinTrackBox joinTrack)
    joinTrack_sample_close

/-- A retained point comparison must take its equality branch when the original samples agree with that root. -/
public theorem pointComparison_hasScalar {polynomial : RootContinuation.CoherentRoot.GaussianPolynomial}
    {ambient : RootContinuation.CoherentRoot.Box}
    {track : RootContinuation.CoherentRoot.WindingOneTrack polynomial ambient}
    {root : RootContinuation.CoherentRoot.CertifiedName track} {point : Canonical} {start : Nat}
    (comparison : PointComparison root point start)
    (zero : polynomial.eval point = 0)
    (equivalent : Equivalence.Equivalent root.approximation (Sequence.Constant.constantApproximation point)) :
    comparison.scalar?.isSome = true := by
  cases comparison with
  | nonroot separation => exact (separation.nonzero (separation.value_eq.symm.trans zero)).elim
  | root cofactor refinement budget outcome =>
    cases outcome with
    | equal _ => rfl
    | distinct separation =>
      have positive := pow_pos_direct separation.positive 2
      let compared := equivalent.compare refinement.index 0 (separation.gap ^ 2) positive
      have lower := separation.lower (refinement.sample_inside compared.left_ge)
        (Box.Point.pointBox_contains point)
      have close := compared.close (Nat.le_refl compared.leftIndex) (Nat.le_refl compared.rightIndex)
      change normSq (root.approximation.sample compared.leftIndex - point) < separation.gap ^ 2 at close
      exact (not_lt_of_ge lower close).elim

/-- The actual coefficient-computed join comparison selects its equality branch. -/
public theorem joinTrackComparison_hasScalar : joinTrackComparison.scalar?.isSome = true := by
  have samePoint :
      (⟨([nondiagonalFirst, nondiagonalSecond].get joinTrackLocation.leftIndex).stop, 0⟩ : Canonical) = 1 := by
    have same := joinTrackLocation.point_eq.symm
    exact same
  apply pointComparison_hasScalar joinTrackComparison
  · rw [samePoint]
    exact joinTrackExactRoot.root
  · rw [samePoint]
    exact joinTrackApproxEquivalent

/-- Three empty matrices retain joins at both roots of the original polynomial. -/
@[expose] public def negativeJoinPiece : RawPiece 0 := ⟨-2, -1, emptyPiece.entries⟩

/-- The middle piece connects the two distinct polynomial roots. -/
@[expose] public def middleJoinPiece : RawPiece 0 := ⟨-1, 1, emptyPiece.entries⟩

/-- The final piece follows the join at the original tracked root. -/
@[expose] public def positiveJoinPiece : RawPiece 0 := ⟨1, 2, emptyPiece.entries⟩

/-- The original three-piece chain keeps both joins and their incident indices. -/
@[expose] public def twoJoinChain : Chain [negativeJoinPiece, middleJoinPiece, positiveJoinPiece] :=
  .cons (by decide) (fun row => Fin.elim0 row) (by decide) (fun row => Fin.elim0 row)
    (.cons (by decide) (fun row => Fin.elim0 row) (by decide) (fun row => Fin.elim0 row)
      (.single (by decide) (fun row => Fin.elim0 row)))

/-- Compare the original positive-root track with the other exact root. -/
@[expose] public def negativeJoinComparison := PointComparison.prepare
  joinTrackRoot joinTrackInput.toPositive (-1) 0

/-- The retained positive-root ambient box excludes the negative root at every paid stage. -/
public theorem negativeJoin_outside
    (refinement : RootContinuation.CoherentRoot.Refinement joinTrackRoot 0) :
    ¬ refinement.current.box.Contains (-1) := by
  intro inside
  have ambientInside := refinement.current.refinesAmbient.contains inside
  have lower : (1 / 2 : Rational) ≤ -1 := ambientInside.1
  exact (by decide : ¬ ((1 / 2 : Rational) ≤ -1)) lower

/-- The actual point comparison returns its original cofactor, refinement and separation. -/
public theorem negativeJoinComparison_distinct :
    (match negativeJoinComparison with
    | .root _ _ _ (.distinct _) => true
    | _ => false) = true := by
  have zero : joinTrackPolynomial.eval (-1) = 0 := by decide +kernel
  unfold negativeJoinComparison PointComparison.prepare
  rw [dite_eq_left zero]
  dsimp only
  rw [dite_eq_right (negativeJoin_outside _)]

/-- The selected distinct branch exposes its original quotient, request and positive gap. -/
private theorem negativeJoinComparison_certificates :
    match negativeJoinComparison with
    | .root cofactor refinement _ (.distinct separation) =>
        cofactor.value ≠ 0 ∧ refinement.targetSq = cofactor.radius joinTrackBox ^ 2 ∧
          0 ≤ refinement.index ∧ 0 < separation.gap
    | _ => False := by
  have distinct := negativeJoinComparison_distinct
  cases comparison : negativeJoinComparison with
  | nonroot _ => rw [comparison] at distinct; cases distinct
  | root cofactor refinement budget outcome =>
    cases outcome with
    | equal _ => rw [comparison] at distinct; cases distinct
    | distinct separation => exact ⟨cofactor.valueNonzero, budget, refinement.index_ge, separation.positive⟩

/-- Compare the same retained track against both endpoints of the original middle piece. -/
@[expose] public def middleEndpointChain : Chain [middleJoinPiece] :=
  .single (by decide) (fun row => Fin.elim0 row)

/-- Retain both original coefficient-computed endpoint comparisons. -/
@[expose] public def middleEndpointComparisons :=
  middleEndpointChain.compareTrackEndpoints joinTrackRoot joinTrackInput.toPositive 0

example : middleEndpointComparisons.first = negativeJoinComparison := rfl

/-- The original first-endpoint result retains its paid cofactor and positive separation. -/
example :
    match middleEndpointComparisons.first with
    | .root cofactor refinement _ (.distinct separation) =>
        cofactor.value ≠ 0 ∧ refinement.targetSq = cofactor.radius joinTrackBox ^ 2 ∧
          0 ≤ refinement.index ∧ 0 < separation.gap
    | _ => False := negativeJoinComparison_certificates

/-- The original final-endpoint comparison identifies the retained tracked root. -/
public theorem middleEndpoint_last_success : middleEndpointComparisons.last.scalar?.isSome = true := by
  apply pointComparison_hasScalar middleEndpointComparisons.last
  · exact joinTrackExactRoot.root
  · exact joinTrackApproxEquivalent

/-- Read the actual final-endpoint scalar returned by the retained comparison. -/
@[expose] public def middleEndpointLastReading :
    {reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar joinTrackRoot.value //
      middleEndpointComparisons.last.scalar? = some reading} := by
  have success := middleEndpoint_last_success
  cases found : middleEndpointComparisons.last.scalar? with
  | none => rw [found] at success; cases success
  | some reading => exact ⟨reading, rfl⟩

example : middleEndpointLastReading.val.value = ⟨middleEndpointChain.lastPiece.stop, 0⟩ :=
  middleEndpointComparisons.last_value middleEndpointLastReading.property

/-- Classify the same original root against the original middle-piece endpoints. -/
@[expose] public def middleRootClassification :=
  RootLocation.classify joinTrackRoot joinTrackInput.toPositive middleEndpointChain none 0 0

/-- Any last-endpoint branch reads the original endpoint from the same cached comparison. -/
example : match middleRootClassification.2 with
    | .last reading _ => reading.value = ⟨middleEndpointChain.lastPiece.stop, 0⟩
    | _ => True := by
  cases result : middleRootClassification.2 with
  | last reading same => exact middleRootClassification.1.endpoints.last_value same
  | _ => trivial

/-- The first endpoint of the next original piece is the tracked positive root. -/
@[expose] public def positiveEndpointChain : Chain [positiveJoinPiece] :=
  .single (by decide) (fun row => Fin.elim0 row)

/-- Classify the same original root with its first endpoint at the root. -/
@[expose] public def positiveRootClassification :=
  RootLocation.classify joinTrackRoot joinTrackInput.toPositive positiveEndpointChain none 0 0

/-- Shared Hermitian inertia test fixture `joinTrack_initial_box`. -/
public theorem joinTrack_initial_box : (joinTrackRoot.stateAt 0).box = joinTrackBox := by
  rw [joinTrackRoot.stateAt_eq]
  rfl

/-- Shared Hermitian inertia test fixture `positiveEndpointFirstReading`. -/
@[expose] public def positiveEndpointFirstReading :
    {reading : Purelib.Approximation.Gaussian.Provenance.Rational.Basic.RationalSidecar joinTrackRoot.value //
      positiveRootClassification.1.endpoints.first.scalar? = some reading} := by
  have success : positiveRootClassification.1.endpoints.first.scalar?.isSome = true := by
    apply pointComparison_hasScalar positiveRootClassification.1.endpoints.first
    · exact joinTrackExactRoot.root
    · exact joinTrackApproxEquivalent
  cases found : positiveRootClassification.1.endpoints.first.scalar? with
  | none => rw [found] at success; cases success
  | some reading => exact ⟨reading, rfl⟩

/-- Shared Hermitian inertia test fixture `positiveRootClassification_first`. -/
public theorem positiveRootClassification_first : positiveRootClassification.2 =
    .first positiveEndpointFirstReading.val positiveEndpointFirstReading.property := by
  apply positiveRootClassification.1.classify_first
  · rw [RootLocation.DomainCheck.current_eq, joinTrack_initial_box]
    decide +kernel
  · rw [RootLocation.DomainCheck.current_eq, joinTrack_initial_box]
    decide +kernel

/-- Shared Hermitian inertia test fixture `middleEndpoint_first_none`. -/
public theorem middleEndpoint_first_none : middleEndpointComparisons.first.scalar? = none := by
  have distinct := negativeJoinComparison_distinct
  change (match middleEndpointComparisons.first with
    | .root _ _ _ (.distinct _) => true | _ => false) = true at distinct
  cases comparison : middleEndpointComparisons.first with
  | nonroot _ => rfl
  | root _ _ _ outcome =>
    cases outcome with
    | distinct _ => rfl
    | equal _ => rw [comparison] at distinct; cases distinct

/-- Shared Hermitian inertia test fixture `middleRootClassification_last`. -/
public theorem middleRootClassification_last :
    middleRootClassification.2 = .last middleEndpointLastReading.val middleEndpointLastReading.property := by
  apply middleRootClassification.1.classify_last
  · rw [RootLocation.DomainCheck.current_eq, joinTrack_initial_box]
    decide +kernel
  · rw [RootLocation.DomainCheck.current_eq, joinTrack_initial_box]
    decide +kernel
  · exact middleEndpoint_first_none

example : match positiveRootClassification.2 with
    | .first reading _ => reading.value = ⟨positiveJoinPiece.start, 0⟩
    | _ => True := by
  cases result : positiveRootClassification.2 with
  | first reading same => exact positiveRootClassification.1.endpoints.first_value same
  | _ => trivial

/-- Retain all actual comparisons while searching both original joins. -/
@[expose] public def twoJoinScan := twoJoinChain.scanTrackJoins joinTrackRoot joinTrackInput.toPositive 0

/-- The negative original root is rejected before the later positive root is found. -/
public theorem twoJoinScan_found : twoJoinScan.find?.isSome = true := by
  have firstZero : joinTrackPolynomial.eval ⟨negativeJoinPiece.stop, 0⟩ = 0 := by decide +kernel
  have firstDistinct : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0).scalar?.isSome = false := by
    have distinct := negativeJoinComparison_distinct
    change (match PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0 with
      | .root _ _ _ (.distinct _) => true | _ => false) = true at distinct
    cases comparison : PointComparison.prepare joinTrackRoot
        joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0 with
    | nonroot _ => rfl
    | root _ _ _ outcome =>
      cases outcome with
      | distinct _ => rfl
      | equal _ => rw [comparison] at distinct; cases distinct
  have secondZero : joinTrackPolynomial.eval ⟨middleJoinPiece.stop, 0⟩ = 0 := by decide +kernel
  have secondEqual : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨middleJoinPiece.stop, 0⟩ 0).scalar?.isSome = true := by
    exact joinTrackComparison_hasScalar
  simp only [twoJoinScan, twoJoinChain, Chain.scanTrackJoins, TrackJoinScan.find?,
    dite_eq_left firstZero, dite_eq_left secondZero]
  rw [dite_eq_right (by rw [firstDistinct]; decide), dite_eq_left secondEqual]
  rfl

/-- The actual later scan result retains both original indices and the original root point. -/
private theorem twoJoinScan_readback :
    (twoJoinScan.find?.map fun found =>
      (found.location.leftIndex.val, found.location.rightIndex.val, found.candidate.point)) =
      some (1, 2, 1) := by
  have firstZero : joinTrackPolynomial.eval ⟨negativeJoinPiece.stop, 0⟩ = 0 := by decide +kernel
  have firstDistinct : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0).scalar?.isSome = false := by
    have distinct := negativeJoinComparison_distinct
    change (match PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0 with
      | .root _ _ _ (.distinct _) => true | _ => false) = true at distinct
    cases comparison : PointComparison.prepare joinTrackRoot
        joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0 with
    | nonroot _ => rfl
    | root _ _ _ outcome =>
      cases outcome with
      | distinct _ => rfl
      | equal _ => rw [comparison] at distinct; cases distinct
  have secondZero : joinTrackPolynomial.eval ⟨middleJoinPiece.stop, 0⟩ = 0 := by decide +kernel
  have secondEqual : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨middleJoinPiece.stop, 0⟩ 0).scalar?.isSome = true := by
    exact joinTrackComparison_hasScalar
  simp only [twoJoinScan, twoJoinChain, Chain.scanTrackJoins, TrackJoinScan.find?,
    dite_eq_left firstZero, dite_eq_left secondZero]
  rw [dite_eq_right (by rw [firstDistinct]; decide), dite_eq_left secondEqual]
  rfl

/-- The selected later match retains the point comparison computed for the original join. -/
private theorem twoJoinScan_comparison :
    match twoJoinScan.find? with
    | none => False
    | some found => HEq found.comparison (PointComparison.prepare joinTrackRoot
        joinTrackInput.toPositive ⟨middleJoinPiece.stop, 0⟩ 0) := by
  have firstZero : joinTrackPolynomial.eval ⟨negativeJoinPiece.stop, 0⟩ = 0 := by decide +kernel
  have firstDistinct : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0).scalar?.isSome = false := by
    have distinct := negativeJoinComparison_distinct
    change (match PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0 with
      | .root _ _ _ (.distinct _) => true | _ => false) = true at distinct
    cases comparison : PointComparison.prepare joinTrackRoot
        joinTrackInput.toPositive ⟨negativeJoinPiece.stop, 0⟩ 0 with
    | nonroot _ => rfl
    | root _ _ _ outcome =>
      cases outcome with
      | distinct _ => rfl
      | equal _ => rw [comparison] at distinct; cases distinct
  have secondZero : joinTrackPolynomial.eval ⟨middleJoinPiece.stop, 0⟩ = 0 := by decide +kernel
  have secondEqual : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨middleJoinPiece.stop, 0⟩ 0).scalar?.isSome = true := by
    exact joinTrackComparison_hasScalar
  simp only [twoJoinScan, twoJoinChain, Chain.scanTrackJoins, TrackJoinScan.find?,
    dite_eq_left firstZero, dite_eq_left secondZero]
  rw [dite_eq_right (by rw [firstDistinct]; decide), dite_eq_left secondEqual]
  rfl

/-- The selected later incidence is the actual result of the retained two-join scan. -/
@[expose] public def twoJoinScanMatch := twoJoinScan.find?.get twoJoinScan_found

example : (twoJoinScanMatch.location.leftIndex.val, twoJoinScanMatch.location.rightIndex.val,
    twoJoinScanMatch.candidate.point) = (1, 2, 1) := by
  have reading := twoJoinScan_readback
  cases result : twoJoinScan.find? with
  | none =>
      have found := twoJoinScan_found
      rw [result] at found
      cases found
  | some found =>
      rw [result] at reading
      have same : twoJoinScanMatch = found :=
        Option.some.inj ((Option.some_get twoJoinScan_found).trans result)
      rw [same]
      exact Option.some.inj reading

example : HEq twoJoinScanMatch.comparison (PointComparison.prepare joinTrackRoot
    joinTrackInput.toPositive ⟨middleJoinPiece.stop, 0⟩ 0) := by
  have comparison := twoJoinScan_comparison
  cases result : twoJoinScan.find? with
  | none => rw [result] at comparison; exact comparison.elim
  | some found =>
      rw [result] at comparison
      have same : twoJoinScanMatch = found :=
        Option.some.inj ((Option.some_get twoJoinScan_found).trans result)
      rw [same]
      exact comparison

example (z : Canonical) :
    (Characteristic.TrackJoinMatch.spectral? twoJoinScanMatch z).isSome = true :=
  Characteristic.TrackJoinMatch.spectral?_isSome twoJoinScanMatch z

example (z : Canonical) :
    (Characteristic.TrackJoinMatch.pencil? twoJoinScanMatch z
      joinTrackRoot.geometric joinTrackRoot.geometric_agrees).isSome = true :=
  Characteristic.TrackJoinMatch.pencil?_isSome twoJoinScanMatch z
    joinTrackRoot.geometric joinTrackRoot.geometric_agrees

/-- Scan every original join using the same shrinking track and coefficients. -/
private def joinTrackScan := nondiagonalChain.scanTrackJoins joinTrackRoot joinTrackInput.toPositive 0

example : joinTrackScan.count = nondiagonalChain.joinCount := joinTrackScan.count_eq

/-- The scan finds the join from the track without receiving a candidate root. -/
private theorem joinTrackScan_found : joinTrackScan.find?.isSome = true := by
  have zero : joinTrackPolynomial.eval ⟨nondiagonalFirst.stop, 0⟩ = 0 := by decide +kernel
  have equal : (PointComparison.prepare joinTrackRoot
      joinTrackInput.toPositive ⟨nondiagonalFirst.stop, 0⟩ 0).scalar?.isSome = true := by
    exact joinTrackComparison_hasScalar
  simp only [joinTrackScan, nondiagonalChain, Chain.scanTrackJoins, TrackJoinScan.find?,
    dite_eq_left zero]
  rw [dite_eq_left equal]
  rfl

/-- The actual selected join retains its original two incident pieces. -/
private def joinTrackScanMatch := joinTrackScan.find?.get joinTrackScan_found

example (z : Canonical) :
    (Characteristic.TrackJoinMatch.spectral? joinTrackScanMatch z).isSome = true :=
  Characteristic.TrackJoinMatch.spectral?_isSome joinTrackScanMatch z

example (z : Canonical) :
    (Characteristic.TrackJoinMatch.pencil? joinTrackScanMatch z
      joinTrackRoot.geometric joinTrackRoot.geometric_agrees).isSome = true :=
  Characteristic.TrackJoinMatch.pencil?_isSome joinTrackScanMatch z
    joinTrackRoot.geometric joinTrackRoot.geometric_agrees

/-- The same scan rejects the join when the original square-root track has a nonroot there. -/
private def squareTrackScan := nondiagonalChain.scanTrackJoins squareParameter
  (powerInput ⟨2, by decide⟩ (by decide)).toPositive 0

private theorem squareTrackScan_notFound : squareTrackScan.find?.isSome = false := by
  have nonroot : squarePolynomial.eval ⟨nondiagonalFirst.stop, 0⟩ ≠ 0 := by decide +kernel
  simp only [squareTrackScan, nondiagonalChain, Chain.scanTrackJoins, TrackJoinScan.find?,
    dite_eq_right nonroot]
  rfl

example : squareTrackScan.AllSeparated := by
  apply TrackJoinScan.allSeparated_of_find_none
  cases found : squareTrackScan.find? with
  | none => rfl
  | some matchFound =>
      have notFound := squareTrackScan_notFound
      rw [found] at notFound
      cases notFound

/-- Both original tracked characteristic readings are compared only on the checked equality branch. -/
private def joinTrackCharacteristicComparison (z : Canonical) :=
  Characteristic.ExactRootJoin.track_spectral? joinTrackLocation joinTrackComparison z

example (z : Canonical) : (joinTrackCharacteristicComparison z).isSome =
    joinTrackComparison.scalar?.isSome :=
  Characteristic.ExactRootJoin.track_spectral?_isSome joinTrackLocation joinTrackComparison z

example (z : Canonical) : (joinTrackCharacteristicComparison z).isSome = true :=
  (Characteristic.ExactRootJoin.track_spectral?_isSome joinTrackLocation joinTrackComparison z).trans
    joinTrackComparison_hasScalar

/-- Both original tracked pencil programs use the same cached root source. -/
private def joinTrackPencilComparison (z : Canonical) :=
  Characteristic.ExactRootJoin.track_pencil? joinTrackLocation joinTrackComparison z
    joinTrackRoot.geometric joinTrackRoot.geometric_agrees

example (z : Canonical) : (joinTrackPencilComparison z).isSome = true :=
  (Characteristic.ExactRootJoin.track_pencil?_isSome joinTrackLocation joinTrackComparison z
    joinTrackRoot.geometric joinTrackRoot.geometric_agrees).trans
      ((Characteristic.ExactRootJoin.track_spectral?_isSome joinTrackLocation joinTrackComparison z).trans
        joinTrackComparison_hasScalar)

/-- Locate the same certified square-root track in the original second piece. -/
private def squareParameterLocation :
    RootLocation [nondiagonalFirst, nondiagonalSecond] squareParameter :=
  RootLocation.ofBounds nondiagonalChain ⟨1, by decide⟩ squareParameterReal
    squareParameter_real_agrees (fun _ => rfl) squareParameter_sample_bounds

example : squareParameterLocation.index.val = 1 := rfl

example : squareParameterLocation.piece = nondiagonalSecond := rfl

/-- Run the bounded original-cache scan on the same certified square-root track. -/
private def squareParameterAttempt (start budget : Nat) :=
  RootLocation.attempt squareParameter nondiagonalChain squareParameterReal
    squareParameter_real_agrees (fun _ => rfl) (fun _ => rfl) start budget

/-- The original square-root track pays for separation from the second piece's left endpoint. -/
public opaque squareParameterLeftSeparation :
    PointSeparation squareParameter ⟨nondiagonalSecond.start, 0⟩ 0 :=
  PointSeparation.ofValue
  squareParameter ⟨nondiagonalSecond.start, 0⟩
  (squarePolynomial.eval ⟨nondiagonalSecond.start, 0⟩) rfl (by decide +kernel) 0

/-- The same original track pays for separation from the second piece's right endpoint. -/
public opaque squareParameterRightSeparation :
    PointSeparation squareParameter ⟨nondiagonalSecond.stop, 0⟩ 0 :=
  PointSeparation.ofValue
  squareParameter ⟨nondiagonalSecond.stop, 0⟩
  (squarePolynomial.eval ⟨nondiagonalSecond.stop, 0⟩) rfl (by decide +kernel) 0

/-- Both actual endpoint payments determine a common original cache stage. -/
@[expose] public def squareParameterSeparationStage :=
  max 0 (max squareParameterLeftSeparation.index squareParameterRightSeparation.index)

/-- The paid request retains the actual location returned by the general real-root locator. -/
private def squareParameterSeparatedLocation :
    {location : RootLocation [nondiagonalFirst, nondiagonalSecond] squareParameter //
      (squareParameterAttempt 0 (squareParameterSeparationStage + 1)).location = some location} := by
  have left := squareParameterLeftSeparation.separation
  rw [squareParameterLeftSeparation.current_eq] at left
  have right := squareParameterRightSeparation.separation
  rw [squareParameterRightSeparation.current_eq] at right
  apply RootLocation.Attempt.locationOfRealSeparations
    (squareParameterAttempt 0 (squareParameterSeparationStage + 1)) ⟨1, by decide⟩
    squareParameterLeftSeparation.index squareParameterRightSeparation.index left right
    (scale := RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack)
  · change squareParameterSeparationStage < 0 + (squareParameterSeparationStage + 1)
    rw [Nat.zero_add]
    exact Nat.lt_succ_self squareParameterSeparationStage
  · exact RootContinuation.CoherentRoot.residualScale_nonneg squarePolynomial ambient squareParameterTrack
  · exact squareParameter_projection_bound
  · exact squareParameter_sample_bounds squareParameterSeparationStage

example : (squareParameterAttempt 0 (squareParameterSeparationStage + 1)).location.isSome = true := by
  rw [squareParameterSeparatedLocation.property]
  rfl

/-- Compare the two determinants at the exact location returned by the paid request. -/
private def squareParameterSeparatedComparison (z : Canonical) :=
  let location := squareParameterSeparatedLocation.val
  let slice := Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients location.piece) z
  slice.pencil_agrees_at location

example (z : Canonical) :
    let location := squareParameterSeparatedLocation.val
    Equivalence.NamedEquivalent
      ((Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients location.piece) z).coherent
        squareParameter.value).name
      (Characteristic.pencilDeterminant location.piece z squareParameter.value
        location.source location.agreement).channel.name :=
  squareParameterSeparatedComparison z

example : (squareParameterAttempt 0 0).spent = 0 := rfl

example : (squareParameterAttempt 0 0).location = none := rfl

example : ((findBoxPiece [nondiagonalFirst, nondiagonalSecond] ambient).map
    fun selected => selected.val.val) = none := by decide +kernel

/-- Shared Hermitian inertia test fixture `squareParameter_initial_box`. -/
public theorem squareParameter_initial_box : (squareParameter.stateAt 0).box = ambient := by
  rw [squareParameter.stateAt_eq]
  change squareInitial.box = ambient
  exact TestPurelib.RootIsolation.Power.squareInitial_box

/-- The existing irrational track supplies its own checked quadratic region. -/
private def squareParameterQuadraticRegion :=
  squareParameter.quadraticRegion 2 0 rfl
    (by rw [squareParameter_initial_box]; decide +kernel)
    (by rw [squareParameter_initial_box]; decide +kernel)

/-- Construct the real source from the same track's residual and cached box. -/
private def squareParameterQuadraticSource : RootLocation.RealSource squareParameter :=
  RootLocation.RealSource.ofQuadraticRegion squareParameter squareParameterQuadraticRegion

example (index : Nat) : (squareParameterQuadraticSource.source.sample index).re =
    (squareParameter.approximation.sample index).re :=
  squareParameterQuadraticSource.sameReal index

/-- The original second piece as a one-piece checked chain. -/
@[expose] public def secondOnlyChain : Chain [nondiagonalSecond] :=
  .single (by decide) (by change CoefficientHermitian nondiagonalFirst; exact nondiagonalFirstHermitian)

/-- A zero-budget classification retains the original square-root track and checked piece. -/
private def squareRootRealSource : RootLocation.RealSource squareParameter :=
  squareParameterQuadraticSource

/-- The same classification retains the actual zero-budget interior attempt. -/
private def squareRootUnresolvedClassification :=
  RootLocation.classify squareParameter (powerInput ⟨2, by decide⟩ (by decide)).toPositive
    secondOnlyChain (some squareRootRealSource) 0 0

example : (squareRootUnresolvedClassification.1.interior.map fun scan => scan.attempt.spent) = some 0 := rfl

private theorem squareRoot_first_none : squareRootUnresolvedClassification.1.endpoints.first.scalar? = none := by
  change (PointComparison.prepare squareParameter (powerInput ⟨2, by decide⟩ (by decide)).toPositive
    ⟨nondiagonalSecond.start, 0⟩ 0).scalar? = none
  unfold PointComparison.prepare
  rw [dite_eq_right (by decide +kernel)]
  rfl

private theorem squareRoot_last_none : squareRootUnresolvedClassification.1.endpoints.last.scalar? = none := by
  change (PointComparison.prepare squareParameter (powerInput ⟨2, by decide⟩ (by decide)).toPositive
    ⟨secondOnlyChain.lastPiece.stop, 0⟩ 0).scalar? = none
  unfold PointComparison.prepare
  rw [dite_eq_right (by decide +kernel)]
  rfl

private theorem squareRoot_domain_unresolved :
    squareRootUnresolvedClassification.1.domain.IsUnresolved := by
  have notBefore : ¬ (squareParameter.stateAt 0).box.xUpper < nondiagonalSecond.start := by
    rw [squareParameter_initial_box]
    decide +kernel
  have notAfter : ¬ secondOnlyChain.lastPiece.stop < (squareParameter.stateAt 0).box.xLower := by
    rw [squareParameter_initial_box]
    decide +kernel
  change (RootLocation.checkDomain squareParameter secondOnlyChain 0).IsUnresolved
  dsimp only [RootLocation.checkDomain]
  rw [dite_eq_right notBefore, dite_eq_right notAfter]
  exact True.intro

example : match squareRootUnresolvedClassification.2 with | .unresolved _ _ _ _ _ _ _ => True | _ => False := by
  have above : ¬ 0 < squareRootUnresolvedClassification.1.domain.current.box.yLower := by
    rw [RootLocation.DomainCheck.current_eq, squareParameter_initial_box]
    decide +kernel
  have below : ¬ squareRootUnresolvedClassification.1.domain.current.box.yUpper < 0 := by
    rw [RootLocation.DomainCheck.current_eq, squareParameter_initial_box]
    decide +kernel
  have result := RootLocation.ClassificationCache.classify_unresolved
    (root := squareParameter) (input := (powerInput ⟨2, by decide⟩ (by decide)).toPositive)
    (chain := secondOnlyChain) (source := some squareRootRealSource) (start := 0) (budget := 0)
    squareRootUnresolvedClassification.1 above below squareRoot_first_none squareRoot_last_none rfl
    squareRoot_domain_unresolved rfl
  change squareRootUnresolvedClassification.2 = _ at result
  rw [result]
  exact True.intro

/-- A checked domain strictly to the right of the retained square-root box. -/
private def rightDomainPiece : RawPiece 0 := { emptyPiece with start := 2, stop := 3 }

/-- A checked domain strictly to the left of the retained square-root box. -/
private def leftDomainPiece : RawPiece 0 := { emptyPiece with start := -1, stop := 0 }

private def rightDomainChain : Chain [rightDomainPiece] :=
  .single (by decide +kernel) (fun row => Fin.elim0 row)

private def leftDomainChain : Chain [leftDomainPiece] :=
  .single (by decide +kernel) (fun row => Fin.elim0 row)

example : (match RootLocation.checkDomain squareParameter rightDomainChain 0 with
    | .before _ _ _ => true | _ => false) = true := by
  have before : (squareParameter.stateAt 0).box.xUpper < rightDomainPiece.start := by
    rw [squareParameter_initial_box]
    decide +kernel
  dsimp only [RootLocation.checkDomain]
  rw [dite_eq_left before]

example : (match RootLocation.checkDomain squareParameter leftDomainChain 0 with
    | .after _ _ _ => true | _ => false) = true := by
  have notBefore : ¬ (squareParameter.stateAt 0).box.xUpper < leftDomainPiece.start := by
    rw [squareParameter_initial_box]
    decide +kernel
  have after : leftDomainChain.lastPiece.stop < (squareParameter.stateAt 0).box.xLower := by
    rw [squareParameter_initial_box]
    decide +kernel
  dsimp only [RootLocation.checkDomain]
  rw [dite_eq_right notBefore, dite_eq_left after]

example : (match RootLocation.checkDomain squareParameter nondiagonalChain 0 with
    | .unresolved _ _ _ _ => true | _ => false) = true := by
  have notBefore : ¬ (squareParameter.stateAt 0).box.xUpper < nondiagonalFirst.start := by
    rw [squareParameter_initial_box]
    decide +kernel
  have notAfter : ¬ nondiagonalChain.lastPiece.stop < (squareParameter.stateAt 0).box.xLower := by
    rw [squareParameter_initial_box]
    decide +kernel
  dsimp only [RootLocation.checkDomain]
  rw [dite_eq_right notBefore, dite_eq_right notAfter]

example (later : Nat) :
    match RootLocation.checkDomain squareParameter rightDomainChain 0 with
    | .before _ _ _ => (squareParameter.approximation.sample later).re < rightDomainPiece.start
    | _ => True := by
  cases RootLocation.checkDomain squareParameter rightDomainChain 0 with
  | before current same separated =>
    exact RootLocation.DomainCheck.before_sample same separated later (Nat.zero_le later)
  | after => trivial
  | unresolved => trivial

example (later : Nat) :
    match RootLocation.checkDomain squareParameter leftDomainChain 0 with
    | .after _ _ _ => leftDomainChain.lastPiece.stop <
        (squareParameter.approximation.sample later).re
    | _ => True := by
  cases RootLocation.checkDomain squareParameter leftDomainChain 0 with
  | before => trivial
  | after current same separated =>
    exact RootLocation.DomainCheck.after_sample same separated later (Nat.zero_le later)
  | unresolved => trivial

private theorem squareParameter_initial_unresolved :
    findBoxPiece [nondiagonalFirst, nondiagonalSecond] (squareParameter.stateAt 0).box = none := by
  rw [squareParameter_initial_box]
  decide +kernel

example : (squareParameterAttempt 0 1).location = none := by
  cases result : squareParameterAttempt 0 1 with
  | found current currentEq index fit selected location locationEq =>
      have impossible := squareParameter_initial_unresolved.symm.trans selected
      cases impossible
  | next current currentEq unresolved rest =>
      cases rest
      rfl

example : (squareParameterAttempt 0 1).spent = 1 := by
  cases result : squareParameterAttempt 0 1 with
  | found current currentEq index fit selected location locationEq => rfl
  | next current currentEq unresolved rest =>
      cases rest
      rfl

private def secondInteriorBox : RootContinuation.CoherentRoot.Box :=
  ⟨5 / 4, 3 / 2, -1 / 16, 1 / 16, by decide +kernel, by decide +kernel⟩

example : ((findBoxPiece [nondiagonalFirst, nondiagonalSecond] secondInteriorBox).map
    fun selected => selected.val.val) = some 1 := by decide +kernel

example (budget : Nat) : (squareParameterAttempt 0 budget).spent ≤ budget :=
  (squareParameterAttempt 0 budget).spent_le

/-- Consume any location actually returned by the bounded square-root scan. -/
private def squareParameterAttemptComparison (z : Canonical) (budget : Nat) :
    Option ((location : RootLocation [nondiagonalFirst, nondiagonalSecond] squareParameter) ×
      Equivalence.NamedEquivalent
        ((Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients location.piece) z).coherent
          squareParameter.value).name
        (Characteristic.pencilDeterminant location.piece z squareParameter.value
          location.source location.agreement).channel.name) :=
  match (squareParameterAttempt 0 budget).location with
  | none => none
  | some location =>
      let slice := Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients location.piece) z
      some ⟨location, slice.pencil_agrees_at location⟩

example (z : Canonical) : squareParameterAttemptComparison z 0 = none := rfl

/-- The residual scale determines a stage where the original root sample has residual below one half. -/
private def squareParameterFitStage : Nat :=
  Rational.Geometric.Search.firstQuarterBelow
    (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack) 0 (1 / 2)

/-- A small original residual puts the cached box strictly right of the piece endpoint. -/
private theorem squareParameter_fit_lower_of_residual (stage : Nat)
    (small : normSq (squarePolynomial.eval (squareParameter.approximation.sample stage)) < (1 / 2 : Rational)) :
    nondiagonalSecond.start < (squareParameter.stateAt stage).box.xLower := by
  let z := squareParameter.approximation.sample stage
  have inside := squareParameter.sample_inside stage
  have atLeast : (1 : Rational) ≤ z.re := inside.1
  have realEq : z.re = (squareParameter.stateAt stage).box.xLower := by
    change (squareParameter.approximation.sample stage).re = _
    rw [squareParameter.sample_stateAt]
    rfl
  have greater : (1 : Rational) < z.re := by
    apply lt_of_not_ge_direct
    intro atMost
    have eqOne : z.re = 1 :=
      Purelib.Data.Rat.Fraction.Order.Basic.le_antisymm z.re 1 atMost atLeast
    have imaginaryNonnegative := sq_nonneg_direct z.im
    have oneLe : (1 : Rational) ≤ 1 + z.im ^ 2 := by
      have sum := add_le_add_direct (by decide : (1 : Rational) ≤ 1) imaginaryNonnegative
      calc
        _ = 1 + 0 := by ring1
        _ ≤ _ := sum
    have squared : (1 : Rational) ≤ (1 + z.im ^ 2) ^ 2 := by
      simpa only [one_pow] using pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) oneLe 2
    have otherNonnegative := sq_nonneg_direct (z.re * z.im + z.im * z.re)
    have bound : (1 : Rational) ≤ (1 + z.im ^ 2) ^ 2 +
        (z.re * z.im + z.im * z.re) ^ 2 := by
      have sum := add_le_add_direct squared otherNonnegative
      calc
        _ = 1 + 0 := by ring1
        _ ≤ _ := sum
    have evaluated : normSq (squarePolynomial.eval z) = (1 + z.im ^ 2) ^ 2 +
        (z.re * z.im + z.im * z.re) ^ 2 := by
      change normSq ((Power.Gaussian.rootPolynomial 2 ⟨2, by decide⟩).eval z) = _
      rw [Power.Gaussian.rootPolynomial_eval, pow_two]
      change (z.re * z.re - z.im * z.im - 2) ^ 2 +
        (z.re * z.im + z.im * z.re - 0) ^ 2 = _
      rw [eqOne]
      ring1
    rw [← evaluated] at bound
    have impossible : (1 : Rational) < 1 := bound.trans_lt (small.trans (by decide))
    exact (lt_irrefl 1) impossible
  change (1 : Rational) < (squareParameter.stateAt stage).box.xLower
  rw [← realEq]
  exact greater

/-- The coefficient-derived stage supplies the same original residual bound. -/
private theorem squareParameter_fit_residual :
    normSq (squarePolynomial.eval (squareParameter.approximation.sample squareParameterFitStage)) <
      (1 / 2 : Rational) := by
  have smallRadius := Rational.Geometric.Search.firstQuarterBelow_accurate
    (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack)
    (RootContinuation.CoherentRoot.residualScale_nonneg squarePolynomial ambient squareParameterTrack)
    0 (1 / 2) (by decide)
  have residual := squareParameter.residual squareParameterFitStage
  rw [← squareParameter.approximation_eq] at residual
  exact residual.trans_lt smallRadius

/-- The same cached box remains inside the original ambient box. -/
public theorem squareParameter_fit_upper (stage : Nat) :
    (squareParameter.stateAt stage).box.xUpper < nondiagonalSecond.stop := by
  have nested := (RootContinuation.CoherentRoot.state squareParameterTrack stage).refinesAmbient
  rw [← squareParameter.stateAt_eq stage] at nested
  change (squareParameter.stateAt stage).box.xUpper < (2 : Rational)
  exact nested.2.1.trans_lt (by decide)

/-- A fitting original cached box supplies the actual location used by the comparison. -/
private def squareParameterComparisonOfFit (z : Canonical) (stage budget : Nat)
    (within : stage < budget)
    (lower : nondiagonalSecond.start < (squareParameter.stateAt stage).box.xLower)
    (upper : (squareParameter.stateAt stage).box.xUpper < nondiagonalSecond.stop) :
    (location : RootLocation [nondiagonalFirst, nondiagonalSecond] squareParameter) ×
      PLift ((squareParameterAttempt 0 budget).location = some location) ×
      Equivalence.NamedEquivalent
        ((Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients location.piece) z).coherent
          squareParameter.value).name
        (Characteristic.pencilDeterminant location.piece z squareParameter.value
          location.source location.agreement).channel.name :=
  let result := (squareParameterAttempt 0 budget).locationOfFit stage (Nat.zero_le stage)
    (by simpa using within) ⟨1, by decide⟩ lower upper
  let location := result.val
  let slice := Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients location.piece) z
  ⟨location, ⟨result.property⟩, slice.pencil_agrees_at location⟩

/-- The residual-derived request consumes the actual successful bounded attempt. -/
private def squareParameterFittingComparison (z : Canonical) (stage : Nat)
    (small : normSq (squarePolynomial.eval (squareParameter.approximation.sample stage)) < (1 / 2 : Rational)) :=
  squareParameterComparisonOfFit z stage (Nat.succ stage)
    (Nat.lt_succ_self _) (squareParameter_fit_lower_of_residual stage small) (squareParameter_fit_upper stage)

/-- Every residual-paid stage yields success of the actual bounded attempt. -/
private theorem squareParameter_attempt_succeeds (stage : Nat)
    (small : normSq (squarePolynomial.eval (squareParameter.approximation.sample stage)) < (1 / 2 : Rational)) :
    (squareParameterAttempt 0 (Nat.succ stage)).location.isSome = true :=
  (squareParameterAttempt 0 (Nat.succ stage)).location_isSome_of_fit
    stage (Nat.zero_le _) (by rw [Nat.zero_add]; exact Nat.lt_succ_self stage)
    ⟨1, by decide⟩ (squareParameter_fit_lower_of_residual stage small) (squareParameter_fit_upper stage)

example : (squareParameterAttempt 0 (Nat.succ squareParameterFitStage)).location.isSome = true :=
  squareParameter_attempt_succeeds squareParameterFitStage squareParameter_fit_residual

/-- The computed stage is used in the same-root determinant comparison. -/
private def squareParameterComputedComparison (z : Canonical) :=
  squareParameterFittingComparison z squareParameterFitStage squareParameter_fit_residual

example (point : Canonical) :
    Equivalence.NamedEquivalent squareParameter.value.name squareParameterReal.toApproximation.toNamed ×
      PLift (Equivalence.NamedEquivalent squareParameter.value.name (CoherentNamed.Coherence.exact point).name →
        False) :=
  ⟨squareParameter_real_agrees, ⟨squareParameter_not_exact point⟩⟩

example (row column : Fin 2) :
    Equivalence.NamedEquivalent (nondiagonalSecond.coherentEntry squareParameter.value row column).name
      (nondiagonalSecond.coherentEntry (CoherentNamed.ofApproximation squareParameterReal.toApproximation)
        row column).name :=
  nondiagonalSecond.coherentEntry_respects _ _ squareParameter_real_agrees row column

example (cache : Characteristic.CoefficientCache nondiagonalSecond) (index : Fin cache.table.coeffs.length) :
    Equivalence.NamedEquivalent (Characteristic.coherentCoefficient cache squareParameter.value index).name
      (Characteristic.coherentCoefficient cache (CoherentNamed.ofApproximation squareParameterReal.toApproximation)
        index).name :=
  Characteristic.coherentCoefficient_respects cache _ _ squareParameter_real_agrees index

example (z : Canonical) :
    let cache := Characteristic.prepareCoefficients nondiagonalSecond
    let slice := Characteristic.prepareSpectralSlice cache z
    Equivalence.NamedEquivalent (slice.coherent squareParameter.value).name
      (slice.coherent (CoherentNamed.ofApproximation squareParameterReal.toApproximation)).name :=
  let cache := Characteristic.prepareCoefficients nondiagonalSecond
  let slice := Characteristic.prepareSpectralSlice cache z
  slice.coherent_respects _ _ squareParameter_real_agrees

example (z : Canonical) (index : Nat) :
    let cache := Characteristic.prepareCoefficients nondiagonalSecond
    let slice := Characteristic.prepareSpectralSlice cache z
    Equivalence.NamedEquivalent (slice.coherent squareParameter.value).name
        (Purelib.Polynomial.Approximation.Evaluation.evaluate slice.coefficients
          squareParameterReal).toApproximation.toNamed ×
      PLift ((Purelib.Polynomial.Approximation.Evaluation.evaluate slice.coefficients
          squareParameterReal).sample index =
        scalarDeterminant 2 (matrixOfFn fun row column =>
          (if row = column then z else 0) -
            (nondiagonalSecond.entries row column).eval (squareParameterReal.sample index))) := by
  let slice := Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients nondiagonalSecond) z
  exact ⟨slice.coherent_agrees squareParameter.value squareParameterReal squareParameter_real_agrees,
    ⟨slice.sample_eq_pencil squareParameterReal index⟩⟩

example (z : Canonical) :
    let cache := Characteristic.prepareCoefficients nondiagonalSecond
    let slice := Characteristic.prepareSpectralSlice cache z
    Equivalence.NamedEquivalent (slice.coherent squareParameter.value).name
      (Characteristic.pencilDeterminant nondiagonalSecond z squareParameter.value squareParameterReal
        squareParameter_real_agrees).channel.name :=
  let slice := Characteristic.prepareSpectralSlice (Characteristic.prepareCoefficients nondiagonalSecond) z
  slice.pencil_agrees squareParameter.value squareParameterReal squareParameter_real_agrees

example (z : Canonical) :
    let cache := Characteristic.prepareCoefficients squareParameterLocation.piece
    let slice := Characteristic.prepareSpectralSlice cache z
    Equivalence.NamedEquivalent (slice.coherent squareParameter.value).name
      (Characteristic.pencilDeterminant squareParameterLocation.piece z squareParameter.value
        squareParameterLocation.source squareParameterLocation.agreement).channel.name :=
  let slice := Characteristic.prepareSpectralSlice
    (Characteristic.prepareCoefficients squareParameterLocation.piece) z
  slice.pencil_agrees_at squareParameterLocation

example (z : Canonical) (t : Rational) :
    let cache := Characteristic.prepareCoefficients nondiagonalSecond
    let slice := Characteristic.prepareSpectralSlice cache z
    Equivalence.NamedEquivalent (slice.coherent (CoherentNamed.Coherence.exact ⟨t, 0⟩)).name
      (Name.Basic.Named.exact (scalarDeterminant 2
        (matrixOfFn fun row column =>
          (if row = column then z else 0) - nondiagonalSecond.eval t row column))) :=
  let cache := Characteristic.prepareCoefficients nondiagonalSecond
  let slice := Characteristic.prepareSpectralSlice cache z
  slice.coherent_exact t

example (row column : Fin 2) :
    Equivalence.NamedEquivalent (nondiagonalFirst.coherentEntry squareParameter.value row column).name
      (nondiagonalFirst.coherentEntry
        (CoherentNamed.ofApproximation squareParameter.approximation) row column).name := by
  apply nondiagonalFirst.coherentEntry_respects
  rw [squareParameter.value_approximation]
  exact Equivalence.NamedEquivalent.refl _

example (index : Fin (Characteristic.polynomial nondiagonalFirst.entries).coeffs.length) :
    let cache := Characteristic.prepareCoefficients nondiagonalFirst
    Equivalence.NamedEquivalent (Characteristic.coherentCoefficient cache squareParameter.value index).name
      (Characteristic.coherentCoefficient cache
        (CoherentNamed.ofApproximation squareParameter.approximation) index).name := by
  apply Characteristic.coherentCoefficient_respects
  rw [squareParameter.value_approximation]
  exact Equivalence.NamedEquivalent.refl _

example (t : Rational) (row column : Fin 2) :
    Equivalence.NamedEquivalent
      (nondiagonalFirst.coherentEntry (CoherentNamed.Coherence.exact ⟨t, 0⟩) row column).name
      (Name.Basic.Named.exact (nondiagonalFirst.eval t row column)) :=
  nondiagonalFirst.coherentEntry_exact t row column

example (cache : Characteristic.CoefficientCache nondiagonalFirst) (t : Rational)
    (index : Fin cache.table.coeffs.length) :
    Equivalence.NamedEquivalent
      (Characteristic.coherentCoefficient cache
        (CoherentNamed.Coherence.exact (⟨t, 0⟩ : Canonical)) index).name
      (Name.Basic.Named.exact ((Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical)
        cache.table).coeffs.get (@Characteristic.specializationIndex 2 nondiagonalFirst cache t index))) :=
  @Characteristic.coherentCoefficient_exact 2 nondiagonalFirst cache t index

example : (Characteristic.prepareCoefficients nondiagonalFirst).table =
    Characteristic.polynomial nondiagonalFirst.entries :=
  (Characteristic.prepareCoefficients nondiagonalFirst).table_eq

/-- The exact indexed-owner locator retains both original join incidences. -/
example : (match nondiagonalChain.locateExactRoot exactJoinRoot with
    | .inside _ _ joins _ => joins.location.map fun location =>
        (location.leftIndex.val, location.rightIndex.val)
    | _ => none) = some (0, 1) := by decide +kernel

/-- An exact root before the checked domain is excluded by its original coordinate. -/
example : (match rightDomainChain.locateExactRoot exactJoinRoot with
    | .before _ _ => true
    | _ => false) = true := by decide +kernel

/-- The inventory runs the original isolator on the actual linear polynomial. -/
example : (match (RootIsolationInventory.prepare exactJoinPolynomial).result with
    | .positive _ _ _ _ => true
    | _ => false) = true := by decide +kernel

/-- Every original factor and degree index has a same-cache position attempt. -/
example {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (index : Characteristic.RootIndex factors) :
    Nonempty (FactorRootCaches.Position (roots.get index.factor) index.factorRoot nondiagonalChain 0 0) :=
  ⟨roots.positionAt index nondiagonalChain 0 0⟩

end TestPurelib.LinearAlgebra.Matrix.HermitianInertia
