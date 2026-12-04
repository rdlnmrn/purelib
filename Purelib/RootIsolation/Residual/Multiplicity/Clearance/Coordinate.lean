module

public import Purelib.Polynomial.Clearance.Pair.GCD
public import Purelib.RootIsolation.Residual.Multiplicity.Clearance
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Field

/-! # Prepare real-interval clearance from the retained coordinate gcd

The finite Euclidean record remains the owner of the two coordinate
polynomials. The Gaussian embedding of its gcd has zero, constant and
positive-degree branches, with original multiplicity isolation in the
last branch.
-/

public section

namespace Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute (PositivePreprocessing preprocess)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)

variable {real imaginary : CoordinatePolynomial}

/-- The exact image of the common coordinate factor at a real point transfers a zero to both original values. -/
theorem zero_coordinates (common : Dense.GCD.BezoutResult real imaginary) (point : Fraction.Rational)
    (zero : (gaussianPolynomial common.gcd).eval (Cast.Path.ofCoordinate point) = 0) :
    real.eval point = 0 ∧ imaginary.eval point = 0 := by
  have value := (eval_gaussianPolynomial common.gcd point).symm.trans zero
  have realZero : common.gcd.eval point = 0 := congrArg Canonical.re value
  exact ⟨(common.pIdentity point).trans
    ((congrArg (fun factor => factor * common.pFactor.eval point) realZero).trans (Fraction.Field.zero_mul_direct _)),
    (common.qIdentity point).trans
      ((congrArg (fun factor => factor * common.qFactor.eval point) realZero).trans (Fraction.Field.zero_mul_direct _))⟩

/-- The normalized common factor has the same values as the original retained coordinate gcd. -/
def ofApartPreparation (common : Dense.GCD.BezoutResult real imaginary) (span : Interval.Bounds)
    (source : PositivePreprocessing (gaussianPolynomial common.gcd))
    (prepared : Preparation source.decomposition)
    (apart : (index : Fin prepared.entries.length) →
      FactorApart (prepared.factors.get index) (Box.Interval.intervalBox span)) :
    Clearance.Pair.Basic.Certificate real imaginary span :=
  let clearance := ofPreparation prepared (Box.Interval.intervalBox span) apart
  Clearance.Pair.GCD.certificateOfRegion common
    ⟨clearance.bound, clearance.positive, fun point inside =>
      (clearance.lower point inside).trans_eq
        (congrArg Norm.Basic.normSq (DensePolynomial.eval_normalize _ _))⟩

set_option genInjectivity false in
/-- The finite coefficient classification of the exact common factor on a closed interval. -/
inductive Inspection (common : Dense.GCD.BezoutResult real imaginary) (span : Interval.Bounds) where
  /-- Both original coordinate polynomials vanish at the interval's first endpoint. -/
  | zero (first : real.eval span.lower = 0 ∧ imaginary.eval span.lower = 0)
  /-- The common factor is constant and the original pair has a positive uniform floor. -/
  | constant (clearance : Clearance.Pair.Basic.Certificate real imaginary span)
  /-- Retain the multiplicity isolation of the positive-degree common factor. -/
  | positive (source : PositivePreprocessing (gaussianPolynomial common.gcd))
      (prepared : Preparation source.decomposition)

/-- Classify the actual common factor and prepare its root owners once when the degree is positive. -/
def inspect (common : Dense.GCD.BezoutResult real imaginary) (span : Interval.Bounds) : Inspection common span :=
  let embedded := gaussianPolynomial common.gcd
  match preprocess embedded with
  | .zero zero =>
    .zero (zero_coordinates common span.lower (DensePolynomial.eval_eq_zero_of_isZero zero _))
  | .constant nonzero degreeZero =>
    let leading := embedded.leadingCoeff
    let positive := Norm.Basic.normSq_pos (DensePolynomial.leadingCoeff_ne_zero nonzero)
    have constant : embedded.normalize = DensePolynomial.constant leading :=
      DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degreeZero
    have floor (point : Canonical) : Norm.Basic.normSq leading ≤ Norm.Basic.normSq (embedded.eval point) := by
      have value : embedded.eval point = leading := by
        rewrite [← DensePolynomial.eval_normalize embedded point, constant, DensePolynomial.eval_constant]
        rfl
      rewrite [value]
      exact Fraction.Order.Basic.le_refl _
    .constant (Clearance.Pair.GCD.certificateOfRegion common ⟨_, positive, fun point _ => floor point⟩)
  | .positive source =>
    .positive source (Preparation.ofDecomposition source.decomposition)

end Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate

end
