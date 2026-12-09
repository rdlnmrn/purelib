module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Payment
import Purelib.Curves.Superelliptic.Differentials.FacePrimitives
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.NeighborhoodMixed.Reciprocal
import Purelib.Data.Nat.Order

/-!
# Retained canonical observations of paid mixed primitives

The selected mixed primitive and returned comparison are stored once.
The comparison’s actual right index determines the retained canonical
observation and the scalar readbacks.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
  {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}
  {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap} {start : Nat}

open Purelib.Approximation.Gaussian.Equivalence

variable {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
  {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {spatialStart : Nat} {spatialCap : Fraction.Rational}
  {spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart spatialCap}
  {query : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
  {mixedPayment : SpatialNeighborhood.MixedPayment spatial}
  {coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment}

/-- Actual finite payments, one mixed primitive, the returned original comparison and its once-read canonical scalar. -/
@[expose] def CanonicalPrimitive (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment)
    (program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient)
    (canonicalStart : Nat) (tolerance : Fraction.Rational) (positive : 0 < tolerance) : Type :=
  (paid : CanonicalPayment retained payment bounds tolerance) ×
  (_mixed : MixedPrimitive retained paid.2.1.stage) ×
  (comparison : {saved : Comparison program.programs.output.toApproximation
    coefficient.preparation.streams.first.val.toApproximation paid.2.2.stage
      (max coefficient.tail.1 canonicalStart) (tolerance / 4) //
    saved = program.compare paid.2.2.stage canonicalStart (tolerance / 4)
      (Field.div_pos_direct positive (by decide))}) ×
    {reading : Canonical // reading = coefficient.preparation.streams.first.val.sample comparison.val.rightIndex}

/-- Construct one primitive and one original comparison, then cache its actual canonical observation once.

Both finite searches precede the original model refinement. The returned
comparison is retained as a value, and the scalar is read from its stored
rightIndex. No later reader reruns a search, comparison, model refinement
or canonical observation.
-/
def prepareCanonicalPrimitive (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment)
    (program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient)
    (canonicalStart : Nat) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive :=
  let prepared := retained.prepareCanonicalMixedPrimitive payment bounds tolerance positive
  let comparison := program.compare prepared.1.2.2.stage canonicalStart (tolerance / 4)
    (Field.div_pos_direct positive (by decide))
  let reading := coefficient.preparation.streams.first.val.sample comparison.rightIndex
  ⟨prepared.1, prepared.2, ⟨comparison, rfl⟩, ⟨reading, rfl⟩⟩

namespace CanonicalPrimitive

variable {retained : AlignedInversePreparation neighborhood start} {payment : RefinementPayment retained}
  {bounds : PrimitivePayment retained} {program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient}
  {canonicalStart : Nat} {tolerance : Fraction.Rational} {positive : 0 < tolerance}

/-- Read the same two completed finite payments. -/
@[expose] def paid
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    CanonicalPayment retained payment bounds tolerance := saved.1

/-- Read the same original finite model, polynomial and dense primitive. -/
@[expose] def mixed
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    MixedPrimitive retained saved.paid.2.1.stage := saved.2.1

/-- Read the actual original returned comparison without running its request again. -/
@[expose] def comparison
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    Comparison program.programs.output.toApproximation coefficient.preparation.streams.first.val.toApproximation
      saved.paid.2.2.stage (max coefficient.tail.1 canonicalStart) (tolerance / 4) := saved.2.2.1.val

/-- Read the same stored canonical observation without sampling its name again. -/
@[expose] def reading
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    Canonical := saved.2.2.2.val

/-- The stored scalar is the same original sampler's reading at the actual returned right index. -/
theorem reading_eq
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    saved.reading = coefficient.preparation.streams.first.val.sample saved.comparison.rightIndex := saved.2.2.2.property

/-- The same cached primitive approaches its retained canonical observation below the requested tolerance. -/
theorem error
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive)
    (inside : retained.domain.2.val.Contains (query.input.sample 0)) :
    normSq (saved.mixed.polynomial.eval (query.input.sample 0) - saved.reading) < tolerance := by
  have bounded := retained.canonical_paid_error payment bounds tolerance positive saved.paid saved.mixed
    program inside canonicalStart
  have right := congrArg (fun comparison : Comparison program.programs.output.toApproximation
    coefficient.preparation.streams.first.val.toApproximation saved.paid.2.2.stage
      (max coefficient.tail.1 canonicalStart) (tolerance / 4) => comparison.rightIndex) saved.2.2.1.property
  have actual := saved.reading_eq.trans
    (congrArg (fun stage => coefficient.preparation.streams.first.val.sample stage) right)
  exact (congrArg (fun reading : Canonical => normSq
    (saved.mixed.polynomial.eval (query.input.sample 0) - reading)) actual).trans_lt bounded

/-- The retained canonical reading keeps the original mixed tail's positive quadrance. -/
theorem reading_lower
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    mixedPayment.lower ≤ normSq saved.reading := by
  have bounded := program.compare_lower saved.paid.2.2.stage canonicalStart (tolerance / 4)
    (Field.div_pos_direct positive (by decide))
  have right := congrArg (fun comparison : Comparison program.programs.output.toApproximation
    coefficient.preparation.streams.first.val.toApproximation saved.paid.2.2.stage
      (max coefficient.tail.1 canonicalStart) (tolerance / 4) => comparison.rightIndex) saved.2.2.1.property
  have actual := saved.reading_eq.trans
    (congrArg (fun stage => coefficient.preparation.streams.first.val.sample stage) right)
  exact bounded.trans_eq (congrArg normSq actual).symm

/-- The same retained scalar is bounded by its actual saved original canonical stream's finite center bound. -/
theorem reading_bounded
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive) :
    normSq saved.reading ≤ coefficient.preparation.streams.first.val.centerBound :=
  (congrArg normSq saved.reading_eq).trans_le
    (coefficient.preparation.streams.first.val.sample_bounded saved.comparison.rightIndex)

end CanonicalPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
