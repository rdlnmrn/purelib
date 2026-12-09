module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical
public import Purelib.Riemann.Readings.PrimitiveTriangleEnergy.Triangle
import Purelib.RootIsolation.Power.MeshCoords.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# A positive primitive triangle on the same selected physical face

The original centre query is read once from its saved sheet bank. Its
actual mixed sampler and synchronized program retain the same original
names. A finite tolerance uses that sampler's positive lower and stored
upper before its canonical observation. The same finite model and dense
primitive then supply an actual positive local triangle.

This construction does not assert globally compatible primitive values.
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
  {spatialStart start : Nat}

open Purelib.Riemann.Readings

variable {spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart cap}
  {mixedPayment : SpatialNeighborhood.MixedPayment spatial}

/-- The exact original centre-query type at the actual selected sheet and retained two simplex clocks. -/
@[expose] def CenterQueryAt (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (sampled : Sampling prepared sourcePolynomial current) : Type 1 :=
  Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ (1 / 2)
    (Affine.Triangle.Interior.clock prepared.evaluation.parameter) (by decide)
    (let unit := Affine.Triangle.Interior.clock_bounds
      ⟨prepared.evaluation.parameter_bounds.1, prepared.evaluation.parameter_bounds.2.le⟩
     ⟨unit.1.le, unit.2.le⟩)

/-- Retain the same canonical sampler's finite upper and a positive unit-capped energy tolerance. -/
@[expose] def EnergyPayment {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
    (coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment) : Type :=
  (upper : {U : Fraction.Rational // U = coefficient.preparation.streams.first.val.centerBound ∧ 0 ≤ U}) ×
    {epsilon : Fraction.Rational // epsilon = min 1 (mixedPayment.lower / (8 * (2 * upper.val + 3))) ∧
      0 < epsilon ∧ epsilon ≤ 1}

/-- Choose the original energy tolerance before any new canonical observation or primitive refinement. -/
def prepareEnergyPayment {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
    (coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment) : EnergyPayment coefficient := by
  let upper := coefficient.preparation.streams.first.val.centerBound
  let epsilon := min 1 (mixedPayment.lower / (8 * (2 * upper + 3)))
  have upperNonnegative : 0 ≤ upper := coefficient.preparation.streams.first.val.centerBound_nonneg
  have factorPositive : 0 < 2 * upper + 3 := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide) upperNonnegative) (by decide)
  have denominatorPositive : 0 < 8 * (2 * upper + 3) := Arithmetic.mul_pos_direct (by decide) factorPositive
  have epsilonPositive : 0 < epsilon := Basic.lt_min (by decide)
    (Field.div_pos_direct mixedPayment.lower_positive denominatorPositive)
  exact ⟨⟨upper, rfl, upperNonnegative⟩, ⟨epsilon, rfl, epsilonPositive, Basic.min_le_left _ _⟩⟩

/-- The same saved scalar pays the original positive energy inequality at every bounded canonical reading. -/
theorem energy_paid {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
    (coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment)
    (energy : EnergyPayment coefficient) (reading : Canonical)
    (bounded : normSq reading ≤ coefficient.preparation.streams.first.val.centerBound) :
    energy.2.val * (2 * normSq reading + 3) < mixedPayment.lower / 4 := by
  have upperBound : normSq reading ≤ energy.1.val := bounded.trans_eq energy.1.property.1.symm
  have factorPositive : 0 < 2 * energy.1.val + 3 := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide) energy.1.property.2) (by decide)
  have denominatorPositive : 0 < 8 * (2 * energy.1.val + 3) := Arithmetic.mul_pos_direct (by decide) factorPositive
  have epsilonBound : energy.2.val ≤ mixedPayment.lower / (8 * (2 * energy.1.val + 3)) :=
    energy.2.property.1.trans_le (Basic.min_le_right _ _)
  have factorBound : 2 * normSq reading + 3 ≤ 2 * energy.1.val + 3 :=
    Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upperBound (by decide : (0 : Fraction.Rational) ≤ 2)) 3
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct factorBound energy.2.property.2.1.le).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct epsilonBound factorPositive.le)
  have scalar : (mixedPayment.lower / (8 * (2 * energy.1.val + 3))) * (2 * energy.1.val + 3) =
      mixedPayment.lower / 8 := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := (8 : Fraction.Rational)) (by decide)
    calc
      _ = (mixedPayment.lower / (8 * (2 * energy.1.val + 3))) *
          (8 * (2 * energy.1.val + 3)) := by ring1
      _ = mixedPayment.lower := Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
      _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).symm
  have strict : mixedPayment.lower / 8 < mixedPayment.lower / 4 := by
    have half := Field.half_lt_self (Field.div_pos_direct mixedPayment.lower_positive
      (by decide : (0 : Fraction.Rational) < 4))
    have scalar : (mixedPayment.lower / 4) / 2 = mixedPayment.lower / 8 := by
      apply Fraction.Field.mul_right_cancel_of_ne (c := (8 : Fraction.Rational)) (by decide)
      calc
        _ = ((mixedPayment.lower / 4) / 2) * 2 * 4 := by ring1
        _ = mixedPayment.lower := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide),
          Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]
        _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).symm
    exact scalar.symm.trans_lt half
  exact (paid.trans_eq scalar).trans_lt strict

/-- The same centre query, its retained canonical program and one positive triangle of the actual finite primitive. -/
@[expose] def PreparedEnergy (spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart cap)
    (aligned : AlignedInversePreparation spatial.neighborhood start)
    (refinement : RefinementPayment aligned) (bounds : PrimitivePayment aligned)
    (mixedPayment : SpatialNeighborhood.MixedPayment spatial) (canonicalStart : Nat) : Type 1 :=
  (query : {saved : CenterQueryAt prepared sampled //
    saved = Coordinates.Evaluations.get prepared.queries sampled.physicalSheet}) ×
  (coefficient : SpatialNeighborhood.MixedAt (rows := rows) query.val mixedPayment) ×
  ((program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient) ×
    (energy : EnergyPayment coefficient) ×
    (canonical : CanonicalPrimitive aligned refinement bounds coefficient program canonicalStart
      (energy.2.val ^ 2 / 2) (Field.div_pos_direct
        (Arithmetic.pow_pos_direct energy.2.property.2.1 2) (by decide))) ×
    PrimitiveTriangleEnergy.PreparedTriangle canonical.mixed.primitive prepared.point aligned.domain.1.val
      energy.2.val canonical.reading)

set_option cleanup.letToHave false in
/-- Prepare one local positive primitive triangle from the SAME saved selected face and canonical sampler.

The original query is read once and H_x is constructed once by its
original mixed factory. All comparisons, selected indices and scalar
observations remain retained values. The same finite polynomial and
primitive feed one clipped geometric triangle and its three evaluations.
-/
def prepareEnergy (spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart cap)
    (aligned : AlignedInversePreparation spatial.neighborhood start)
    (refinement : RefinementPayment aligned) (bounds : PrimitivePayment aligned)
    (mixedPayment : SpatialNeighborhood.MixedPayment spatial) (canonicalStart : Nat)
    (polynomial_eq : sourcePolynomial = prepared.polynomial) :
    PreparedEnergy spatial aligned refinement bounds mixedPayment canonicalStart := by
  let query := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  have centerRead : query.input.sample 0 = prepared.point := prepared.input_sample sampled.physicalSheet 0
  have spatialInside : spatial.neighborhood.box.Contains (query.input.sample 0) :=
    Eq.mpr (congrArg spatial.neighborhood.box.Contains centerRead) spatial.neighborhood.square.center_inside
  let coefficient := SpatialNeighborhood.prepareMixed mesh coordinates rows prepared sourcePolynomial sampled
    query spatial mixedPayment polynomial_eq spatialInside
  let program := coefficient.prepareReciprocalProgram
  let energy := prepareEnergyPayment coefficient
  have tolerancePositive : 0 < energy.2.val ^ 2 / 2 := Field.div_pos_direct
    (Arithmetic.pow_pos_direct energy.2.property.2.1 2) (by decide)
  let canonical := aligned.prepareCanonicalPrimitive refinement bounds coefficient program canonicalStart
    (energy.2.val ^ 2 / 2) tolerancePositive
  have alignedInside : aligned.domain.2.val.Contains (query.input.sample 0) :=
    Eq.mpr (congrArg aligned.domain.2.val.Contains centerRead) aligned.domain.2.property.2.2.2.1
  have approximation : normSq (canonical.mixed.polynomial.eval prepared.point - canonical.reading) ≤
      energy.2.val ^ 2 / 2 :=
    ((congrArg (fun point : Canonical => normSq (canonical.mixed.polynomial.eval point - canonical.reading))
      centerRead).symm.trans_lt (canonical.error alignedInside)).le
  have paid := energy_paid coefficient energy canonical.reading canonical.reading_bounded
  let triangle := PrimitiveTriangleEnergy.preparePositiveTriangle canonical.mixed.primitive prepared.point
    aligned.domain.1.val aligned.domain.1.property.2 aligned.domain.2.property.1 canonical.reading
    mixedPayment.lower energy.2.val energy.2.property.2.1 energy.2.property.2.2 approximation
    canonical.reading_lower paid
  exact ⟨⟨query, rfl⟩, coefficient, program, energy, canonical, triangle⟩

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
