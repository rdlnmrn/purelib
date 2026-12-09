module

public import Purelib.Curves.Superelliptic.Differentials.Combination
import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Interpolation
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.RootIsolation.Power.MeshCoords.Value
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Norm.Perturbation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field

/-! # Independence at the original ordinary coefficient probes -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Approximation.Gaussian
open Geometric (GeometricApproximation)
open Name.Basic (Named)
open Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data
open Purelib.Data.Fin
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_pos)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian
open Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates (ProbeQueries)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {baseAmbient : Box}
  {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {coefficients : GaussianVector curve.differentialDimension}

/-- Every coefficient vanishes if the actual cleared coefficient programs agree with zero at the saved probes.

The same exact affine probe enters each saved polynomial. Every sheet
input is the original query's geometric program. A finite maximum of
the paid comparison indices yields arbitrarily small readings at one
stage, where the uniform interpolation lower bounds the coefficient row.
-/
public theorem RowPolynomials.coefficients_eq_zero_of_ordinaryProbes
    (rows : curve.RowPolynomials coefficients)
    (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates)
    (zero : ∀ (probe : Fin curve.differentialDimension) (sheet : Fin (degree.value - 1)),
      let query := queries.get probe (Fin.castLE (Nat.sub_le _ _) sheet)
      let polynomial := curve.clearedPolynomial coefficients rows (query.input.sample 0)
      NamedEquivalent
        (Evaluation.Horner.polynomialEval polynomial
          (CoherentNamed.ofApproximation query.geometric.toApproximation)).name
        (Named.exact 0))
    (index : Fin curve.differentialDimension) : coefficients index = 0 := by
  by_cases vanishes : coefficients index = 0
  · exact vanishes
  · let m := curve.differentialDimension
    let count := Family.total m (fun _ => degree.value - 1)
    let width : Rational := (count : Rational)
    let lower := ordinaryProbeInterpolationLower mesh coordinates bounds * Norm.vector coefficients
    have lowerPositive : 0 < lower :=
      mul_pos_direct (ordinaryProbeInterpolationLower_pos bounds)
        ((normSq_pos vanishes).trans_le (Norm.coordinate_le_vector coefficients index))
    have widthNonnegative : 0 ≤ width := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
    have denominatorPositive : 0 < width + 1 :=
      add_pos_of_nonneg_of_pos_direct widthNonnegative (by decide)
    let target := lower / (width + 1)
    have positive : 0 < target := Rat.Fraction.Order.Field.div_pos_direct lowerPositive denominatorPositive
    have spend : width * target < lower := by
      have widthStrict : width < width + 1 :=
        (_root_.add_zero width).symm.trans_lt
          (add_lt_add_left_direct (by decide : (0 : Rational) < 1) width)
      calc
        width * target < (width + 1) * target := mul_lt_mul_of_pos_right_direct widthStrict positive
        _ = target * (width + 1) := mul_comm _ _
        _ = lower := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
    let output := fun position : Fin count =>
      let decoded := Family.decode m (fun _ => degree.value - 1) position
      let query := queries.get decoded.1 (Fin.castLE (Nat.sub_le _ _) decoded.2)
      Evaluation.Geometric.polynomialEval
        (curve.clearedPolynomial coefficients rows (query.input.sample 0)) query.geometric
    have agreement (position : Fin count) :
        Equivalence.Equivalent (output position).toApproximation
          (GeometricApproximation.exact 0).toApproximation := by
      let decoded := Family.decode m (fun _ => degree.value - 1) position
      let query := queries.get decoded.1 (Fin.castLE (Nat.sub_le _ _) decoded.2)
      let polynomial := curve.clearedPolynomial coefficients rows (query.input.sample 0)
      have original := Evaluation.Geometric.polynomialEval_equivalent polynomial
        (CoherentNamed.ofApproximation query.geometric.toApproximation) query.geometric
        (NamedEquivalent.refl _)
      exact GeometricApproximation.equivalent_of_named (output position) (GeometricApproximation.exact 0)
        (original.symm.trans ((zero decoded.1 decoded.2).trans (Evaluation.Geometric.exact_equivalent 0)))
    let comparisons := DependentVector.ofFn fun position : Fin count =>
      (agreement position).compare 0 0 target positive
    let weight := fun (position : Fin count)
        (payment : Equivalence.Comparison (output position).toApproximation
          (GeometricApproximation.exact 0).toApproximation 0 0 target) => payment.leftIndex
    let stage := comparisons.maximum weight
    let readings := (ordinaryProbeMatrix queries stage).apply coefficients
    have entry (position : Fin count) : normSq (readings position) ≤ target := by
      let decoded := Family.decode m (fun _ => degree.value - 1) position
      let sheet := Fin.castLE (Nat.sub_le _ _) decoded.2
      let query := queries.get decoded.1 sheet
      have inputRead : query.input.sample stage = query.input.sample 0 :=
        (queries.input_sample decoded.1 sheet stage).trans (queries.input_sample decoded.1 sheet 0).symm
      have exactRow := rows.ordinaryProbeMatrix_apply queries stage decoded.1 decoded.2
      dsimp only at exactRow
      rw [Family.encode_decode] at exactRow
      change readings position =
        (curve.clearedPolynomial coefficients rows (query.input.sample stage)).eval
          (query.geometric.sample stage) at exactRow
      rw [inputRead] at exactRow
      have exactOutput : (output position).sample stage = readings position :=
        (Evaluation.Geometric.polynomialEval_sample _ _ stage).trans exactRow.symm
      let paid := comparisons.get position
      have small := paid.close (comparisons.get_le_maximum weight position) (Nat.le_refl paid.rightIndex)
      change normSq ((output position).sample stage - (0 : Canonical)) < target at small
      rw [Gaussian.Basic.sub_zero, exactOutput] at small
      exact small.le
    have upper : Norm.vector readings ≤ width * target := Norm.vector_le_of_coordinate_le readings entry
    have coercive : lower ≤ Norm.vector readings := ordinaryProbeMatrix_uniform queries bounds stage rows
    exact (lt_irrefl lower ((coercive.trans upper).trans_lt spend)).elim

/-- The actual affine coefficient names on the saved ordinary probes separate the differential rows.

One region-wide payment supplies whole-ball apartness to each original
sheet program. The original mixed coefficient is multiplied by that
same sheet's clearing power before applying the uniform probe bound.
-/
public theorem RowPolynomials.coefficients_eq_zero_of_ordinaryCoefficientProbes
    (rows : curve.RowPolynomials coefficients)
    (queries : ProbeQueries mesh coordinates curve.differentialDimension)
    (bounds : Coordinates.Evaluations.Bounds mesh coordinates)
    {current : Nat} (payment : Coordinates.QueryAt.UniformPayment clearance current)
    (zero : ∀ (probe : Fin curve.differentialDimension) (sheet : Fin (degree.value - 1)),
      let query := queries.get probe (Fin.castLE (Nat.sub_le _ _) sheet)
      let tail := payment.apartTail query query.geometric rfl
      NamedEquivalent
        (curve.coefficientCombination (fun index => Coherence.exact (coefficients index))
          (Coherence.exact (query.input.sample 0)) tail.value tail.apart).name
        (Named.exact 0))
    (index : Fin curve.differentialDimension) : coefficients index = 0 := by
  apply rows.coefficients_eq_zero_of_ordinaryProbes queries bounds _ index
  intro probe sheet
  let query := queries.get probe (Fin.castLE (Nat.sub_le _ _) sheet)
  let tail := payment.apartTail query query.geometric rfl
  let point := query.input.sample 0
  let polynomial := curve.clearedPolynomial coefficients rows point
  let original := curve.coefficientCombination (fun index => Coherence.exact (coefficients index))
    (Coherence.exact point) tail.value tail.apart
  let factor := Name.Coherent.Power.namedPower tail.value (degree.value - 1)
  let exactZero := Coherence.exact 0
  have namedZero : NamedEquivalent original.name exactZero.name := zero probe sheet
  have productZero :=
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects original exactZero factor factor
      namedZero (NamedEquivalent.refl _)).trans (Arithmetic.Mul.coherentMul_zero_left factor)
  have cleared := curve.coefficientCombination_mul_power_equivalent_polynomial coefficients rows point
    tail.value tail.apart polynomial rfl
  have retained := Evaluation.Geometric.polynomialEval_equivalent polynomial tail.value query.geometric
    tail.equivalent.symm
  have native := Evaluation.Geometric.polynomialEval_equivalent polynomial
    (CoherentNamed.ofApproximation query.geometric.toApproximation) query.geometric (NamedEquivalent.refl _)
  exact (native.trans retained.symm).trans (cleared.symm.trans productZero)

end Purelib.Curves.Superelliptic.Curve
