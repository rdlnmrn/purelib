module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Reference
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # A shared reciprocal tolerance for the original sheets of a retained leaf -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive
  (leafTolerance leafTolerance_positive)

variable {depth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells depth} {coordinates : Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling} {current start : Nat}
  {coefficients : GaussianVector curve.differentialDimension}

namespace LeafModels

/-- Actual complete-row payments at every original physical sheet of one retained leaf. -/
@[expose] public def ProbeBounds (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count) : Type 1 :=
  DependentVector fun sheet : Fin degree.value =>
    let first := ((models.get cell).get row).get sheet
    rows.PrimitivePayment first.2.val.aligned.domain.2.val first.2.val.region.bound

/-- The original row payments for this leaf and one tolerance that fits every sheet's local request.

The common tolerance also pays the center's squared coefficient error
against each of the stored original row multipliers.
-/
@[expose] public def ProbePayments (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count) (epsilon : Rational) : Type 1 :=
  (bounds : ProbeBounds rows models cell row) ×
  {tolerance : Rational // 0 < tolerance ∧
    ∀ sheet : Fin degree.value,
      tolerance ≤ leafTolerance (epsilon ^ 2 / 2) (bounds.get sheet).2.2.val ∧
      (bounds.get sheet).2.2.val * tolerance ≤ epsilon ^ 2 / 2}

/-- The finite slope sum pays every original local tolerance and weighted center budget. -/
private def prepareCommonTolerance {count : Nat} (slope : Fin count → Rational)
    (nonnegative : ∀ index, 0 ≤ slope index) (epsilon : Rational) (epsilonPositive : 0 < epsilon) :
    {tolerance : Rational // 0 < tolerance ∧
      ∀ index : Fin count,
        tolerance ≤ leafTolerance (epsilon ^ 2 / 2) (slope index) ∧
        slope index * tolerance ≤ epsilon ^ 2 / 2} := by
  let common := sumFin slope
  let target := epsilon ^ 2 / 2
  let tolerance := leafTolerance target common
  have commonNonnegative := weight_sum_nonnegative slope nonnegative
  have targetPositive : 0 < target := Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have tolerancePositive : 0 < tolerance := leafTolerance_positive targetPositive commonNonnegative
  have quarter : (0 : Rational) < 4 := by decide
  have quarterNonnegative := (Field.div_pos_direct targetPositive quarter).le
  have denominatorPositive : 0 < 1 + common :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) commonNonnegative
  have commonLe : common ≤ 1 + common :=
    (show common = 0 + common by ring1).trans_le (Arithmetic.add_le_add_right_direct (by decide) common)
  have weighted : common * tolerance ≤ target / 4 :=
    (Rat.Fraction.Field.mul_comm _ _).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct commonLe tolerancePositive.le).trans_eq
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'))
  have quarterLe : target / 4 ≤ target :=
    (Field.div_le_iff_pos quarter).mpr ((Rat.Fraction.Field.mul_one_direct _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 4) targetPositive.le))
  refine ⟨tolerance, tolerancePositive, fun sheet => ?_⟩
  have slopeLe := weight_le_sum slope nonnegative sheet
  have localPositive : 0 < 1 + slope sheet :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (nonnegative sheet)
  exact ⟨Field.div_le_div_of_nonneg_left_direct quarterNonnegative localPositive
      (Arithmetic.add_le_add_direct (Basic.le_refl _) slopeLe),
    (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeLe tolerancePositive.le).trans (weighted.trans quarterLe)⟩

set_option cleanup.letToHave false in
/-- Prepare the actual row payments once and pay one tighter common tolerance before selecting a sheet.

The original aligned boxes and their actual clearances determine all
retained row multipliers. Their nonnegative finite sum pays the common
tolerance, so both the coarse and the finer bank can be prepared before
the positive probe is chosen.
-/
public def prepareProbePayments (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (cell : Fin faces.regulars.length)
    (row : Fin (coordinates.get cell).count) (epsilon : Rational) (epsilonPositive : 0 < epsilon) :
    models.ProbePayments rows cell row epsilon := by
  let bounds : ProbeBounds rows models cell row :=
    ((models.get cell).get row).mapValues
      (target := fun _ entry => rows.PrimitivePayment entry.2.val.aligned.domain.2.val entry.2.val.region.bound)
      (fun _ entry => rows.preparePrimitivePayment entry.2.val.aligned.domain.2.val entry.2.val.region.bound
        entry.2.val.region.positive)
  let slope (sheet : Fin degree.value) := (bounds.get sheet).2.2.val
  have nonnegative (sheet : Fin degree.value) : 0 ≤ slope sheet := (bounds.get sheet).2.2.property.2
  exact ⟨bounds, prepareCommonTolerance slope nonnegative epsilon epsilonPositive⟩

end LeafModels
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
