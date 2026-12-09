module

public import Purelib.Curves.Superelliptic.Differentials.Value
public import Purelib.Curves.Superelliptic.Charts.Branch.Map
public import Purelib.Curves.Superelliptic.Charts.Infinity.Jet
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Value
public import Purelib.Algebra.Semiring.Normalization
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Monomial differential coefficients in original finite and infinity coordinates

Branch coordinates replace the vanishing y denominator by the original
prepared curve derivative. Infinity coordinates retain division by their
actual cached unit-root value. The indexed exponent bounds give nonnegative
parameter powers in both expressions, including at their chart origins.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat} {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

/-- The nonnegative branch-parameter exponent left after clearing an indexed y denominator. -/
@[expose] def Differential.branchOrder (differential : Differential curve) : Nat :=
  sheets - 1 - differential.denominatorPower

/-- The original denominator power and branch order recover the displayed sheet-power derivative exponent. -/
theorem Differential.branchOrder_balance (differential : Differential curve) :
    differential.branchOrder + differential.denominatorPower = sheets - 1 := by
  have bound := differential.denominatorPower_bounds.2
  unfold branchOrder
  omega0

/-- The indexed monomial bound in the curve's computed primitive infinity powers. -/
theorem Differential.infinity_reduced_bound (differential : Differential curve)
    (degreePositive : 0 < curve.polynomial.natDegree) :
    curve.infinityBasePower * (differential.exponent + 1) + 1 ≤
      curve.infinityRootPower * differential.denominatorPower := by
  let divisor := curve.ramificationDivisor
  have positive : 0 < divisor := Nat.GCD.Extended.compute_gcd_positive_right sheets degreePositive
  have sheetsFactor : curve.infinityBasePower * divisor = sheets :=
    Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets
  have degreeFactor : curve.infinityRootPower * divisor = curve.polynomial.natDegree :=
    Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_degree
  have cleared : (curve.infinityBasePower * (differential.exponent + 1) + 1) * divisor ≤
      (curve.infinityRootPower * differential.denominatorPower) * divisor := by
    rw [Nat.Multiplication.right_distrib, Nat.one_mul,
      Nat.Multiplication.mul_assoc curve.infinityBasePower (differential.exponent + 1) divisor,
      Nat.mul_comm (differential.exponent + 1) divisor, ← Nat.Multiplication.mul_assoc, sheetsFactor,
      Nat.Multiplication.mul_assoc curve.infinityRootPower differential.denominatorPower divisor,
      Nat.mul_comm differential.denominatorPower divisor, ← Nat.Multiplication.mul_assoc, degreeFactor,
      Nat.mul_comm curve.polynomial.natDegree differential.denominatorPower]
    exact differential.infinity_bound
  exact Nat.le_of_mul_le_mul_right cleared positive

/-- The nonnegative infinity-parameter order of an indexed monomial in the computed primitive coordinates. -/
@[expose] def Differential.infinityOrder (differential : Differential curve) : Nat :=
  curve.infinityRootPower * differential.denominatorPower -
    (curve.infinityBasePower * (differential.exponent + 1) + 1)

/-- The retained infinity order pays exactly the primitive base-coordinate and differential powers. -/
theorem Differential.infinityOrder_balance (differential : Differential curve)
    (degreePositive : 0 < curve.polynomial.natDegree) :
    differential.infinityOrder + (curve.infinityBasePower * (differential.exponent + 1) + 1) =
      curve.infinityRootPower * differential.denominatorPower :=
  Nat.sub_add_cancel (differential.infinity_reduced_bound degreePositive)

/-- The nonnegative branch power clears the indexed original parameter denominator even at zero. -/
theorem Differential.branch_power_balance (differential : Differential curve) (point : Gaussian.Basic.Canonical) :
    point ^ differential.branchOrder * point ^ differential.denominatorPower = point ^ (sheets - 1) := by
  rw [← pow_add, differential.branchOrder_balance]

/-- The nonnegative infinity power clears the primitive coordinate factors even at the infinity origin. -/
theorem Differential.infinity_power_balance (differential : Differential curve)
    (degreePositive : 0 < curve.polynomial.natDegree) (point : Gaussian.Basic.Canonical) :
    point ^ differential.infinityOrder * point ^ (curve.infinityBasePower * (differential.exponent + 1) + 1) =
      point ^ (curve.infinityRootPower * differential.denominatorPower) := by
  rw [← pow_add, differential.infinityOrder_balance degreePositive]

/-- At a nonzero parameter, the indexed infinity power equals the affine numerator and coordinate-scaling factors.

The retained primitive powers determine all factors. Cancellation uses
only the exact nonzero parameter powers; the monomial index bound supplies
the nonnegative exponent on the left.
-/
theorem Differential.infinity_power_pullback (differential : Differential curve)
    (degreePositive : 0 < curve.polynomial.natDegree) (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0) :
    point ^ differential.infinityOrder =
      ((point ^ curve.infinityBasePower)⁻¹) ^ differential.exponent *
        (point ^ (curve.infinityBasePower + 1))⁻¹ *
        (point ^ curve.infinityRootPower) ^ differential.denominatorPower := by
  let base := point ^ curve.infinityBasePower
  let tangent := point ^ (curve.infinityBasePower + 1)
  let clearing := curve.infinityBasePower * (differential.exponent + 1) + 1
  have baseBalance : base ^ differential.exponent * tangent = point ^ clearing := by
    rw [← pow_mul, ← pow_add]
    exact congrArg (fun exponent => point ^ exponent) (by unfold clearing; rw [Nat.mul_succ, Nat.add_assoc])
  have numeratorCancel : (base⁻¹) ^ differential.exponent * base ^ differential.exponent = 1 := by
    rw [← Algebra.Semiring.Normalization.product_pow,
      Gaussian.Basic.Canonical.inv_mul_cancel base
        (Gaussian.Power.pow_ne_zero_direct point nonzero curve.infinityBasePower), one_pow]
  have tangentCancel : tangent⁻¹ * tangent = 1 :=
    Gaussian.Basic.Canonical.inv_mul_cancel tangent
      (Gaussian.Power.pow_ne_zero_direct point nonzero (curve.infinityBasePower + 1))
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Power.pow_ne_zero_direct point nonzero clearing)
  calc
    point ^ differential.infinityOrder * point ^ clearing =
        point ^ (curve.infinityRootPower * differential.denominatorPower) :=
      differential.infinity_power_balance degreePositive point
    _ = (point ^ curve.infinityRootPower) ^ differential.denominatorPower := pow_mul _ _ _
    _ = ((base⁻¹) ^ differential.exponent * base ^ differential.exponent) * (tangent⁻¹ * tangent) *
        (point ^ curve.infinityRootPower) ^ differential.denominatorPower := by
      rw [numeratorCancel, tangentCancel, Gaussian.Basic.one_mul, Gaussian.Basic.one_mul]
    _ = _ := by
      rw [← baseBalance]
      ring1

/-- The signed infinity numerator is exactly the affine monomial, base differential and root-scaling product. -/
theorem Differential.infinity_numerator_pullback (differential : Differential curve)
    (degreePositive : 0 < curve.polynomial.natDegree) (point : Gaussian.Basic.Canonical) (nonzero : point ≠ 0) :
    -(curve.infinityBasePower : Gaussian.Basic.Canonical) * point ^ differential.infinityOrder =
      ((point ^ curve.infinityBasePower)⁻¹) ^ differential.exponent *
        (-(curve.infinityBasePower : Gaussian.Basic.Canonical) * (point ^ (curve.infinityBasePower + 1))⁻¹) *
        (point ^ curve.infinityRootPower) ^ differential.denominatorPower := by
  rw [differential.infinity_power_pullback degreePositive point nonzero]
  ring1

/-- Evaluate the indexed monomial differential in an original branch coordinate using its prepared curve derivative.

The retained inverse supplies x and the reciprocal of the actual original
curve derivative. The remaining parameter power is nonnegative, so the
same expression is defined at the ramification center without dividing by y.
-/
@[expose] def Differential.branchCoefficient (differential : Differential curve)
    {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
    {point : Gaussian.Basic.Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside) : CoherentNamed :=
  CoherentNamed.mul
    (CoherentNamed.mul (Name.Coherent.Power.namedPower coordinate.value differential.exponent)
      (CoherentNamed.Coherence.exact ((sheets : Gaussian.Basic.Canonical) * point ^ differential.branchOrder)))
    coordinate.inverseDerivative

/-- The branch coefficient cancels the original curve derivative, retaining its nonnegative parameter power. -/
@[expose] def Differential.branchCoefficient_mul_derivative (differential : Differential curve)
    {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
    {point : Gaussian.Basic.Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside) :
    NamedEquivalent
      (CoherentNamed.mul (differential.branchCoefficient coordinate)
        (Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.value)).name
      (CoherentNamed.mul (Name.Coherent.Power.namedPower coordinate.value differential.exponent)
        (CoherentNamed.Coherence.exact
          ((sheets : Gaussian.Basic.Canonical) * point ^ differential.branchOrder))).name :=
  let numerator := CoherentNamed.mul (Name.Coherent.Power.namedPower coordinate.value differential.exponent)
    (CoherentNamed.Coherence.exact ((sheets : Gaussian.Basic.Canonical) * point ^ differential.branchOrder))
  let derivative := Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.value
  (Laws.coherentMul_assoc numerator coordinate.inverseDerivative derivative).trans
    ((Congruence.coherentMul_respects numerator numerator
      (CoherentNamed.mul coordinate.inverseDerivative derivative) (CoherentNamed.Coherence.exact 1)
      (NamedEquivalent.refl _) coordinate.inverseDerivative_mul_eval).trans
        (Arithmetic.Mul.coherentMul_one_right numerator))

/-- The original branch coefficient is the affine monomial coefficient times the actual retained x derivative.

The original prepared curve derivative cancels both expressions. The indexed
branch-power identity moves the original y power next to its actual repeated
quotient, where the same retained apartness certificate cancels it. Both
coefficient programs retain the original inverse x name and derivative data.
-/
@[expose] def Differential.branchCoefficient_affine (differential : Differential curve)
    {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
    {point : Gaussian.Basic.Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : Branches.Neighborhoods.Coordinate neighborhoods index point inside)
    (apart : Name.Basic.Named.Apart (CoherentNamed.Coherence.exact point).name) :
    NamedEquivalent (differential.branchCoefficient coordinate).name
      (CoherentNamed.mul
        (differential.coefficient coordinate.value (CoherentNamed.Coherence.exact point) apart)
        coordinate.slope).name := by
  let parameter := CoherentNamed.Coherence.exact point
  let numerator := Name.Coherent.Power.namedPower coordinate.value differential.exponent
  let scalar := (sheets : Gaussian.Basic.Canonical) * point ^ differential.branchOrder
  let scalarName := CoherentNamed.Coherence.exact scalar
  let parameterPower := Name.Coherent.Power.namedPower parameter differential.denominatorPower
  let affine := differential.coefficient coordinate.value parameter apart
  let monomial := CoherentNamed.Coherence.exact ((sheets : Gaussian.Basic.Canonical) * point ^ (sheets - 1))
  let polynomialDerivative := Horner.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.value
  have scalarEquation : scalar * point ^ differential.denominatorPower =
      (sheets : Gaussian.Basic.Canonical) * point ^ (sheets - 1) := by
    rw [Gaussian.Basic.mul_assoc, differential.branch_power_balance point]
  have collect := Name.Coherent.Exact.Arithmetic.exact_mul scalar (point ^ differential.denominatorPower)
  rw [scalarEquation] at collect
  have powers : NamedEquivalent (CoherentNamed.mul scalarName parameterPower).name monomial.name :=
    (Congruence.coherentMul_respects scalarName scalarName parameterPower
      (CoherentNamed.Coherence.exact (point ^ differential.denominatorPower)) (NamedEquivalent.refl _)
      (Name.Coherent.Power.namedPower_exact_equivalent point differential.denominatorPower)).trans collect
  have paid : NamedEquivalent (CoherentNamed.mul affine monomial).name
      (CoherentNamed.mul numerator scalarName).name :=
    (Congruence.coherentMul_respects affine affine monomial
      (CoherentNamed.mul scalarName parameterPower) (NamedEquivalent.refl _) powers.symm).trans
      ((Laws.coherentMul_left_comm affine scalarName parameterPower).trans
        ((Congruence.coherentMul_respects scalarName scalarName
          (CoherentNamed.mul affine parameterPower) numerator (NamedEquivalent.refl _)
          (CoherentNamed.divPower.mul_cancel numerator parameter apart differential.denominatorPower)).trans
            (Laws.coherentMul_comm scalarName numerator)))
  have left : NamedEquivalent
      (CoherentNamed.mul (differential.branchCoefficient coordinate) coordinate.derivative).name
      (CoherentNamed.mul numerator scalarName).name :=
    (Congruence.coherentMul_respects
      (differential.branchCoefficient coordinate) (differential.branchCoefficient coordinate)
      coordinate.derivative polynomialDerivative (NamedEquivalent.refl _) coordinate.derivative_equation.symm).trans
        (differential.branchCoefficient_mul_derivative coordinate)
  have tangent : NamedEquivalent (CoherentNamed.mul coordinate.derivative coordinate.slope).name monomial.name :=
    (Congruence.coherentMul_respects coordinate.derivative polynomialDerivative
      coordinate.slope coordinate.slope coordinate.derivative_equation.symm (NamedEquivalent.refl _)).trans
        coordinate.image_tangent
  have right : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.mul affine coordinate.slope) coordinate.derivative).name
      (CoherentNamed.mul numerator scalarName).name :=
    (Laws.coherentMul_assoc affine coordinate.slope coordinate.derivative).trans
      ((Congruence.coherentMul_respects affine affine
        (CoherentNamed.mul coordinate.slope coordinate.derivative) monomial (NamedEquivalent.refl _)
        ((Laws.coherentMul_comm coordinate.slope coordinate.derivative).trans
          tangent)).trans paid)
  exact Division.Cancellation.coherentMul_cancel_right coordinate.derivative
    (differential.branchCoefficient coordinate) (CoherentNamed.mul affine coordinate.slope) coordinate.apart
    (left.trans right.symm)

/-- The regular infinity coefficient formed from one actual retained unit name and its apartness.

The original monomial index supplies a nonnegative parameter power and the
computed divided base power. Every quotient occurrence consumes the same
supplied unit value and certificate; the parameter may be zero.
-/
@[expose] def Differential.infinityCoefficientAt {curve : Curve sheets} (differential : Differential curve)
    (point : Gaussian.Basic.Canonical) (unit : CoherentNamed) (apart : Name.Basic.Named.Apart unit.name) :
    CoherentNamed :=
  CoherentNamed.divPower
    (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
      point ^ differential.infinityOrder)) unit apart differential.denominatorPower

/-- The same retained unit power clears the actual regular infinity coefficient. -/
@[expose] def Differential.infinityCoefficientAt_mul_unit {curve : Curve sheets}
    (differential : Differential curve) (point : Gaussian.Basic.Canonical) (unit : CoherentNamed)
    (apart : Name.Basic.Named.Apart unit.name) :
    NamedEquivalent
      (CoherentNamed.mul (differential.infinityCoefficientAt point unit apart)
        (Name.Coherent.Power.namedPower unit differential.denominatorPower)).name
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        point ^ differential.infinityOrder)).name :=
  CoherentNamed.divPower.mul_cancel
    (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
      point ^ differential.infinityOrder)) unit apart differential.denominatorPower

/-- Equivalent original unit names preserve the same indexed regular infinity coefficient. -/
@[expose] def Differential.infinityCoefficientAt_respects_unit {curve : Curve sheets}
    (differential : Differential curve) (point : Gaussian.Basic.Canonical) (first second : CoherentNamed)
    (firstApart : Name.Basic.Named.Apart first.name) (secondApart : Name.Basic.Named.Apart second.name)
    (equivalent : NamedEquivalent first.name second.name) :
    NamedEquivalent (differential.infinityCoefficientAt point first firstApart).name
      (differential.infinityCoefficientAt point second secondApart).name :=
  CoherentNamed.divPower.respects _ _ first second firstApart secondApart
    (NamedEquivalent.refl _) equivalent differential.denominatorPower

/-- At the infinity origin the numerator is its constant term or zero, without dividing by the parameter. -/
theorem Differential.infinityCoefficientAt_origin {curve : Curve sheets} (differential : Differential curve)
    (unit : CoherentNamed) (apart : Name.Basic.Named.Apart unit.name) :
    differential.infinityCoefficientAt 0 unit apart =
      CoherentNamed.divPower
        (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
          (if differential.infinityOrder = 0 then 1 else 0))) unit apart differential.denominatorPower := by
  have power : (0 : Gaussian.Basic.Canonical) ^ differential.infinityOrder =
      (if differential.infinityOrder = 0 then 1 else 0) := by
    cases differential.infinityOrder with
    | zero => rfl
    | succ count => rw [ite_eq_right (Nat.succ_ne_zero count), zero_pow (Nat.succ_ne_zero count)]
  exact congrArg (fun scalar : Gaussian.Basic.Canonical =>
    CoherentNamed.divPower
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) * scalar))
      unit apart differential.denominatorPower) power

/-- The regular coefficient equals the affine monomial times its actual divided-power base derivative.

The supplied unit and its apartness remain actual values throughout the
same original quotient-cancellation proof. Only the punctured affine
presentation needs a nonzero parameter; the left side also exists at zero.
-/
@[expose] def Differential.infinityCoefficientAt_affine {curve : Curve sheets}
    (differential : Differential curve) (point : Gaussian.Basic.Canonical) (unit : CoherentNamed)
    (apart : Name.Basic.Named.Apart unit.name) (nonzero : point ≠ 0) :
    NamedEquivalent (differential.infinityCoefficientAt point unit apart).name
      (CoherentNamed.mul
        (differential.coefficient (Charts.Infinity.base curve point)
          (unit.scalePrepared apart (point ^ curve.infinityRootPower)⁻¹
            (Charts.Infinity.rootScalar_nonzero curve point nonzero))
          (unit.scalePreparedApart apart (point ^ curve.infinityRootPower)⁻¹
            (Charts.Infinity.rootScalar_nonzero curve point nonzero)))
        (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
          (point ^ (curve.infinityBasePower + 1))⁻¹))).name := by
  let scalar := (point ^ curve.infinityRootPower)⁻¹
  let scalarName := CoherentNamed.Coherence.exact scalar
  let affineY := unit.scalePrepared apart (point ^ curve.infinityRootPower)⁻¹
    (Charts.Infinity.rootScalar_nonzero curve point nonzero)
  let affineApart := unit.scalePreparedApart apart (point ^ curve.infinityRootPower)⁻¹
    (Charts.Infinity.rootScalar_nonzero curve point nonzero)
  let affineX := (point ^ curve.infinityBasePower)⁻¹
  let numerator := Name.Coherent.Power.namedPower (CoherentNamed.Coherence.exact affineX) differential.exponent
  let affine := differential.coefficient (Charts.Infinity.base curve point) affineY affineApart
  let unitPower := Name.Coherent.Power.namedPower unit differential.denominatorPower
  let affinePower := Name.Coherent.Power.namedPower affineY differential.denominatorPower
  let scalarPower := CoherentNamed.Coherence.exact (scalar ^ differential.denominatorPower)
  let unscaling := (point ^ curve.infinityRootPower) ^ differential.denominatorPower
  let unscalingName := CoherentNamed.Coherence.exact unscaling
  let baseFactor := -(curve.infinityBasePower : Gaussian.Basic.Canonical) *
    (point ^ (curve.infinityBasePower + 1))⁻¹
  let baseFactorName := CoherentNamed.Coherence.exact baseFactor
  let result := -(curve.infinityBasePower : Gaussian.Basic.Canonical) * point ^ differential.infinityOrder
  have scalarCancel : scalar ^ differential.denominatorPower * unscaling = 1 := by
    rw [← Algebra.Semiring.Normalization.product_pow,
      Gaussian.Basic.Canonical.inv_mul_cancel _
        (Gaussian.Power.pow_ne_zero_direct point nonzero curve.infinityRootPower), one_pow]
  have collect := Name.Coherent.Exact.Arithmetic.exact_mul (scalar ^ differential.denominatorPower) unscaling
  rw [scalarCancel] at collect
  have affinePowers : NamedEquivalent affinePower.name (CoherentNamed.mul scalarPower unitPower).name :=
    (Name.Coherent.Power.namedPower_respects affineY (CoherentNamed.mul scalarName unit)
      (unit.scalePreparedEquivalent apart scalar
        (Charts.Infinity.rootScalar_nonzero curve point nonzero)).symm
      differential.denominatorPower).trans
      ((Name.Coherent.Power.namedPower_mul scalarName unit differential.denominatorPower).trans
        (Congruence.coherentMul_respects
          (Name.Coherent.Power.namedPower scalarName differential.denominatorPower) scalarPower unitPower unitPower
          (Name.Coherent.Power.namedPower_exact_equivalent scalar differential.denominatorPower)
          (NamedEquivalent.refl _)))
  have unitRetained : NamedEquivalent (CoherentNamed.mul affinePower unscalingName).name unitPower.name :=
    (Congruence.coherentMul_respects affinePower
      (CoherentNamed.mul scalarPower unitPower) unscalingName unscalingName affinePowers (NamedEquivalent.refl _)).trans
      ((Laws.coherentMul_assoc scalarPower unitPower unscalingName).trans
        ((Laws.coherentMul_left_comm scalarPower unitPower unscalingName).trans
          ((Congruence.coherentMul_respects unitPower unitPower
            (CoherentNamed.mul scalarPower unscalingName) (CoherentNamed.Coherence.exact 1)
            (NamedEquivalent.refl _) collect).trans (Arithmetic.Mul.coherentMul_one_right unitPower))))
  have paid : NamedEquivalent (CoherentNamed.mul affine unitPower).name
      (CoherentNamed.mul numerator unscalingName).name :=
    (Congruence.coherentMul_respects affine affine unitPower
      (CoherentNamed.mul affinePower unscalingName) (NamedEquivalent.refl _) unitRetained.symm).trans
      ((Laws.coherentMul_assoc affine affinePower unscalingName).symm.trans
        (Congruence.coherentMul_respects
          (CoherentNamed.mul affine affinePower) numerator unscalingName unscalingName
          (CoherentNamed.divPower.mul_cancel numerator affineY affineApart differential.denominatorPower)
          (NamedEquivalent.refl _)))
  have resultEquation : baseFactor * (affineX ^ differential.exponent * unscaling) = result := by
    calc
      _ = affineX ^ differential.exponent * baseFactor * unscaling := by ring1
      _ = _ := (differential.infinity_numerator_pullback curve.degreePositive point nonzero).symm
  have exactResult := Name.Coherent.Exact.Arithmetic.exact_mul baseFactor
    (affineX ^ differential.exponent * unscaling)
  rw [resultEquation] at exactResult
  have right : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.mul affine baseFactorName) unitPower).name
      (CoherentNamed.Coherence.exact result).name :=
    (Laws.coherentMul_assoc affine baseFactorName unitPower).trans
      ((Laws.coherentMul_left_comm affine baseFactorName unitPower).trans
        ((Congruence.coherentMul_respects baseFactorName baseFactorName
          (CoherentNamed.mul affine unitPower) (CoherentNamed.mul numerator unscalingName)
          (NamedEquivalent.refl _) paid).trans
          ((Congruence.coherentMul_respects baseFactorName baseFactorName
            (CoherentNamed.mul numerator unscalingName)
            (CoherentNamed.Coherence.exact (affineX ^ differential.exponent * unscaling)) (NamedEquivalent.refl _)
            ((Congruence.coherentMul_respects numerator
              (CoherentNamed.Coherence.exact (affineX ^ differential.exponent)) unscalingName unscalingName
              (Name.Coherent.Power.namedPower_exact_equivalent affineX differential.exponent)
              (NamedEquivalent.refl _)).trans
                (Name.Coherent.Exact.Arithmetic.exact_mul
                  (affineX ^ differential.exponent) unscaling))).trans exactResult)))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right unit
    (differential.infinityCoefficientAt point unit apart) (CoherentNamed.mul affine baseFactorName) apart
    differential.denominatorPower ((differential.infinityCoefficientAt_mul_unit point unit apart).trans right.symm)

/-- Evaluate the indexed infinity coefficient with its original cached unit-root denominator.

The computed base power supplies the signed differential factor. The
nonnegative indexed order supplies the parameter power. Every repeated
division consumes the same retained unit value and whole-ball certificate,
including at the infinity origin.
-/
@[expose] def Differential.infinityCoefficient {curve : Curve sheets} (differential : Differential curve)
    {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside}
    (preparation : RootIsolation.Power.Track.Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) : CoherentNamed :=
  CoherentNamed.divPower
    (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
      point ^ differential.infinityOrder)) preparation.value preparation.apart differential.denominatorPower

/-- The actual cached infinity unit power clears its indexed coefficient to the signed nonnegative parameter power. -/
@[expose] def Differential.infinityCoefficient_mul_unit {curve : Curve sheets} (differential : Differential curve)
    {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside}
    (preparation : RootIsolation.Power.Track.Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) :
    NamedEquivalent
      (CoherentNamed.mul (differential.infinityCoefficient preparation)
        (Name.Coherent.Power.namedPower preparation.value differential.denominatorPower)).name
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        point ^ differential.infinityOrder)).name :=
  CoherentNamed.divPower.mul_cancel
    (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
      point ^ differential.infinityOrder)) preparation.value preparation.apart differential.denominatorPower

/-- The infinity coefficient agrees with the actual affine coefficient and its primitive base differential factor.

Both coefficients consume the same original cached unit-root preparation.
Its exact nonzero parameter scaling gives an apart affine y name. Clearing
its finite denominator power retains all original quotient processes; the
indexed infinity-power identity then compares the signed scalar numerators.
-/
@[expose] def Differential.infinityCoefficient_affine {curve : Curve sheets} (differential : Differential curve)
    {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (curve.infinityInverseCoordinates sheet).box.Contains point}
    {coordinate : (curve.infinityInverseCoordinates sheet).Coordinate point inside}
    (preparation : RootIsolation.Power.Track.Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) point inside coordinate) (nonzero : point ≠ 0) :
    NamedEquivalent (differential.infinityCoefficient preparation).name
      (CoherentNamed.mul
        (differential.coefficient (Charts.Infinity.base curve point)
          (Charts.Infinity.preparedValue curve sheet point inside coordinate preparation nonzero)
          (Charts.Infinity.preparedApart curve sheet point inside coordinate preparation nonzero))
        (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
          (point ^ (curve.infinityBasePower + 1))⁻¹))).name := by
  exact differential.infinityCoefficientAt_affine point preparation.value preparation.apart nonzero

/-- The original infinity coefficient agrees with the affine coefficient times its certified x-derivative trace.

The original unit preparation and the original second inverse coordinate
remain the same indices. The computed primitive factor is transported to
the actual synchronized reciprocal-power slope channel, retaining its finite
certificate and original Taylor cache.
-/
@[expose] def Differential.infinityCoefficient_affine_trace {curve : Curve sheets}
    (differential : Differential curve) {sheet : Fin sheets}
    {firstPoint secondPoint : Gaussian.Basic.Canonical}
    {firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint}
    {secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint}
    {first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside}
    {second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside}
    (jet : Charts.Infinity.Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (preparation : RootIsolation.Power.Track.Neighborhood.Coordinates.ValuePreparation
      (curve.infinityInverseCoordinates sheet) secondPoint secondInside second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) :
    NamedEquivalent (differential.infinityCoefficient preparation).name
      (CoherentNamed.mul
        (differential.coefficient (Charts.Infinity.base curve secondPoint)
          (Charts.Infinity.preparedValue curve sheet secondPoint secondInside second preparation secondNonzero)
          (Charts.Infinity.preparedApart curve sheet secondPoint secondInside second preparation secondNonzero))
        (CoherentNamed.ofApproximation (jet.baseTrace firstNonzero secondNonzero).slopeApproximation)).name :=
  let affine := differential.coefficient (Charts.Infinity.base curve secondPoint)
    (Charts.Infinity.preparedValue curve sheet secondPoint secondInside second preparation secondNonzero)
    (Charts.Infinity.preparedApart curve sheet secondPoint secondInside second preparation secondNonzero)
  (differential.infinityCoefficient_affine preparation secondNonzero).trans
    (Congruence.coherentMul_respects affine affine
      (CoherentNamed.Coherence.exact (-(curve.infinityBasePower : Gaussian.Basic.Canonical) *
        (secondPoint ^ (curve.infinityBasePower + 1))⁻¹))
      (CoherentNamed.ofApproximation (jet.baseTrace firstNonzero secondNonzero).slopeApproximation)
      (NamedEquivalent.refl _) (jet.baseTrace_slope_equivalent firstNonzero secondNonzero).symm)

end Purelib.Curves.Superelliptic
