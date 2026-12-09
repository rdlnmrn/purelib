module

public import Purelib.Curves.Superelliptic.Differentials.Charts
public import Purelib.Curves.Superelliptic.Differentials.Combination
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
public import Purelib.Approximation.Gaussian.Coherent.FiniteSum
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact

/-! # Laurent pullback on the actual moving infinity and affine names -/

namespace Purelib.Curves.Superelliptic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed sumNamed_respects)
open Purelib.Approximation.Gaussian.Coherent.FiniteSum (sumNamed_mul_right)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Division.Cancellation (coherentMul_cancel_namedPower_right)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}

namespace Charts.Infinity

/-- The signed derivative of the original affine base coordinate at its apart reciprocal parameter. -/
@[expose] public def baseDerivativeOfParameter (curve : Curve sheets DegreeShape)
    (parameter : CoherentNamed) (apart : Named.Apart parameter.name) : CoherentNamed :=
  divPower (Coherence.exact (-(curve.infinityBasePower : Canonical))) parameter apart (curve.infinityBasePower + 1)

end Charts.Infinity

namespace Differential

/-- Evaluate the original regular infinity monomial on the actual named parameter and unit. -/
@[expose] public def infinityCoefficientAlong (differential : Differential curve)
    (parameter unit : CoherentNamed) (apart : Named.Apart unit.name) : CoherentNamed :=
  divPower (mul (Coherence.exact (-(curve.infinityBasePower : Canonical)))
    (Power.namedPower parameter differential.infinityOrder)) unit apart differential.denominatorPower

/-- Reassociate two ordinary products so their original first and third factors are paired. -/
private def pair_products (first second third fourth : CoherentNamed) :
    NamedEquivalent (mul (mul first second) (mul third fourth)).name
      (mul (mul first third) (mul second fourth)).name :=
  (Laws.coherentMul_assoc first second _).trans
    ((Congruence.coherentMul_respects first first _ _ (NamedEquivalent.refl _)
      (Laws.coherentMul_left_comm second third fourth)).trans
        (Laws.coherentMul_assoc first third _).symm)

/-- A power of a retained quotient clears with the multiplied power of its original denominator. -/
private def quotient_power_clears (source numerator parameter : CoherentNamed)
    (apart : Named.Apart parameter.name) (width exponent : Nat)
    (read : NamedEquivalent source.name (divPower numerator parameter apart width).name) :
    NamedEquivalent
      (mul (Power.namedPower source exponent) (Power.namedPower parameter (width * exponent))).name
      (Power.namedPower numerator exponent).name :=
  (Congruence.coherentMul_respects _ _ _ _
    ((Power.namedPower_respects source _ read exponent).trans
      (divPower.power_equivalent numerator parameter apart width exponent))
    (NamedEquivalent.refl _)).trans
      (divPower.mul_cancel (Power.namedPower numerator exponent) parameter apart (width * exponent))

/-- Clear the two retained reciprocal powers using the exact finite exponent balance. -/
private def infinityNumeratorCleared
    (parameter : CoherentNamed) (apart : Named.Apart parameter.name) (base signed : CoherentNamed)
    (baseWidth exponent derivativeWidth scaleWidth order : Nat)
    (baseRead : NamedEquivalent base.name (divPower (Coherence.exact 1) parameter apart baseWidth).name)
    (counts : scaleWidth = (baseWidth * exponent + derivativeWidth) + order) :
    NamedEquivalent
      (mul (mul (Power.namedPower base exponent) (divPower signed parameter apart derivativeWidth))
        (Power.namedPower parameter scaleWidth)).name
      (mul signed (Power.namedPower parameter order)).name := by
  let zeroPower := Power.namedPower parameter order
  let basePower := Power.namedPower base exponent
  let slope := divPower signed parameter apart derivativeWidth
  let baseClearing := Power.namedPower parameter (baseWidth * exponent)
  let derivativeClearing := Power.namedPower parameter derivativeWidth
  let scaleClearing := Power.namedPower parameter scaleWidth
  have onePower : NamedEquivalent (Power.namedPower (Coherence.exact 1) exponent).name
      (Coherence.exact 1).name :=
    (Power.namedPower_exact_equivalent (1 : Canonical) exponent).transport rfl
      (congrArg (fun value : Canonical => (Coherence.exact value).name) (one_pow _))
  have clearBase : NamedEquivalent (mul basePower baseClearing).name (Coherence.exact 1).name :=
    (quotient_power_clears base (Coherence.exact 1) parameter apart baseWidth exponent baseRead).trans onePower
  have clearSlope : NamedEquivalent (mul slope derivativeClearing).name signed.name :=
    divPower.mul_cancel signed parameter apart derivativeWidth
  let twoPowers := Power.namedPower parameter (baseWidth * exponent + derivativeWidth)
  have splitOuter : NamedEquivalent scaleClearing.name (mul twoPowers zeroPower).name :=
    (Power.namedPower_add parameter (baseWidth * exponent + derivativeWidth) order).transport
      (congrArg (fun count => (Power.namedPower parameter count).name) counts.symm) rfl
  have splitInner : NamedEquivalent twoPowers.name (mul baseClearing derivativeClearing).name :=
    Power.namedPower_add parameter (baseWidth * exponent) derivativeWidth
  let clearPair := mul baseClearing derivativeClearing
  have split : NamedEquivalent scaleClearing.name (mul clearPair zeroPower).name :=
    splitOuter.trans (Congruence.coherentMul_respects twoPowers clearPair zeroPower zeroPower
      splitInner (NamedEquivalent.refl _))
  have expanded := Congruence.coherentMul_respects (mul basePower slope) (mul basePower slope)
    scaleClearing (mul clearPair zeroPower) (NamedEquivalent.refl _) split
  have regroup := (Laws.coherentMul_assoc (mul basePower slope) clearPair zeroPower).symm
  have cleared : NamedEquivalent (mul (mul basePower slope) clearPair).name signed.name :=
    (pair_products basePower slope baseClearing derivativeClearing).trans
      ((Congruence.coherentMul_respects (mul basePower baseClearing) (Coherence.exact 1)
        (mul slope derivativeClearing) signed clearBase clearSlope).trans
        (Purelib.Approximation.Gaussian.Arithmetic.Mul.coherentMul_one_left signed))
  exact expanded.trans (regroup.trans (Congruence.coherentMul_respects
    (mul (mul basePower slope) clearPair) signed zeroPower zeroPower cleared (NamedEquivalent.refl _)))

/-- Put the original bounded differential's exponent balance in the clearing order. -/
private theorem clearingWidths [Curve.Bounds curve] (differential : Differential curve) :
    curve.infinityRootPower * differential.denominatorPower =
      (curve.infinityBasePower * differential.exponent + (curve.infinityBasePower + 1)) +
        differential.infinityOrder := by
  have combined : curve.infinityBasePower * differential.exponent + (curve.infinityBasePower + 1) =
      curve.infinityBasePower * (differential.exponent + 1) + 1 :=
    (Nat.add_assoc _ _ 1).symm.trans
      (congrArg (· + 1) (Nat.mul_succ curve.infinityBasePower differential.exponent).symm)
  exact (((congrArg (differential.infinityOrder + ·) combined).trans
    (differential.infinityOrder_balance curve.degreePositive)).symm).trans (Nat.add_comm _ _)

/-- The regular infinity coefficient agrees with the original moving affine coefficient and its base derivative.

The reciprocal parameter and the actual unit-root program retain their
own apartness. Both affine coordinate names have their original owners
and the supplied quotient comparisons identify those exact names. The
finite power balance and cancellation retain every original denominator.
-/
public def infinityCoefficientAlong_affine [Curve.Bounds curve] (differential : Differential curve)
    (parameter unit : CoherentNamed) (parameterApart : Named.Apart parameter.name)
    (unitApart : Named.Apart unit.name) (base sheet : CoherentNamed) (sheetApart : Named.Apart sheet.name)
    (bases : NamedEquivalent base.name (Charts.Infinity.baseOfParameter curve parameter parameterApart).name)
    (sheets : NamedEquivalent sheet.name
      (Charts.Infinity.valueOfParameter curve parameter parameterApart unit).name) :
    NamedEquivalent (differential.infinityCoefficientAlong parameter unit unitApart).name
      (mul (differential.coefficient base sheet sheetApart)
        (Charts.Infinity.baseDerivativeOfParameter curve parameter parameterApart)).name := by
  let count := differential.denominatorPower
  let basePower := Power.namedPower base differential.exponent
  let sheetPower := Power.namedPower sheet count
  let clearScale := Power.namedPower parameter (curve.infinityRootPower * count)
  let slope := Charts.Infinity.baseDerivativeOfParameter curve parameter parameterApart
  let affine := differential.coefficient base sheet sheetApart
  let infinity := differential.infinityCoefficientAlong parameter unit unitApart
  let numerator := mul (Coherence.exact (-(curve.infinityBasePower : Canonical)))
    (Power.namedPower parameter differential.infinityOrder)
  have clearSheet := quotient_power_clears sheet unit parameter parameterApart curve.infinityRootPower count sheets
  have expand := Congruence.coherentMul_respects (mul affine slope) (mul affine slope) _ _
    (NamedEquivalent.refl _) clearSheet.symm
  have grouped := pair_products affine slope sheetPower clearScale
  have clearAffine := divPower.mul_cancel basePower sheet sheetApart count
  have products := (Congruence.coherentMul_respects _ _ (mul slope clearScale) (mul slope clearScale)
    clearAffine (NamedEquivalent.refl _)).trans (Laws.coherentMul_assoc basePower slope clearScale).symm
  have clearNumerator : NamedEquivalent (mul (mul basePower slope) clearScale).name numerator.name :=
    infinityNumeratorCleared parameter parameterApart base
      (Coherence.exact (-(curve.infinityBasePower : Canonical))) curve.infinityBasePower
      differential.exponent (curve.infinityBasePower + 1) (curve.infinityRootPower * count)
      differential.infinityOrder bases (clearingWidths differential)
  have right := expand.trans (grouped.trans (products.trans clearNumerator))
  exact coherentMul_cancel_namedPower_right unit infinity (mul affine slope) unitApart count
    ((divPower.mul_cancel numerator unit unitApart count).trans right.symm)

end Differential

namespace Curve

/-- Evaluate the original ordered weighted differential in the infinity chart along the actual named parameter.

Every term retains its original differential index and supplied named
weight. The same apart unit is used for each retained denominator.
-/
public def infinityCoefficientCombinationAlong (curve : Curve sheets DegreeShape)
    (weights : Fin curve.differentialDimension → CoherentNamed) (parameter unit : CoherentNamed)
    (unitApart : Named.Apart unit.name) : CoherentNamed :=
  sumNamed fun index => mul (weights index) ((Differential.ofIndex curve index).infinityCoefficientAlong
    parameter unit unitApart)

/-- Read the same original weighted legal indices of the named moving infinity coefficient. -/
public theorem infinityCoefficientCombinationAlong_eq_sum (curve : Curve sheets DegreeShape)
    (weights : Fin curve.differentialDimension → CoherentNamed) (parameter unit : CoherentNamed)
    (unitApart : Named.Apart unit.name) :
    curve.infinityCoefficientCombinationAlong weights parameter unit unitApart =
      sumNamed (fun index => mul (weights index) ((Differential.ofIndex curve index).infinityCoefficientAlong
        parameter unit unitApart)) := (rfl)

/-- The original weighted infinity coefficient pulls back the same named affine differential along the moving parameter.

The retained comparisons identify both original affine names with the
same reciprocal parameter and unit. The common derivative factors out
of the ordered sum without changing any weight or differential index.
-/
public def infinityCoefficientCombinationAlong_affine (curve : Curve sheets DegreeShape) [Bounds curve]
    (weights : Fin curve.differentialDimension → CoherentNamed) (parameter unit : CoherentNamed)
    (parameterApart : Named.Apart parameter.name) (unitApart : Named.Apart unit.name)
    (base sheet : CoherentNamed) (sheetApart : Named.Apart sheet.name)
    (bases : NamedEquivalent base.name (Charts.Infinity.baseOfParameter curve parameter parameterApart).name)
    (sheets : NamedEquivalent sheet.name
      (Charts.Infinity.valueOfParameter curve parameter parameterApart unit).name) :
    NamedEquivalent (curve.infinityCoefficientCombinationAlong weights parameter unit unitApart).name
      (mul (curve.coefficientCombination weights base sheet sheetApart)
        (Charts.Infinity.baseDerivativeOfParameter curve parameter parameterApart)).name := by
  let derivative := Charts.Infinity.baseDerivativeOfParameter curve parameter parameterApart
  let infinityTerm (index : Fin curve.differentialDimension) := mul (weights index)
    ((Differential.ofIndex curve index).infinityCoefficientAlong parameter unit unitApart)
  let affineTerm (index : Fin curve.differentialDimension) := mul (weights index)
    ((Differential.ofIndex curve index).coefficient base sheet sheetApart)
  have perIndex (index : Fin curve.differentialDimension) :
      NamedEquivalent (infinityTerm index).name (mul (affineTerm index) derivative).name := by
    let differential := Differential.ofIndex curve index
    let coefficient := differential.coefficient base sheet sheetApart
    have comparison := differential.infinityCoefficientAlong_affine parameter unit parameterApart unitApart
      base sheet sheetApart bases sheets
    exact (Congruence.coherentMul_respects (weights index) (weights index)
      (differential.infinityCoefficientAlong parameter unit unitApart) (mul coefficient derivative)
      (NamedEquivalent.refl _) comparison).trans (Laws.coherentMul_assoc (weights index) coefficient derivative).symm
  have sumComparison := (sumNamed_respects infinityTerm (fun index => mul (affineTerm index) derivative) perIndex).trans
    (sumNamed_mul_right affineTerm derivative).symm
  have affineRead := curve.coefficientCombination_eq_sum weights base sheet sheetApart
  exact sumComparison.transport rfl
    (congrArg (fun coefficient : CoherentNamed => (mul coefficient derivative).name) affineRead.symm)

end Curve

end Purelib.Curves.Superelliptic
