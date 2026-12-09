module

import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Approximation.Gaussian.Division.Prepared.Denominator
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Approximation.Gaussian.Vector.Operational.Basic
public import Purelib.Approximation.Matrix.Operational.Integral.Action
import Purelib.Approximation.Matrix.Operational.Integral.Basic
public import Purelib.Data.Gaussian.Cast
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.Riemann.Periods.PeriodMatrix

/-!
# Integral fractional-linear operations on coherent Gaussian names

Homogeneous two-by-two integral matrix action and apartness-prepared
fractional-linear transformations on coherent Gaussian names.
-/

public section

namespace Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed sumNamed_respects)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Matrix.Operational.Integral
open Purelib.Approximation.Matrix.Operational.Integral.Basic (integralNamedMatrix integralNamedMatrix_apply)
open Purelib.Data.Gaussian
open Purelib.LinearAlgebra.Matrix
open Purelib.Riemann.Periods
open Purelib.Riemann.Periods.PeriodMatrix

/-- The two-dimensional integral matrix carrier. -/
abbrev IntegralMatrix := Purelib.LinearAlgebra.Matrix.Basic.IntegralMatrix

/-- The two-entry coherent Gaussian vector carrier. -/
abbrev RawPeriodVector := Purelib.Approximation.Gaussian.Vector.Operational.Basic.RawPeriodVector

/-- Pointwise named equivalence of two-entry coherent Gaussian vectors. -/
abbrev VectorEquivalent := Purelib.Approximation.Gaussian.Vector.Operational.Basic.VectorEquivalent

/-- A singleton coherent named sum is equivalent to its sole entry. -/
def sumNamed_one (values : Fin 1 → Coherent.CoherentNamed) :
    Equivalence.NamedEquivalent (sumNamed values).name (values 0).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let geometricZero := geometricNamed (Geometric.GeometricApproximation.exact 0)
  have removeTail : Equivalence.NamedEquivalent
      (CoherentNamed.add (values 0) geometricZero).name
      (CoherentNamed.add (values 0) zero).name :=
    Congruence.coherentAdd_respects
      (values 0) (values 0) geometricZero zero
      (Equivalence.NamedEquivalent.refl (values 0).name)
      Geometric.Coherent.Comparison.geometricZero_equivalent_exact
  change Equivalence.NamedEquivalent
    (CoherentNamed.add (values 0) geometricZero).name (values 0).name
  exact Equivalence.NamedEquivalent.trans removeTail
    (Arithmetic.Add.coherentAdd_zero_right (values 0))

/-- A two-entry coherent named sum is equivalent to their ordered addition. -/
def sumNamed_two (values : Fin 2 → Coherent.CoherentNamed) :
    Equivalence.NamedEquivalent (sumNamed values).name
      (CoherentNamed.add (values 0) (values 1)).name := by
  let tail := fun coordinate : Fin 1 => values coordinate.succ
  have tailEquivalent := sumNamed_one tail
  change Equivalence.NamedEquivalent
    (CoherentNamed.add (values 0) (sumNamed tail)).name
    (CoherentNamed.add (values 0) (values 1)).name
  exact Congruence.coherentAdd_respects
    (values 0) (values 0) (sumNamed tail) (values 1)
    (Equivalence.NamedEquivalent.refl (values 0).name)
    tailEquivalent

/-- Multiply each original two-entry coherent vector entry by the same coherent Gaussian scalar. -/
@[expose] def scaleVector (scalar : Coherent.CoherentNamed) (values : RawPeriodVector) :
    RawPeriodVector := fun coordinate =>
  CoherentNamed.mul scalar (values coordinate)

/-- A finite named sum of scaled entries is equivalent to scaling the original sum.

The constructive recursion keeps the original ordered entries and compares the geometric empty sum with exact zero
before distributing each scalar term. -/
def sumNamed_scale_left : {count : Nat} →
    (scalar : Coherent.CoherentNamed) → (values : Fin count → Coherent.CoherentNamed) →
      Equivalence.NamedEquivalent
        (sumNamed fun coordinate => CoherentNamed.mul scalar (values coordinate)).name
        (CoherentNamed.mul scalar (sumNamed values)).name
  | 0, scalar, _ => by
      let geometricZero := geometricNamed (Geometric.GeometricApproximation.exact 0)
      let exactZero := CoherentNamed.Coherence.exact 0
      have rightZero : Equivalence.NamedEquivalent
          (CoherentNamed.mul scalar geometricZero).name
          exactZero.name :=
        Equivalence.NamedEquivalent.trans
          (Congruence.coherentMul_respects scalar scalar
            geometricZero exactZero
            (Equivalence.NamedEquivalent.refl scalar.name)
            Geometric.Coherent.Comparison.geometricZero_equivalent_exact)
          (Arithmetic.Mul.coherentMul_zero_right scalar)
      change Equivalence.NamedEquivalent geometricZero.name
        (CoherentNamed.mul scalar geometricZero).name
      exact Equivalence.NamedEquivalent.trans
        Geometric.Coherent.Comparison.geometricZero_equivalent_exact
        (Equivalence.NamedEquivalent.symm rightZero)
  | _ + 1, scalar, values => by
      let tail := fun coordinate : Fin _ => values coordinate.succ
      let tailSum := sumNamed tail
      let scaledTail := fun coordinate : Fin _ =>
        CoherentNamed.mul scalar (tail coordinate)
      have tailEquivalent := sumNamed_scale_left scalar tail
      have replaceTail : Equivalence.NamedEquivalent
          (CoherentNamed.add
            (CoherentNamed.mul scalar (values 0))
            (sumNamed scaledTail)).name
          (CoherentNamed.add
            (CoherentNamed.mul scalar (values 0))
            (CoherentNamed.mul scalar tailSum)).name :=
        Congruence.coherentAdd_respects
          (CoherentNamed.mul scalar (values 0))
          (CoherentNamed.mul scalar (values 0))
          (sumNamed scaledTail)
          (CoherentNamed.mul scalar tailSum)
          (Equivalence.NamedEquivalent.refl _) tailEquivalent
      change Equivalence.NamedEquivalent
        (CoherentNamed.add
          (CoherentNamed.mul scalar (values 0))
          (sumNamed scaledTail)).name
        (CoherentNamed.mul scalar
          (CoherentNamed.add (values 0) tailSum)).name
      exact Equivalence.NamedEquivalent.trans replaceTail
        (Equivalence.NamedEquivalent.symm
          (Arithmetic.Distributive.coherentMul_add_left scalar (values 0) tailSum))

/-- Integral matrix action commutes with coherent scalar multiplication up to vector equivalence.

Each original row keeps its two coefficient terms; pointwise product and finite-sum equivalences move the same retained
scalar outside the row sum. -/
def matrixAction_scale (matrix : IntegralMatrix) (scalar : Coherent.CoherentNamed)
    (values : RawPeriodVector) :
    VectorEquivalent (Action.matrixAction matrix (scaleVector scalar values))
      (scaleVector scalar (Action.matrixAction matrix values)) := by
  intro row
  let terms := fun column : Fin 2 =>
    CoherentNamed.mul
      (integralNamedMatrix matrix row column) (values column)
  have moveScalar : Equivalence.NamedEquivalent
      (sumNamed fun column : Fin 2 =>
        CoherentNamed.mul
          (integralNamedMatrix matrix row column)
          (CoherentNamed.mul scalar (values column))).name
      (sumNamed fun column : Fin 2 =>
        CoherentNamed.mul scalar (terms column)).name :=
    sumNamed_respects _ _ fun column =>
      Laws.coherentMul_left_comm
        (integralNamedMatrix matrix row column)
        scalar (values column)
  change Equivalence.NamedEquivalent
    (Action.matrixAction matrix (scaleVector scalar values) row).name
    (CoherentNamed.mul scalar (Action.matrixAction matrix values row)).name
  rw [Action.matrixAction, matrixMul_apply]
  change Equivalence.NamedEquivalent
    (sumNamed fun column : Fin 2 =>
      CoherentNamed.mul
        (integralNamedMatrix matrix row column)
        (CoherentNamed.mul scalar (values column))).name
    (CoherentNamed.mul scalar (Action.matrixAction matrix values row)).name
  rw [Action.matrixAction, matrixMul_apply]
  exact Equivalence.NamedEquivalent.trans moveScalar
    (sumNamed_scale_left scalar terms)

/-- The coherent two-entry vector consisting of exact one followed by the retained ratio. -/
@[expose] def fractionalVector (tau : Coherent.CoherentNamed) : RawPeriodVector :=
  fun coordinate => if coordinate = 0 then CoherentNamed.Coherence.exact 1 else tau

/-- The first fractional-vector entry is exact one. -/
@[simp] theorem fractionalVector_zero (tau : Coherent.CoherentNamed) :
    fractionalVector tau 0 = CoherentNamed.Coherence.exact 1 := rfl

/-- The second fractional-vector entry is the original ratio. -/
@[simp] theorem fractionalVector_one (tau : Coherent.CoherentNamed) :
    fractionalVector tau 1 = tau := by
  unfold fractionalVector
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- Read one row of the integral matrix action on the retained fractional vector. -/
@[expose] def fractionalRow (matrix : IntegralMatrix) (tau : Coherent.CoherentNamed)
    (row : Fin 2) : Coherent.CoherentNamed :=
  Action.matrixAction matrix (fractionalVector tau) row

/-- Read the first transformed fractional-vector row as the denominator. -/
@[expose] def fractionalDenominator (matrix : IntegralMatrix) (tau : Coherent.CoherentNamed) :
    Coherent.CoherentNamed :=
  fractionalRow matrix tau 0

/-- Read the second transformed fractional-vector row as the numerator. -/
@[expose] def fractionalNumerator (matrix : IntegralMatrix) (tau : Coherent.CoherentNamed) :
    Coherent.CoherentNamed :=
  fractionalRow matrix tau 1

/-- Expand an integral matrix row into its two exact-cast coefficient products up to named equivalence.

The original ordered sum and coefficient entries are preserved, with geometric coefficient names compared to the exact
integer casts. -/
def matrixAction_row_two (matrix : IntegralMatrix) (values : RawPeriodVector) (row : Fin 2) :
    Equivalence.NamedEquivalent
      (Action.matrixAction matrix values row).name
      (CoherentNamed.add
        (CoherentNamed.mul
          (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 0))) (values 0))
        (CoherentNamed.mul
          (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 1))) (values 1))).name := by
  let terms := fun column : Fin 2 =>
    CoherentNamed.mul
      (integralNamedMatrix matrix row column) (values column)
  have exposeSum : Equivalence.NamedEquivalent
      (sumNamed terms).name
      (CoherentNamed.add (terms 0) (terms 1)).name := sumNamed_two terms
  have coefficientEquivalent : ∀ column : Fin 2,
      Equivalence.NamedEquivalent
        (integralNamedMatrix matrix row column).name
        (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row column))).name := by
    intro column
    rw [integralNamedMatrix_apply]
    exact Geometric.Coherent.Comparison.geometricExact_equivalent_exact _
  have replaceTerms : Equivalence.NamedEquivalent
      (CoherentNamed.add (terms 0) (terms 1)).name
      (CoherentNamed.add
        (CoherentNamed.mul
          (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 0))) (values 0))
        (CoherentNamed.mul
          (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 1))) (values 1))).name :=
    Congruence.coherentAdd_respects
      (terms 0)
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 0))) (values 0))
      (terms 1)
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 1))) (values 1))
      (Congruence.coherentMul_respects
        (integralNamedMatrix matrix row 0)
        (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 0)))
        (values 0) (values 0) (coefficientEquivalent 0)
        (Equivalence.NamedEquivalent.refl (values 0).name))
      (Congruence.coherentMul_respects
        (integralNamedMatrix matrix row 1)
        (CoherentNamed.Coherence.exact (Cast.integralGaussian (matrix row 1)))
        (values 1) (values 1) (coefficientEquivalent 1)
        (Equivalence.NamedEquivalent.refl (values 1).name))
  rw [Action.matrixAction, matrixMul_apply]
  change Equivalence.NamedEquivalent (sumNamed terms).name _
  exact Equivalence.NamedEquivalent.trans exposeSum replaceTerms

/-- Apply an integral fractional transformation using the supplied prepared denominator.

The numerator is multiplied by the reciprocal of that exact prepared name and its retained apartness witness;
denominator preparation remains explicit input. -/
@[expose] def fractionalLinear (matrix : IntegralMatrix) (tau : Coherent.CoherentNamed)
    (preparation : Division.Prepared.DenominatorPreparation (fractionalDenominator matrix tau)) :
    Coherent.CoherentNamed :=
  CoherentNamed.mul
    (fractionalNumerator matrix tau)
    (CoherentNamed.div
      (CoherentNamed.Coherence.exact 1)
      preparation.prepared preparation.apart)

/-- The prepared denominator times its fractional transformation is equivalent to the original numerator.

Cancellation uses the same denominator preparation and apartness witness that constructed the reciprocal, preserving its
actual executable name. -/
def prepared_denominator_mul_fractionalLinear
    (matrix : IntegralMatrix) (tau : Coherent.CoherentNamed)
    (preparation : Division.Prepared.DenominatorPreparation (fractionalDenominator matrix tau)) :
    Equivalence.NamedEquivalent
      (CoherentNamed.mul preparation.prepared (fractionalLinear matrix tau preparation)).name
      (fractionalNumerator matrix tau).name := by
  let denominator := preparation.prepared
  let numerator := fractionalNumerator matrix tau
  let reciprocal := CoherentNamed.div
    (CoherentNamed.Coherence.exact 1) denominator preparation.apart
  let reciprocalDenominator := CoherentNamed.mul reciprocal denominator
  let one := CoherentNamed.Coherence.exact 1
  have rearrange : Equivalence.NamedEquivalent
      (CoherentNamed.mul denominator (CoherentNamed.mul numerator reciprocal)).name
      (CoherentNamed.mul numerator reciprocalDenominator).name := by
    let numeratorReciprocal := CoherentNamed.mul numerator reciprocal
    apply Equivalence.NamedEquivalent.trans
    · simpa only [numeratorReciprocal, CoherentNamed.mul] using
        Laws.coherentMul_comm denominator numeratorReciprocal
    · simpa only [numeratorReciprocal, reciprocalDenominator, CoherentNamed.mul] using
        Laws.coherentMul_assoc numerator reciprocal denominator
  have cancel : Equivalence.NamedEquivalent reciprocalDenominator.name one.name := by
    simpa only [reciprocalDenominator, reciprocal, one, CoherentNamed.mul] using
      Division.Cancellation.reciprocal_mul_cancel denominator preparation.apart
  change Equivalence.NamedEquivalent
    (CoherentNamed.mul denominator (CoherentNamed.mul numerator reciprocal)).name
    numerator.name
  exact Equivalence.NamedEquivalent.trans rearrange
    (Equivalence.NamedEquivalent.trans
      (Congruence.coherentMul_respects numerator numerator
        reciprocalDenominator one
        (Equivalence.NamedEquivalent.refl numerator.name) cancel)
      (Arithmetic.Mul.coherentMul_one_right numerator))

/-- The original denominator times the prepared fractional transformation is equivalent to the numerator. -/
def denominator_mul_fractionalLinear
    (matrix : IntegralMatrix) (tau : Coherent.CoherentNamed)
    (preparation : Division.Prepared.DenominatorPreparation (fractionalDenominator matrix tau)) :
    Equivalence.NamedEquivalent
      (CoherentNamed.mul (fractionalDenominator matrix tau)
        (fractionalLinear matrix tau preparation)).name
      (fractionalNumerator matrix tau).name :=
  Equivalence.NamedEquivalent.trans
    (Congruence.coherentMul_respects
      (fractionalDenominator matrix tau) preparation.prepared
      (fractionalLinear matrix tau preparation)
      (fractionalLinear matrix tau preparation) preparation.equivalent
      (Equivalence.NamedEquivalent.refl _))
    (prepared_denominator_mul_fractionalLinear matrix tau preparation)

end Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic
