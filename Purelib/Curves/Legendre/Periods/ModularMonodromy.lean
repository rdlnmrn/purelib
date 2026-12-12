module

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Fin
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
public import Purelib.Approximation.Gaussian.Division.Cancellation
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Apart
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Vector.Operational.Basic
public import Purelib.Approximation.Matrix.Operational.Integral.Action
import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Legendre.Periods.Fibre
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words

public import Purelib.Curves.Legendre.Monodromy
import Purelib.Curves.Legendre.Paths
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_respects
)

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

open Purelib.LinearAlgebra.Matrix

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Matrix.Operational.Integral

open Purelib.Curves.Legendre

open Purelib.Approximation.Gaussian.Name.Coherent

@[expose] public section

/-!
# Finite normalized modular operations for the Legendre family

In genus one the finite Riemann-period package supplies the normalized
productive name `tau = A⁻¹B`.  This module develops the finite homogeneous
matrix algebra and apartness-certified fractional-linear operations used by
the dual period-monodromy interface.  It does not assert equality between
periods on different fibres.

No completed period, analytic quotient, or global upper-half-plane point is
introduced.
-/

namespace Purelib.Curves.Legendre.Periods.ModularMonodromy

open Purelib.Curves.Hyperelliptic.Integration.LegendreGaussManin
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScaledInverseCertificate
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic (
  sumNamed_one scaleVector fractionalVector fractionalRow fractionalDenominator
  fractionalNumerator matrixAction_row_two fractionalLinear
  prepared_denominator_mul_fractionalLinear)

open Purelib.Data.Rat in
/-- The rational coordinate carrier for the retained Legendre period data. -/
abbrev Coordinate := Fraction.Rational
open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier of the Legendre parameter. -/
abbrev Gaussian := Basic.Canonical
/-- The original two-dimensional integral monodromy matrix carrier. -/
abbrev IntegralMatrix := Basic.IntegralMatrix
/-- The original two-entry coherent Gaussian period vector. -/
abbrev RawPeriodVector := Approximation.Gaussian.Vector.Operational.Basic.RawPeriodVector
/-- Pointwise named equivalence of the original period vectors. -/
abbrev VectorEquivalent := Approximation.Gaussian.Vector.Operational.Basic.VectorEquivalent
/-- The original executable apartness certificate for a Gaussian name. -/
abbrev Apart := Basic.Named.Apart
open Purelib.Curves.Hyperelliptic.Periods in
/-- The retained positive lower certificate for a one-by-one A-period entry. -/
abbrev OneByOneLower :=
  OneByOneEntryCandidateLowerCertificate

/-- A two-element finite index is zero or one. -/
private theorem finTwo_cases (coordinate : Fin 2) :
    coordinate = 0 ∨ coordinate = 1 := by
  rcases coordinate with ⟨value, bound⟩
  cases value with
  | zero => exact Or.inl rfl
  | succ value =>
      cases value with
      | zero => exact Or.inr rfl
      | succ value =>
          have impossible : False := by omega0
          exact False.elim impossible

/-! ## Small finite operational algebra -/

open Purelib.Approximation.Gaussian in
/-- One-by-one named matrix multiplication is equivalent to the single entry product. -/
public def matrixMul_one (left right : NamedMatrix 1) :
    Equivalence.NamedEquivalent (matrixMul left right 0 0).name
      (CoherentNamed.mul
        (left 0 0) (right 0 0)).name := by
  rw [matrixMul_apply]
  simpa only using sumNamed_one (fun middle : Fin 1 =>
    CoherentNamed.mul
      (left 0 middle) (right middle 0))

open Purelib in
/-- Normalized genus-one fibre data with an explicit A-period lower certificate.

The retained frame fixes the original curve; its normalized period data and one-by-one A-entry lower bound retain the
same matrix owner. -/
structure NormalizedFibreData {parameter : Gaussian}
    (frame : Paths.Frame parameter) where
  /-- The normalized period data of the curve fixed by the original Legendre frame. -/ normalized : NormalizedPeriodData
    (Periods.Fibre.frameCurve frame)
  /-- The retained strictly positive lower bound for that normalized data's original A-entry. -/ aPeriodLower :
    OneByOneLower normalized.toPeriodData.aMatrix

constructive_injectivity NormalizedFibreData

namespace NormalizedFibreData

section
open Purelib
/-- Read the original unnormalized period data of the retained Legendre fibre. -/
def toFibreData {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Periods.Fibre.FibreData frame where
  periods := data.normalized.toPeriodData

/-- Read the unique original A-period entry of the normalized fibre. -/
def aPeriod {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Coherent.CoherentNamed :=
  data.normalized.toPeriodData.aMatrix 0 0

/-- Read the unique original B-period entry of the normalized fibre. -/
def bPeriod {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Coherent.CoherentNamed :=
  data.normalized.toPeriodData.bMatrix 0 0

/-- Read the unique normalized period ratio from the retained fibre data. -/
def ratio {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Coherent.CoherentNamed :=
  data.normalized.omega 0 0

/-- The first raw fibre period is exactly its retained A-period. -/
@[simp] theorem rawPeriods_zero {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) :
    data.toFibreData.rawPeriods 0 = data.aPeriod := rfl

/-- The second raw fibre period is exactly its retained B-period. -/
@[simp] theorem rawPeriods_one {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) :
    data.toFibreData.rawPeriods 1 = data.bPeriod := by
  unfold toFibreData Periods.Fibre.FibreData.rawPeriods
    Periods.Fibre.FibreData.rawRefinement bPeriod
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rfl

end

open Purelib.Approximation.Gaussian in
open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Periods in
/-- Multiplying the original genus-one A-period by the normalized ratio recovers the B-period up to named equivalence.

The proof retains the scaled inverse's adjugate and apart scalar, reduces the one-by-one matrix products, and cancels
that exact reciprocal witness. -/
def normalized_a_mul_ratio {curve :
    Basic.HyperellipticCurve 1}
    (normalized : NormalizedPeriodData curve) :
    Equivalence.NamedEquivalent
      (CoherentNamed.mul
        (normalized.toPeriodData.aMatrix 0 0)
        (normalized.omega 0 0)).name
      (normalized.toPeriodData.bMatrix 0 0).name := by
  let periods := normalized.toPeriodData
  let inverse := normalized.aInverse
  let a := periods.aMatrix 0 0
  let b := periods.bMatrix 0 0
  let adjugate := inverse.adjugate 0 0
  let scalar := inverse.scalar
  let reciprocal := inverseScalar inverse
  let numerator := matrixMul inverse.adjugate periods.bMatrix 0 0
  have numeratorProduct : Equivalence.NamedEquivalent numerator.name
      (CoherentNamed.mul adjugate b).name := by
    change Equivalence.NamedEquivalent
      (matrixMul inverse.adjugate periods.bMatrix 0 0).name
      (CoherentNamed.mul
        (inverse.adjugate 0 0) (periods.bMatrix 0 0)).name
    exact matrixMul_one inverse.adjugate periods.bMatrix
  have aAdjugate : Equivalence.NamedEquivalent
      (CoherentNamed.mul a adjugate).name scalar.name := by
    have direct := matrixMul_one periods.aMatrix inverse.adjugate
    have identity := inverse.right_identity 0 0
    have matrixToScalar : Equivalence.NamedEquivalent
        (matrixMul periods.aMatrix inverse.adjugate 0 0).name scalar.name := by
      rw [scaleIdentity_apply, ite_eq_left rfl] at identity
      exact identity
    exact Equivalence.NamedEquivalent.trans
      (Equivalence.NamedEquivalent.symm (by
        change Equivalence.NamedEquivalent
          (matrixMul periods.aMatrix inverse.adjugate 0 0).name
          (CoherentNamed.mul
            (periods.aMatrix 0 0) (inverse.adjugate 0 0)).name at direct
        exact direct)) matrixToScalar
  have exposeNumerator : Equivalence.NamedEquivalent
      (CoherentNamed.mul a
        (CoherentNamed.mul numerator reciprocal)).name
      (CoherentNamed.mul a
        (CoherentNamed.mul
          (CoherentNamed.mul adjugate b)
          reciprocal)).name :=
    Congruence.coherentMul_respects a a
      (CoherentNamed.mul numerator reciprocal)
      (CoherentNamed.mul
        (CoherentNamed.mul adjugate b) reciprocal)
      (Equivalence.NamedEquivalent.refl a.name)
      (Congruence.coherentMul_respects numerator
        (CoherentNamed.mul adjugate b)
        reciprocal reciprocal numeratorProduct
        (Equivalence.NamedEquivalent.refl reciprocal.name))
  have rearrange : Equivalence.NamedEquivalent
      (CoherentNamed.mul a
        (CoherentNamed.mul
          (CoherentNamed.mul adjugate b)
          reciprocal)).name
      (CoherentNamed.mul
        (CoherentNamed.mul a adjugate)
        (CoherentNamed.mul reciprocal b)).name := by
    let adjugateB := CoherentNamed.mul adjugate b
    let bReciprocal := CoherentNamed.mul b reciprocal
    let reciprocalB := CoherentNamed.mul reciprocal b
    have innerAssociate : Equivalence.NamedEquivalent
        (CoherentNamed.mul adjugateB reciprocal).name
        (CoherentNamed.mul adjugate
          bReciprocal).name := by
      simpa only [adjugateB, bReciprocal,
        CoherentNamed.mul] using
        Laws.coherentMul_assoc adjugate b reciprocal
    have exposeInner : Equivalence.NamedEquivalent
        (CoherentNamed.mul a
          (CoherentNamed.mul adjugateB
            reciprocal)).name
        (CoherentNamed.mul a
          (CoherentNamed.mul adjugate
            bReciprocal)).name :=
      Congruence.coherentMul_respects a a
        (CoherentNamed.mul adjugateB reciprocal)
        (CoherentNamed.mul adjugate bReciprocal)
        (Equivalence.NamedEquivalent.refl a.name)
        innerAssociate
    have exposeAAdjugate : Equivalence.NamedEquivalent
        (CoherentNamed.mul a
          (CoherentNamed.mul adjugate
            bReciprocal)).name
        (CoherentNamed.mul
          (CoherentNamed.mul a adjugate)
          bReciprocal).name := by
      exact Equivalence.NamedEquivalent.symm (by
        simpa only [bReciprocal,
          CoherentNamed.mul] using
          Laws.coherentMul_assoc
            a adjugate bReciprocal)
    have swapTail : Equivalence.NamedEquivalent bReciprocal.name reciprocalB.name := by
      simpa only [bReciprocal, reciprocalB,
        CoherentNamed.mul] using
        Laws.coherentMul_comm b reciprocal
    have replaceTail : Equivalence.NamedEquivalent
        (CoherentNamed.mul
          (CoherentNamed.mul a adjugate)
          bReciprocal).name
        (CoherentNamed.mul
          (CoherentNamed.mul a adjugate)
          reciprocalB).name :=
      Congruence.coherentMul_respects
        (CoherentNamed.mul a adjugate)
        (CoherentNamed.mul a adjugate)
        bReciprocal reciprocalB
        (Equivalence.NamedEquivalent.refl _) swapTail
    exact Equivalence.NamedEquivalent.trans exposeInner
      (Equivalence.NamedEquivalent.trans exposeAAdjugate
        replaceTail)
  have replaceAdjugate : Equivalence.NamedEquivalent
      (CoherentNamed.mul
        (CoherentNamed.mul a adjugate)
        (CoherentNamed.mul reciprocal b)).name
      (CoherentNamed.mul scalar
        (CoherentNamed.mul reciprocal b)).name :=
    Congruence.coherentMul_respects
      (CoherentNamed.mul a adjugate) scalar
      (CoherentNamed.mul reciprocal b)
      (CoherentNamed.mul reciprocal b)
      aAdjugate (Equivalence.NamedEquivalent.refl _)
  have cancelScalar : Equivalence.NamedEquivalent
      (CoherentNamed.mul scalar
        (CoherentNamed.mul reciprocal b)).name
      b.name := by
    apply Equivalence.NamedEquivalent.trans
    · exact Equivalence.NamedEquivalent.symm
        (Laws.coherentMul_assoc scalar reciprocal b)
    · let scalarReciprocal :=
        CoherentNamed.mul scalar reciprocal
      have scalarReciprocalOne : Equivalence.NamedEquivalent scalarReciprocal.name
          (CoherentNamed.Coherence.exact 1).name :=
        Equivalence.NamedEquivalent.trans
          (show Equivalence.NamedEquivalent scalarReciprocal.name
              (CoherentNamed.mul reciprocal scalar).name from
            by
                simpa only [scalarReciprocal, CoherentNamed.mul]
                  using Laws.coherentMul_comm scalar reciprocal)
          (by
            have cancel :=
              Division.Cancellation.reciprocal_mul_cancel
                scalar inverse.scalarApart
            simpa only [reciprocal, scalar,
              inverseScalar,
              CoherentNamed.mul] using cancel)
      change Equivalence.NamedEquivalent
        (CoherentNamed.mul scalarReciprocal b).name
        b.name
      exact Equivalence.NamedEquivalent.trans
        (Congruence.coherentMul_respects scalarReciprocal
          (CoherentNamed.Coherence.exact 1) b b
          scalarReciprocalOne
          (Equivalence.NamedEquivalent.refl b.name))
        (Arithmetic.Mul.coherentMul_one_left b)
  change Equivalence.NamedEquivalent
    (CoherentNamed.mul a
      (CoherentNamed.mul numerator reciprocal)).name
    b.name
  exact Equivalence.NamedEquivalent.trans exposeNumerator
    (Equivalence.NamedEquivalent.trans rearrange
      (Equivalence.NamedEquivalent.trans replaceAdjugate
        cancelScalar))

section
open Purelib
open Purelib.Approximation.Gaussian
/-- The retained fibre's A-period times its normalized ratio is equivalent to its B-period. -/
def a_mul_ratio {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) :
    Equivalence.NamedEquivalent
      (CoherentNamed.mul data.aPeriod data.ratio).name
      data.bPeriod.name :=
  normalized_a_mul_ratio data.normalized

/-! The direct finite lower certificate prepares a cancellable synchronized
view of the raw `A` period. -/

/-- The coherent approximation obtained by sampling the original A-period name. -/
def sampledAPeriod {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Coherent.CoherentNamed :=
  CoherentNamed.ofApproximation
    (Sampling.approximation data.aPeriod.name)

/-- The retained A-period lower bound controls every possible value of its sampled process. -/
def sampledAPossibleApart {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) :
    Process.Apart.Possible.PossibleApart data.sampledAPeriod.name.process where
  lowerSq := data.aPeriodLower.lowerSq
  positive := data.aPeriodLower.positive
  lower := by
    intro state value possible
    change (Sampling.approximation data.aPeriod.name).Possible
      state value at possible
    rcases possible with ⟨later, _order, rfl⟩
    exact data.aPeriodLower.sample_lower later

/-- Prepare the sampled A-period with its retained possible-value apartness certificate. -/
def preparedAPeriod {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Coherent.CoherentNamed :=
  CoherentNamed.apartify data.sampledAPeriod
    data.sampledAPossibleApart

/-- Read the executable apartness certificate of the prepared A-period. -/
def preparedAPeriodApart {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) : Apart data.preparedAPeriod.name where
  certificate := Process.Apart.Preparation.apartifyApart data.sampledAPossibleApart

/-- The original A-period is equivalent to its sampled and apartness-prepared name. -/
def aPeriod_equivalent_prepared {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) :
    Equivalence.NamedEquivalent data.aPeriod.name data.preparedAPeriod.name :=
  Equivalence.NamedEquivalent.trans
    (Sequence.Name.Equivalence.named_toSamplingNamed data.aPeriod.name)
    (CoherentNamed.apartifyEquivalent
      data.sampledAPeriod data.sampledAPossibleApart)

end

end NormalizedFibreData

/-! ## Matrix action on a normalized column -/

open Purelib in
open Purelib.Approximation.Gaussian in
open Purelib.Data in
/-- The original fibre period vector equals A-period times its normalized ratio vector up to named equivalence. -/
def NormalizedFibreData.raw_normalized {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (data : NormalizedFibreData frame) :
    VectorEquivalent data.toFibreData.rawPeriods
      (scaleVector data.aPeriod (fractionalVector data.ratio)) := by
  intro coordinate
  refine Fin.casesByRecursion ?_ (fun tail => Fin.casesByRecursion ?_
    (fun impossible => _root_.Fin.elim0 impossible) tail) coordinate
  · exact (Equivalence.NamedEquivalent.symm
      (Arithmetic.Mul.coherentMul_one_right data.aPeriod) :
      Equivalence.NamedEquivalent
        (data.toFibreData.rawPeriods (0 : Fin (1 + 1))).name
        ((scaleVector data.aPeriod (fractionalVector data.ratio)) (0 : Fin (1 + 1))).name)
  · exact (Equivalence.NamedEquivalent.symm data.a_mul_ratio :
      Equivalence.NamedEquivalent
        (data.toFibreData.rawPeriods (Fin.succ (0 : Fin (0 + 1)))).name
        ((scaleVector data.aPeriod (fractionalVector data.ratio))
          (Fin.succ (0 : Fin (0 + 1)))).name)

section
open Purelib
open Purelib.Approximation.Gaussian
/-- The standard loop around one has fractional denominator equivalent to exact one. -/
def one_denominator_one (tau : Coherent.CoherentNamed) :
    Equivalence.NamedEquivalent
      (fractionalDenominator Monodromy.oneMatrix tau).name
      (CoherentNamed.Coherence.exact 1).name := by
  let one := CoherentNamed.Coherence.exact 1
  let zero := CoherentNamed.Coherence.exact 0
  have expanded := matrixAction_row_two
    Monodromy.oneMatrix (fractionalVector tau) 0
  change Equivalence.NamedEquivalent
    (fractionalDenominator Monodromy.oneMatrix tau).name
    (CoherentNamed.add
      (CoherentNamed.mul one one)
      (CoherentNamed.mul zero tau)).name at expanded
  have simplifyTerms : Equivalence.NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.mul one one)
        (CoherentNamed.mul zero tau)).name
      (CoherentNamed.add one zero).name :=
    Congruence.coherentAdd_respects
      (CoherentNamed.mul one one) one
      (CoherentNamed.mul zero tau) zero
      (Arithmetic.Mul.coherentMul_one_right one)
      (Arithmetic.Mul.coherentMul_zero_left tau)
  exact Equivalence.NamedEquivalent.trans expanded
    (Equivalence.NamedEquivalent.trans simplifyTerms
      (Arithmetic.Add.coherentAdd_zero_right one))

/-- The standard loop around one has numerator equivalent to two plus the retained ratio. -/
def one_numerator_two_add (tau : Coherent.CoherentNamed) :
    Equivalence.NamedEquivalent
      (fractionalNumerator Monodromy.oneMatrix tau).name
      (CoherentNamed.add
        (CoherentNamed.Coherence.exact 2) tau).name := by
  let one := CoherentNamed.Coherence.exact 1
  let two := CoherentNamed.Coherence.exact 2
  have expanded := matrixAction_row_two
    Monodromy.oneMatrix (fractionalVector tau) 1
  change Equivalence.NamedEquivalent
    (fractionalNumerator Monodromy.oneMatrix tau).name
    (CoherentNamed.add
      (CoherentNamed.mul two one)
      (CoherentNamed.mul one tau)).name at expanded
  exact Equivalence.NamedEquivalent.trans expanded
    (Congruence.coherentAdd_respects
      (CoherentNamed.mul two one) two
      (CoherentNamed.mul one tau) tau
      (Arithmetic.Mul.coherentMul_one_right two)
      (Arithmetic.Mul.coherentMul_one_left tau))

end

open Purelib.Approximation.Gaussian in
/-- Add exact two to the retained coherent period ratio. -/
def oneAffineTransform (tau : Coherent.CoherentNamed) :
  Coherent.CoherentNamed :=
  CoherentNamed.add
    (CoherentNamed.Coherence.exact 2) tau

/-! ## Standard productive transformations -/

section
open Purelib
/-- The fractional denominator for the standard loop around zero. -/
def standardZeroDenominator (tau : Coherent.CoherentNamed) :
  Coherent.CoherentNamed :=
  fractionalDenominator Monodromy.zeroMatrix
    tau

/-- The fractional denominator for the standard loop around one. -/
def standardOneDenominator (tau : Coherent.CoherentNamed) :
  Coherent.CoherentNamed :=
  fractionalDenominator Monodromy.oneMatrix
    tau

/-- The fractional denominator for the standard loop around infinity. -/
def standardInfinityDenominator (tau : Coherent.CoherentNamed) :
  Coherent.CoherentNamed :=
  fractionalDenominator Monodromy.infinityMatrix
    tau

end

section
open Purelib.Approximation.Gaussian
/-- A retained executable denominator preparation for the standard loop around zero. -/
def StandardZeroPreparation (tau : Coherent.CoherentNamed) : Type 1 :=
  Division.Prepared.DenominatorPreparation (standardZeroDenominator tau)

/-- A retained executable denominator preparation for the standard loop around one. -/
def StandardOnePreparation (tau : Coherent.CoherentNamed) : Type 1 :=
  Division.Prepared.DenominatorPreparation (standardOneDenominator tau)

/-- A retained executable denominator preparation for the standard loop around infinity. -/
def StandardInfinityPreparation (tau : Coherent.CoherentNamed) : Type 1 :=
  Division.Prepared.DenominatorPreparation (standardInfinityDenominator tau)

end

section
open Purelib
open Purelib.Approximation.Gaussian
/-- Apply the standard zero-loop fractional transformation using its retained denominator preparation. -/
def zeroTransform {tau : Coherent.CoherentNamed}
    (preparation : StandardZeroPreparation tau) : Coherent.CoherentNamed := by
  change Division.Prepared.DenominatorPreparation
    (fractionalDenominator Monodromy.zeroMatrix tau)
      at preparation
  exact fractionalLinear Monodromy.zeroMatrix
    tau preparation

/-- Apply the standard one-loop fractional transformation using its retained denominator preparation. -/
def oneTransform {tau : Coherent.CoherentNamed}
    (preparation : StandardOnePreparation tau) : Coherent.CoherentNamed := by
  change Division.Prepared.DenominatorPreparation
    (fractionalDenominator Monodromy.oneMatrix tau)
      at preparation
  exact fractionalLinear Monodromy.oneMatrix
    tau preparation

/-- The prepared one-loop transformation is equivalent to adding two to the original ratio.

The result transports the retained denominator to exact one, cancels its prepared reciprocal, and retains the original
numerator equivalence. -/
def oneTransform_equivalent_affine {tau : Coherent.CoherentNamed}
    (preparation : StandardOnePreparation tau) :
    Equivalence.NamedEquivalent (oneTransform preparation).name
      (oneAffineTransform tau).name := by
  change Division.Prepared.DenominatorPreparation
    (fractionalDenominator Monodromy.oneMatrix tau)
      at preparation
  let one := CoherentNamed.Coherence.exact 1
  let transformed := fractionalLinear
    Monodromy.oneMatrix tau preparation
  let numerator := fractionalNumerator
    Monodromy.oneMatrix tau
  have onePrepared : Equivalence.NamedEquivalent one.name preparation.prepared.name :=
    Equivalence.NamedEquivalent.trans
      (Equivalence.NamedEquivalent.symm
        (one_denominator_one tau)) preparation.equivalent
  have scaled : Equivalence.NamedEquivalent
      (CoherentNamed.mul one transformed).name
      numerator.name :=
    Equivalence.NamedEquivalent.trans
      (Congruence.coherentMul_respects
        one preparation.prepared transformed transformed onePrepared
        (Equivalence.NamedEquivalent.refl transformed.name))
      (by
          simpa only [transformed, numerator, CoherentNamed.mul]
            using (prepared_denominator_mul_fractionalLinear Monodromy.oneMatrix tau preparation))
  change Equivalence.NamedEquivalent transformed.name (oneAffineTransform tau).name
  exact Equivalence.NamedEquivalent.trans
    (Equivalence.NamedEquivalent.symm
      (Arithmetic.Mul.coherentMul_one_left transformed))
    (Equivalence.NamedEquivalent.trans scaled
      (by
          simpa only [numerator, oneAffineTransform]
            using one_numerator_two_add tau))

/-- Apply the standard infinity-loop fractional transformation using its retained denominator preparation. -/
def infinityTransform {tau : Coherent.CoherentNamed}
    (preparation : StandardInfinityPreparation tau) : Coherent.CoherentNamed := by
  change Division.Prepared.DenominatorPreparation
    (fractionalDenominator Monodromy.infinityMatrix tau)
      at preparation
  exact fractionalLinear Monodromy.infinityMatrix
    tau preparation

end

open Purelib
/-- The infinity monodromy matrix is a two-sided inverse of the ordered one-times-zero product. -/
theorem infinity_inverse_combined :
    Multiplication.mul
        Monodromy.infinityMatrix
        (Multiplication.mul
          Monodromy.oneMatrix
          Monodromy.zeroMatrix) =
      Multiplication.identity ∧
    Multiplication.mul
        (Multiplication.mul
          Monodromy.oneMatrix
          Monodromy.zeroMatrix)
        Monodromy.infinityMatrix =
      Multiplication.identity :=
  ⟨Monodromy.explicit_loop_product_left,
    Monodromy.explicit_loop_product_right⟩

/-- The retained infinity and combined paths have mutually inverse integral word matrices. -/
theorem reversal_path_matrices {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (loops : Monodromy.StandardLoops frame) :
    Multiplication.mul
        (Topology.Knot.Braid.ThreeStrand.Integral.Words.wordMatrix
          loops.infinityPath.word)
        (Topology.Knot.Braid.ThreeStrand.Integral.Words.wordMatrix
          loops.combinedPath.word) = Multiplication.identity ∧
    Multiplication.mul
        (Topology.Knot.Braid.ThreeStrand.Integral.Words.wordMatrix
          loops.combinedPath.word)
        (Topology.Knot.Braid.ThreeStrand.Integral.Words.wordMatrix
          loops.infinityPath.word) = Multiplication.identity :=
  Monodromy.StandardLoops.reversePath_matrix_identities
    loops.combinedPath

end Purelib.Curves.Legendre.Periods.ModularMonodromy
