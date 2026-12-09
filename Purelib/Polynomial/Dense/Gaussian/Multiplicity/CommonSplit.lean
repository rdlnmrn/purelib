module
meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Polynomial.Dense.Gaussian.Coprime.Basic
import Purelib.Polynomial.Dense.Gaussian.Coprime.Decision
import Purelib.Polynomial.Dense.Gaussian.Coprime.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Coprime.Factors
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Basic
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Factors
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Part
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.GCD

open Purelib.Polynomial.Dense.Gaussian.Coprime.Basic (CoprimeCertificate)
open Purelib.Polynomial.Dense.Gaussian.Factorization.Identity (ProductIdentity)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Basic (Factor)

open Purelib.Polynomial

section
@[expose] public section

/-!
# Finite multiplicity basis for general polynomials

The recursive derivative-gcd preprocessing returns squarefree occurrences.
Different composite occurrences may overlap.  This module refines such
overlaps by finite pairwise gcd computations.  Every split retains explicit
squarefree and coprimality certificates, so later isolation can run once per
distinct positive-degree basis factor and attach its exact occurrence count.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Multiplicity

set_option genInjectivity false in
/-- One certified residual factor of a squarefree input relative to a retained common factor. -/
structure CommonSplitSide (input common : Factor) where
  /-- The normalized nonzero squarefree residual factor of the input. -/
  remainder : Squarefree.Part
  /-- The finite coefficient identity factoring the input through the common factor and this residual. -/
  factorization : ProductIdentity input.polynomial common.polynomial remainder.polynomial
  /-- The common factor and this residual have a retained coprimality certificate. -/
  commonCoprime : CoprimeCertificate common.polynomial remainder.polynomial
  /-- The degrees of the common factor and this residual sum to the original input degree. -/
  degreeSum : common.polynomial.natDegree + remainder.polynomial.natDegree = input.polynomial.natDegree

set_option genInjectivity false in
/-- One nonconstant gcd split of two squarefree factors.  The common factor,
both residual factors, and all three relevant coprimality certificates are
kept explicitly. -/
structure CommonSplit (left right : Factor) where
  /-- The retained nonconstant squarefree common factor. -/
  common : Factor
  /-- The certified residual factor and factorization data for the left input. -/
  leftSide : CommonSplitSide left common
  /-- The certified residual factor and factorization data for the right input. -/
  rightSide : CommonSplitSide right common
  /-- The two retained residual factors have a coprimality certificate. -/
  remaindersCoprime : CoprimeCertificate leftSide.remainder.polynomial rightSide.remainder.polynomial

constructive_injectivity CommonSplit

namespace CommonSplit

/-- The normalized nonzero squarefree residual factor of the left input. -/
abbrev leftRemainder {left right : Factor} (split : CommonSplit left right) : Squarefree.Part :=
  split.leftSide.remainder

/-- The normalized nonzero squarefree residual factor of the right input. -/
abbrev rightRemainder {left right : Factor} (split : CommonSplit left right) : Squarefree.Part :=
  split.rightSide.remainder

/-- The finite coefficient identity factoring the left input through the common factor and left residual. -/
theorem leftFactorization {left right : Factor} (split : CommonSplit left right) :
    ProductIdentity left.polynomial split.common.polynomial split.leftRemainder.polynomial :=
  split.leftSide.factorization

/-- The finite coefficient identity factoring the right input through the common factor and right residual. -/
theorem rightFactorization {left right : Factor} (split : CommonSplit left right) :
    ProductIdentity right.polynomial split.common.polynomial split.rightRemainder.polynomial :=
  split.rightSide.factorization

/-- The common factor and left residual have a retained coprimality certificate. -/
abbrev commonLeftCoprime {left right : Factor} (split : CommonSplit left right) :
    CoprimeCertificate split.common.polynomial split.leftRemainder.polynomial :=
  split.leftSide.commonCoprime

/-- The common factor and right residual have a retained coprimality certificate. -/
abbrev commonRightCoprime {left right : Factor} (split : CommonSplit left right) :
    CoprimeCertificate split.common.polynomial split.rightRemainder.polynomial :=
  split.rightSide.commonCoprime

/-- The degrees of the common factor and left residual sum to the original left degree. -/
theorem leftDegreeSum {left right : Factor} (split : CommonSplit left right) :
    split.common.polynomial.natDegree + split.leftRemainder.polynomial.natDegree =
      left.polynomial.natDegree :=
  split.leftSide.degreeSum

/-- The degrees of the common factor and right residual sum to the original right degree. -/
theorem rightDegreeSum {left right : Factor} (split : CommonSplit left right) :
    split.common.polynomial.natDegree + split.rightRemainder.polynomial.natDegree =
      right.polynomial.natDegree :=
  split.rightSide.degreeSum

/-- Turn the displayed nonconstant gcd of two squarefree factors into the
fully certified three-way split. -/
def commonSplit
    (left right : Factor)
    (common : Coprime.Decision.NonconstantCommonDivisor
      left.polynomial right.polynomial) :
    CommonSplit left right := by
  let divisor := common.divisor
  let leftRemainder := common.leftFactor
  let rightRemainder := common.rightFactor
  have leftFactorization :
      ProductIdentity left.polynomial divisor leftRemainder := by
    apply Factorization.Identity.factorizationOfCandidateEvals
    intro point _
    exact common.leftIdentity point
  have rightFactorization :
      ProductIdentity right.polynomial divisor rightRemainder := by
    apply Factorization.Identity.factorizationOfCandidateEvals
    intro point _
    exact common.rightIdentity point
  have leftRemainderNonzero : leftRemainder.isZero = false :=
    Factorization.Identity.right_isZero_false
      left.nonzero left.normalized leftFactorization
  have rightRemainderNonzero : rightRemainder.isZero = false :=
    Factorization.Identity.right_isZero_false
      right.nonzero right.normalized rightFactorization
  have divisorSquarefree : SquarefreeCertificate divisor :=
    Squarefree.Factors.leftFactorSquarefree
      left.squarefree common.nonzero leftFactorization
  have leftRemainderSquarefree : SquarefreeCertificate leftRemainder :=
    Squarefree.Factors.rightFactorSquarefree
      left.squarefree leftRemainderNonzero leftFactorization
  have rightRemainderSquarefree : SquarefreeCertificate rightRemainder :=
    Squarefree.Factors.rightFactorSquarefree
      right.squarefree rightRemainderNonzero rightFactorization
  let commonFactor : Factor :=
    { polynomial := divisor
      normalized := common.result.normalized
      nonzero := common.nonzero
      degreePositive := common.positiveDegree
      squarefree := divisorSquarefree }
  let leftPart : Squarefree.Part :=
    { polynomial := leftRemainder
      normalized := common.result.pFactorNormalized
      nonzero := leftRemainderNonzero
      squarefree := leftRemainderSquarefree }
  let rightPart : Squarefree.Part :=
    { polynomial := rightRemainder
      normalized := common.result.qFactorNormalized
      nonzero := rightRemainderNonzero
      squarefree := rightRemainderSquarefree }
  have commonLeftCoprime :
      CoprimeCertificate divisor leftRemainder :=
    Coprime.Factors.factorsCoprime
      left.squarefree common.nonzero leftFactorization
  have commonRightCoprime :
      CoprimeCertificate divisor rightRemainder :=
    Coprime.Factors.factorsCoprime
      right.squarefree common.nonzero rightFactorization
  have remaindersCoprime :
      CoprimeCertificate leftRemainder rightRemainder :=
    Coprime.Evaluation.coprimeCertificateOfIdentity
      leftRemainder rightRemainder (Or.inl leftRemainderNonzero)
        common.result.factorLeft common.result.factorRight
          common.result.factorIdentity
  exact
    { common := commonFactor
      leftSide :=
        { remainder := leftPart
          factorization := leftFactorization
          commonCoprime := commonLeftCoprime
          degreeSum :=
            Factorization.Identity.factor_natDegree_add
              left.nonzero left.normalized common.nonzero leftRemainderNonzero
                leftFactorization }
      rightSide :=
        { remainder := rightPart
          factorization := rightFactorization
          commonCoprime := commonRightCoprime
          degreeSum :=
            Factorization.Identity.factor_natDegree_add
              right.nonzero right.normalized common.nonzero rightRemainderNonzero
                rightFactorization }
      remaindersCoprime := remaindersCoprime }

end CommonSplit

end Purelib.Polynomial.Dense.Gaussian.Multiplicity

end
