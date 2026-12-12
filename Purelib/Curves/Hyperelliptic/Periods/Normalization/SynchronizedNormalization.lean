module
import Purelib.Data.Fin
import Purelib.Data.Nat.Order
import Purelib.Algebra.Field.ExplicitField
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Geometric.Quotient
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Matrix
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Integration.Energy.Certificate
import Purelib.Curves.Hyperelliptic.Periods.Matrix.Positivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.LinearAlgebra.Matrix.Multiplication

import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScalarReciprocal
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Coherence.Basic
import Purelib.Approximation.Gaussian.Table.Basic
import Purelib.Approximation.Gaussian.Table.Reading
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Algebra.Field

open Purelib.Approximation.Gaussian

open Purelib.Data.Rat.Fraction.Order

public section

/-!
# Operational realization of synchronized period normalization

The persistent normalized period entries use stateful CCL arithmetic, while
the finite energy argument uses one equal-index Gaussian-rational calculation
of `A⁻¹B`.  This module connects those two presentations without introducing
a completed matrix.  Its basic tool is an equal-index geometric quotient with
an explicit positive lower bound on every displayed denominator sample.
-/

namespace Purelib.Curves.Hyperelliptic.Periods.Normalization.SynchronizedNormalization

open Purelib
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Sequence.Name
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Budget
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves
open Purelib.Curves.Hyperelliptic.Integration.Energy
open Purelib.Curves.Hyperelliptic.Periods.Matrix
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Inverse
open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScaledInverseCertificate

/-- Exact rational error bounds and comparison targets. -/
abbrev Coordinate := Fraction.Rational
/-- Exact Gaussian rational samples and matrix entries. -/
abbrev Gaussian := Data.Gaussian.Basic.Canonical
/-- A retained Gaussian sample sequence with finite quantitative approximation data. -/
abbrev Approximation := ApproximationData
/-- Operational equivalence of the two retained Gaussian approximation sequences. -/
abbrev Equivalent := Equivalence.Equivalent
/-- Operational equivalence of the retained named Gaussian quantities. -/
abbrev NamedEquivalent := Equivalence.NamedEquivalent
/-- A Gaussian name retaining its coherent sample realization. -/
abbrev CoherentNamed := Coherent.CoherentNamed
/-- A Gaussian sample sequence with retained geometric convergence bounds. -/
abbrev GeometricApproximation :=
  Geometric.GeometricApproximation

open Purelib.Approximation.Gaussian.Geometric.Quotient
  (SampleLower quotientApproximation quotientApproximation_sample
    geometricOfExact_sample)
open Purelib.Data.Gaussian.Basic.Canonical

/-! ## Synchronized normalization sources -/

/-- Equal-index numerator `adj(A)B` underlying one normalized period entry. -/
@[expose] def normalizationNumerator {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (row column : Fin genus) :
    GeometricApproximation :=
  geometricProductEntry (canonicalScaledInverse data.aMatrix).inverse
    (geometricMatrixOfNamed data.bMatrix) row column

/-- Equal-index fraction-free inverse scalar underlying normalization. -/
@[expose] def normalizationDenominator {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve) : GeometricApproximation :=
  (canonicalScaledInverse data.aMatrix).scalar

/-- The finite inverse-separation certificate is precisely a sample lower bound for the synchronized denominator stream.
-/
@[expose] def normalizationDenominatorLower {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix) :
    SampleLower
      (normalizationDenominator data) where
  lowerSq := inverseLower.lowerSq
  positive := inverseLower.positive
  sample_lower := inverseLower.sample_lower

/-- One raw equal-index normalized period entry, now carrying its own geometric refinement and boundedness data. -/
@[expose] def synchronizedEntryApproximation {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (row column : Fin genus) : GeometricApproximation :=
  quotientApproximation
    (normalizationNumerator data row column)
    (normalizationDenominator data)
    (normalizationDenominatorLower inverseLower)

/-- The raw equal-index quotient of the canonical numerator and denominator is literally the synchronized normalized
matrix entry. -/
theorem synchronizedEntry_core {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (row column : Fin genus) (index : Nat) :
    (normalizationNumerator data row
      column).sample index /
      (normalizationDenominator data).sample index
        =
      Certificate.synchronizedNormalizedMatrix data index
        row column := by
  have factors := canonicalScaledInverse_sample data.aMatrix index
  unfold normalizationNumerator normalizationDenominator Certificate.synchronizedNormalizedMatrix
    Certificate.synchronizedScaledInverse
  rw [geometricProductEntry_sample, sample_geometricMatrixOfNamed, factors.1, factors.2,
    Energy.divideGaussianMatrix_apply]

/-- The geometric normalization source displays literally the raw matrix entry used by the finite energy transport
argument at every index. -/
theorem synchronizedEntryApproximation_sample {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (row column : Fin genus) (index : Nat) :
    (synchronizedEntryApproximation data
      inverseLower row column).sample index =
      Certificate.synchronizedNormalizedMatrix data index
        row column := by
  rw [show (synchronizedEntryApproximation data
    inverseLower row column).sample
      index =
        (normalizationNumerator data row
          column).sample index /
          (normalizationDenominator data).sample
            index by rfl]
  exact synchronizedEntry_core data row column
    index

/-! ## Dropped sources for a certified tail anchor -/

/-- The certified tail anchor is a uniform sample lower bound for the dropped canonical denominator stream. -/
@[expose] def tailDenominatorLower {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : ScalarTailSeparationCertificate data.aMatrix) :
    SampleLower
      ((normalizationDenominator data).drop
      certificate.anchor) where
  lowerSq := certificate.lowerSq
  positive := certificate.lowerSq_positive
  sample_lower := by
    intro index
    rw [GeometricApproximation.drop_sample]
    exact (normalizationDenominator data).normSq_lower_of_anchor (Nat.le_add_right certificate.anchor index)

/-- One dropped equal-index normalized entry.

Its samples are the raw synchronized matrix at the shifted retained index. -/
@[expose] def droppedSynchronizedEntryApproximation {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (row column : Fin genus) : GeometricApproximation :=
  quotientApproximation
    ((normalizationNumerator data row column).drop
      certificate.anchor)
    ((normalizationDenominator data).drop
      certificate.anchor)
    (tailDenominatorLower certificate)

/-- The dropped normalization source displays the raw matrix entry at the shifted retained index. -/
theorem droppedSynchronizedEntryApproximation_sample {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (row column : Fin genus) (index : Nat) :
    (droppedSynchronizedEntryApproximation data
      certificate row column).sample
        index =
      Certificate.synchronizedNormalizedMatrix data
        (certificate.anchor + index) row column := by
  change (normalizationNumerator data row
    column).sample
        (certificate.anchor + index) /
      (normalizationDenominator data).sample
        (certificate.anchor + index) = _
  exact synchronizedEntry_core data row column
    (certificate.anchor + index)

/-- Persistent fraction-free matrix multiplication realizes the canonical equal-index `adj(A)B` numerator for any scaled
inverse presentation, since the adjugate is presentation-independent. -/
@[expose] def normalizationNumerator_equivalent_scaled {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (inverse : ScaledInverseCertificate data.aMatrix) (row column : Fin genus) :
    NamedEquivalent
      (matrixMul inverse.adjugate data.bMatrix row column).name
      (geometricNamed
        (normalizationNumerator data row
        column)).name := by
  let computed := canonicalScaledInverse data.aMatrix
  let bSource := geometricMatrixOfNamed data.bMatrix
  have equivalent := matrixMul_equivalent_geometricProduct
    inverse.adjugate data.bMatrix computed.inverse bSource
    (fun leftRow leftColumn => by
      simpa only [adjugate,
        canonicalAdjugate_apply, computed] using
        NamedEquivalent.refl
          (geometricNamed (computed.inverse leftRow leftColumn)).name)
    (fun rightRow rightColumn => by
      simpa only [bSource, geometricMatrixOfNamed_apply] using
        named_equivalent_geometricOfNamed
          (data.bMatrix rightRow rightColumn))
    row column
  simpa only [computed, bSource,
    normalizationNumerator] using equivalent

/-- Equal-index reciprocal of the anchor-dropped raw scalar stream. -/
@[expose] def droppedRawReciprocal {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : ScalarTailSeparationCertificate data.aMatrix) :
    GeometricApproximation :=
  quotientApproximation
    (GeometricApproximation.exact 1)
    ((normalizationDenominator data).drop
      certificate.anchor)
    (tailDenominatorLower certificate)

/-- Equal-index reciprocal using the unprepared raw scalar stream. -/
@[expose] def rawReciprocalApproximation {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix) :
    GeometricApproximation :=
  quotientApproximation
    (GeometricApproximation.exact 1)
    (normalizationDenominator data)
    (normalizationDenominatorLower inverseLower)

/-- The stateful reciprocal used by persistent normalization is operationally the equal-index reciprocal of the raw
fraction-free scalar stream. -/
@[expose] def inverseScalar_equivalent_rawReciprocal {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix) :
    NamedEquivalent
      (inverseScalar inverseLower.toScaledInverseCertificate).name
      (geometricNamed
        (rawReciprocalApproximation
        inverseLower)).name :=
  inverseScalar_equivalent_reciprocal inverseLower.toScaledInverseCertificate (normalizationDenominator data)
    (normalizationDenominatorLower inverseLower) inverseLower.toScaledInverseCertificate.canonicalScalarEquivalent

/-- The stateful reciprocal of a certified tail is operationally the equal-index reciprocal of the anchor-dropped raw
scalar stream. -/
@[expose] def tailInverseScalar_equivalent_droppedRawReciprocal {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (certificate : ScalarTailSeparationCertificate data.aMatrix) :
    NamedEquivalent
      (inverseScalar certificate.toScaledInverseCertificate).name
      (geometricNamed
        (droppedRawReciprocal certificate)).name :=
  let source := normalizationDenominator data
  inverseScalar_equivalent_reciprocal certificate.toScaledInverseCertificate (source.drop certificate.anchor)
    (tailDenominatorLower certificate)
    ((geometricNamed_drop_equivalent source certificate.anchor).symm.trans
      certificate.toScaledInverseCertificate.canonicalScalarEquivalent)

/-- A tail-normalized period entry is operationally equivalent to the dropped geometric approximation whose samples are
the raw synchronized matrix at the shifted retained index. -/
@[expose] def tailNormalizedEntry_equivalent_dropped {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (row column : Fin genus) :
    NamedEquivalent
      ((NormalizedPeriodData.ofScaledInverse data
        certificate.toScaledInverseCertificate).omega row column).name
      (geometricNamed
        (droppedSynchronizedEntryApproximation data
          certificate
          row column)).name := by
  rw [NormalizedPeriodData.omega, normalize_apply]
  exact compareTailScalarQuotient _ _ (normalizationNumerator data row column) certificate.anchor
    ((normalizationDenominator data).drop certificate.anchor) (droppedRawReciprocal certificate)
    (tailDenominatorLower certificate)
    (normalizationNumerator_equivalent_scaled certificate.toScaledInverseCertificate row column)
    (tailInverseScalar_equivalent_droppedRawReciprocal certificate) (fun _ => rfl)

/-- Persistent fraction-free matrix multiplication realizes the same equal-index `adj(A)B` numerator used by
synchronized normalization. -/
@[expose] def normalizationNumerator_equivalent {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {data : PeriodData curve}
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (row column : Fin genus) :
    NamedEquivalent
      (matrixMul inverseLower.toScaledInverseCertificate.adjugate
        data.bMatrix row column).name
      (geometricNamed
        (normalizationNumerator data row
        column)).name :=
  normalizationNumerator_equivalent_scaled inverseLower.toScaledInverseCertificate row column

/-- Every persistent normalized period entry is operationally equivalent to the geometric approximation whose index-`n`
sample is literally the raw synchronized normalized matrix at index `n`. -/
@[expose] def normalizedEntry_equivalent_synchronized {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (row column : Fin genus) :
    NamedEquivalent
      ((Certificate.normalizedData data inverseLower).omega
        row column).name
      (geometricNamed
        (synchronizedEntryApproximation data
          inverseLower row column)).name := by
  rw [NormalizedPeriodData.omega, normalize_apply]
  exact compareScalarQuotient _ _ (normalizationNumerator data row column) (normalizationDenominator data)
    (rawReciprocalApproximation inverseLower) (normalizationDenominatorLower inverseLower)
    (normalizationNumerator_equivalent inverseLower row column)
    (inverseScalar_equivalent_rawReciprocal inverseLower) (fun _ => rfl)

/-- Approximation-level form, exposing the raw synchronized sample index on the right rather than resampling its
productive wrapper. -/
@[expose] def normalizedEntry_equivalent_synchronizedApproximation {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (row column : Fin genus) :
    Equivalent
      (Sampling.approximation
        ((Certificate.normalizedData data inverseLower).omega
          row column).name)
      (synchronizedEntryApproximation data
        inverseLower row column).toApproximation :=
  Equivalent.trans
    (normalizedEntry_equivalent_synchronized data
      inverseLower row column)
    (by
      simpa only [geometricNamed,
        ofApproximation] using
        Equivalent.toNamed_sampling
          (synchronizedEntryApproximation data
            inverseLower row column).toApproximation)

/-! ## One shared finite comparison index -/

/-- A deliberately conservative squared comparison allowance. -/
@[expose] def comparisonTarget (radius :
  Coordinate) : Coordinate :=
  radius ^ 2 / 64

/-- A positive radius gives a positive squared comparison allowance. -/
theorem comparisonTarget_positive {radius :
  Coordinate}
    (positive : 0 < radius) : 0 <
      comparisonTarget radius := by
  unfold comparisonTarget
  exact Field.div_pos_direct
    (Arithmetic.pow_pos_direct positive 2)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by omega))

/-- Thirty-eight comparison allowances fit strictly below the original radius squared. -/
theorem thirtyEight_comparisonTarget_lt_sq {radius :
  Coordinate}
    (positive : 0 < radius) : 38 *
      comparisonTarget radius < radius ^ 2
      := by
  have squarePositive : 0 < radius ^ 2 :=
    Arithmetic.pow_pos_direct positive 2
  have sixtyFourPositive : (0 : Coordinate) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by omega)
  have fractionSmall : (38 : Coordinate) / 64 < 1
    := by
    apply (Field.div_lt_iff_pos sixtyFourPositive).2
    calc
      (38 : Coordinate) < (64 :
        Coordinate) :=
        Fraction.Cast.Order.natCast_lt_direct
          (m := 38) (n := 64) (by omega)
      _ = 1 * 64 := by ring1
  calc
    38 * comparisonTarget radius = radius ^ 2 *
      ((38 : Coordinate) / 64) := by
      unfold comparisonTarget
      rw [ExplicitField.div_eq_mul_inv,
        ExplicitField.div_eq_mul_inv]
      ring1
    _ < radius ^ 2 * 1 :=
      Arithmetic.mul_lt_mul_of_pos_left_direct
        squarePositive fractionSmall
    _ = radius ^ 2 := Fraction.Field.mul_one_direct _

/-- Constructive maximum of a visibly finite family of natural indices.

The head coordinate contributes its exact value and the successor tail retains the original function on successor
indices. The empty family contributes zero. -/
@[expose] def finMax : {count : Nat} -> (Fin count -> Nat) -> Nat
  | 0, _ => 0
  | count + 1, values =>
      max (values 0) (finMax fun index : Fin count => values index.succ)

/-- Each retained finite coordinate is bounded by the recursively computed maximum.

The supplied original finite index selects the head or a successor coordinate. The successor bound is compared with the
same recursively retained maximum. -/
theorem le_finMax {count : Nat} (values : Fin count -> Nat)
    (index : Fin count) : values index <= finMax values := by
  induction count with
  | zero => exact Fin.elim0 index
  | succ count inductionHypothesis =>
      refine Data.Fin.cases_induction ?_ (fun tail => ?_) index
      · change values ⟨0, Nat.zero_lt_succ count⟩ ≤
          max (values ⟨0, Nat.zero_lt_succ count⟩) (finMax (fun entry : Fin count => values entry.succ))
        exact Data.Nat.Order.le_max_left _ _
      · exact (inductionHypothesis
          (fun entry : Fin count => values entry.succ) tail).trans
            (Data.Nat.Order.le_max_right _ _)

/-- Constructive maximum over the finite square matrix of entry indices. -/
@[expose] def matrixMax {size : Nat} (values : Fin size -> Fin size -> Nat) : Nat :=
  finMax fun row => finMax (values row)

/-- Every entry in the finite index matrix is bounded by its nested maximum. -/
theorem le_matrixMax {size : Nat} (values : Fin size -> Fin size -> Nat)
    (row column : Fin size) : values row column <=
      matrixMax values :=
  (le_finMax (values row) column).trans
    (le_finMax (fun entry => finMax (values entry))
      row)

/-- First canonical sampler index at which one normalized entry has small enough semantic allowance for the matrix
comparison. -/
@[expose] def entryComparisonStart {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (row column : Fin genus)
      : Nat :=
  let entry :=
    (Certificate.normalizedData data inverseLower).omega row column
  Search.firstQuarterBelow 1 0
    (entry.coherent.accuracyRequest
      (comparisonTarget radius))

/-- One entry's fully computed operational comparison with the raw synchronized normalization stream. -/
@[expose] def entryComparison {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    Comparison
      (Sampling.approximation
        ((Certificate.normalizedData data inverseLower).omega
          row column).name)
      (synchronizedEntryApproximation data
        inverseLower row column).toApproximation
      (entryComparisonStart data inverseLower
        radius row column) 0
      (comparisonTarget radius) :=

    (normalizedEntry_equivalent_synchronizedApproximation
    data inverseLower
    row column).compare
      (entryComparisonStart data inverseLower
        radius row column) 0
      (comparisonTarget radius)
        (comparisonTarget_positive positive)

/-- One later persistent sampler index shared by every matrix entry. -/
@[expose] def persistentSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius) :
      Nat :=
  matrixMax fun row column =>
    (entryComparison data inverseLower radius
      positive row column).leftIndex

/-- One raw synchronized sample index shared by every matrix entry. -/
@[expose] def synchronizedSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius) :
      Nat :=
  matrixMax fun row column =>
    (entryComparison data inverseLower radius
      positive row column).rightIndex

/-- Each entry comparison left index is bounded by the common persistent sample index. -/
theorem entryComparison_left_le_persistentSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    (entryComparison data inverseLower radius
      positive row column).leftIndex <=
      persistentSampleIndex data inverseLower
        radius positive :=
  by
    simpa only [persistentSampleIndex] using
      (le_matrixMax (fun leftRow leftColumn =>
        (entryComparison data inverseLower radius
          positive
          leftRow leftColumn).leftIndex) row column)

/-- Each entry comparison right index is bounded by the common synchronized sample index. -/
theorem entryComparison_right_le_synchronizedSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    (entryComparison data inverseLower radius
      positive row column).rightIndex <=
      synchronizedSampleIndex data inverseLower
        radius positive :=
  by
    simpa only [synchronizedSampleIndex] using
      (le_matrixMax (fun leftRow leftColumn =>
        (entryComparison data inverseLower radius
          positive
          leftRow leftColumn).rightIndex) row column)

/-- Every entry coherence start is bounded by the common persistent sample index. -/
theorem entryComparisonStart_le_persistentSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    entryComparisonStart data inverseLower radius
      row column <=
      persistentSampleIndex data inverseLower
        radius positive :=
  (entryComparison data inverseLower radius
    positive row column).left_ge.trans
    (entryComparison_left_le_persistentSampleIndex
      data inverseLower radius
      positive row column)

/-- The shared persistent sampler index has the small semantic allowance requested before the entrywise operational
comparisons. -/
theorem persistentSampleAllowance_lt {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    let entry :=
      (Certificate.normalizedData data inverseLower).omega
        row column
    entry.coherent.allowance
        (Process.Sampling.stateAt entry.name.process entry.name.state
          (persistentSampleIndex data inverseLower
            radius positive)) <
      comparisonTarget radius := by
  let entry :=
    (Certificate.normalizedData data inverseLower).omega row column
  let start := entryComparisonStart data
    inverseLower radius row column
  let persistent := persistentSampleIndex data
    inverseLower radius positive
  have requestPositive :
      0 < entry.coherent.accuracyRequest
        (comparisonTarget radius) :=
    entry.coherent.accuracyRequest_pos
      (comparisonTarget_positive positive)
  have startAccurate :
      Process.Sampling.refinementTarget start <
        entry.coherent.accuracyRequest
          (comparisonTarget radius) := by
    exact Search.firstQuarterBelow_accurate 1 (by decide) 0
      (entry.coherent.accuracyRequest
        (comparisonTarget radius))
      requestPositive
  have startOrder : start <= persistent := by
    exact
      entryComparisonStart_le_persistentSampleIndex
      data inverseLower
      radius positive row column
  have persistentRequestSmall :
      Process.Sampling.refinementTarget persistent <
        entry.coherent.accuracyRequest
          (comparisonTarget radius) :=
    (quarterRadius_antitone (by decide) startOrder).trans_lt
      startAccurate
  exact Process.Coherence.Basic.Coherent.stateAt_allowance_lt entry.coherent
    entry.name.state persistent (comparisonTarget
      radius)
    (comparisonTarget_positive positive)
      persistentRequestSmall

/-- All entries can be evaluated at the one maximum raw index while retaining the strict operational comparison bound.
-/
theorem persistentSample_close_synchronized {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    Basic.normSq
        ((Sampling.approximation
            ((Certificate.normalizedData data inverseLower).omega
              row column).name).sample
            (persistentSampleIndex data
              inverseLower radius positive) -
          Certificate.synchronizedNormalizedMatrix data
            (synchronizedSampleIndex data
              inverseLower radius positive)
            row column) <
      comparisonTarget radius := by
  have close :=
    (entryComparison data inverseLower radius
      positive row column).close

        (entryComparison_left_le_persistentSampleIndex
        data inverseLower radius
        positive row column)

        (entryComparison_right_le_synchronizedSampleIndex
        data inverseLower
        radius positive row column)
  simpa only [
    GeometricApproximation.toApproximation_sample,
    synchronizedEntryApproximation_sample] using
      close

/-- A sufficiently fine shared persistent request is automatically close to the one computed raw synchronized matrix.

The proof compares only finite process witnesses, finite coherence allowances, and rational squared-error budgets. -/
theorem centerMatrix_close_synchronized {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (comparisonRadius : Coordinate)
      (comparisonPositive : 0 < comparisonRadius)
    (centerTarget : Coordinate) (centerPositive : 0
      < centerTarget)
    (centerSmall : centerTarget < comparisonTarget
      comparisonRadius)
    (row column : Fin genus) :
    Basic.normSq
        (Positivity.centerMatrix
            (Certificate.normalizedData data inverseLower)
            centerTarget centerPositive row column -
          Certificate.synchronizedNormalizedMatrix data
            (synchronizedSampleIndex data
              inverseLower comparisonRadius
              comparisonPositive) row column) <
      comparisonRadius ^ 2 := by
  let normalized := Certificate.normalizedData data inverseLower
  let prepared := normalized.prepareOmegaEntry centerTarget centerPositive row column
  let channel := normalized.omega row column
  let stage := persistentSampleIndex data inverseLower comparisonRadius comparisonPositive
  have estimate := prepared.center_close_of_possible (normalized.omegaEntry_mem_table row column) centerSmall.le
    (Process.Sampling.witnessAt_possible channel.name.process channel.name.state stage)
    (persistentSampleAllowance_lt data inverseLower comparisonRadius comparisonPositive row column).le
    (persistentSample_close_synchronized data inverseLower comparisonRadius comparisonPositive row column).le
  rw [Positivity.centerMatrix_apply, ← normalized.prepareOmegaEntry_center centerTarget centerPositive row column]
  exact estimate.trans_lt (thirtyEight_comparisonTarget_lt_sq comparisonPositive)

/-- Reindex the automatic comparison by a displayed equality, allowing dependent certificate packages to keep the
computed natural index opaque. -/
theorem centerMatrix_close_synchronized_of_index_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverseLower : ScalarCandidateLowerCertificate data.aMatrix)
    (comparisonRadius : Coordinate)
      (comparisonPositive : 0 < comparisonRadius)
    (rawIndex : Nat)
    (rawIndex_eq : rawIndex =
      synchronizedSampleIndex data inverseLower
        comparisonRadius
        comparisonPositive)
    (centerTarget : Coordinate) (centerPositive : 0
      < centerTarget)
    (centerSmall : centerTarget < comparisonTarget
      comparisonRadius)
    (row column : Fin genus) :
    Basic.normSq
        (Positivity.centerMatrix
            (Certificate.normalizedData data inverseLower)
            centerTarget centerPositive row column -
          Certificate.synchronizedNormalizedMatrix data
            rawIndex row column) <
      comparisonRadius ^ 2 := by
  subst rawIndex
  exact centerMatrix_close_synchronized data
    inverseLower comparisonRadius
    comparisonPositive centerTarget centerPositive centerSmall row column

/-! ## Tail comparison indices and centre comparison -/

/-- First tail sampler index at which one normalized entry has small enough semantic allowance for the matrix
comparison. -/
@[expose] def tailEntryComparisonStart {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (row column : Fin genus)
      : Nat :=
  let entry :=
    (NormalizedPeriodData.ofScaledInverse data
      certificate.toScaledInverseCertificate).omega row column
  Search.firstQuarterBelow 1 0
    (entry.coherent.accuracyRequest
      (comparisonTarget radius))

/-- Approximation-level tail equivalence, exposing the dropped geometric source directly. -/
@[expose] def tailNormalizedEntry_equivalent_droppedApproximation {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (row column : Fin genus) :
    Equivalent
      (Sampling.approximation
        ((NormalizedPeriodData.ofScaledInverse data
          certificate.toScaledInverseCertificate).omega row column).name)
      (droppedSynchronizedEntryApproximation data
        certificate
        row column).toApproximation :=
  Equivalent.trans
    (tailNormalizedEntry_equivalent_dropped data
      certificate row column)
    (by
      simpa only [geometricNamed,
        ofApproximation] using
        Equivalent.toNamed_sampling
          (droppedSynchronizedEntryApproximation
            data certificate
            row column).toApproximation)

/-- One tail entry's fully computed operational comparison with the dropped raw synchronized normalization stream. -/
@[expose] def tailEntryComparison {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
      (row column : Fin genus) :
    Comparison
      (Sampling.approximation
        ((NormalizedPeriodData.ofScaledInverse data
          certificate.toScaledInverseCertificate).omega row column).name)
      (droppedSynchronizedEntryApproximation data
        certificate
        row column).toApproximation
      (tailEntryComparisonStart data certificate
        radius row column) 0
      (comparisonTarget radius) :=

    (tailNormalizedEntry_equivalent_droppedApproximation
    data certificate
    row column).compare
    (tailEntryComparisonStart data certificate
      radius row column) 0
    (comparisonTarget radius)
      (comparisonTarget_positive positive)

/-- One later tail persistent sampler index shared by every matrix entry. -/
@[expose] def tailPersistentSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius) :
      Nat :=
  matrixMax fun row column =>
    (tailEntryComparison data certificate radius
      positive row column).leftIndex

/-- One shifted raw synchronized sample index shared by every matrix entry. -/
@[expose] def tailSynchronizedSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius) :
      Nat :=
  matrixMax fun row column =>
    (tailEntryComparison data certificate radius
      positive row column).rightIndex

/-- Each dropped-tail entry comparison left index is bounded by the common persistent sample index. -/
theorem tailEntryComparison_left_le_persistentSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    (tailEntryComparison data certificate radius
      positive row column).leftIndex <=
      tailPersistentSampleIndex data certificate
        radius positive := by
  simpa only [tailPersistentSampleIndex] using
    (le_matrixMax (fun leftRow leftColumn =>
      (tailEntryComparison data certificate radius
        positive
        leftRow leftColumn).leftIndex) row column)

/-- Each dropped-tail entry comparison right index is bounded by the common synchronized sample index. -/
theorem tailEntryComparison_right_le_synchronizedSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    (tailEntryComparison data certificate radius
      positive row column).rightIndex <=
      tailSynchronizedSampleIndex data certificate
        radius positive := by
  simpa only [tailSynchronizedSampleIndex] using
    (le_matrixMax (fun leftRow leftColumn =>
      (tailEntryComparison data certificate radius
        positive
        leftRow leftColumn).rightIndex) row column)

/-- Every dropped-tail entry coherence start is bounded by the common persistent sample index. -/
theorem tailEntryComparisonStart_le_persistentSampleIndex {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    tailEntryComparisonStart data certificate
      radius row column <=
      tailPersistentSampleIndex data certificate
        radius positive :=
  (tailEntryComparison data certificate radius
    positive row column).left_ge.trans

      (tailEntryComparison_left_le_persistentSampleIndex
      data certificate radius
      positive row column)

/-- The shared tail persistent sampler index has the small semantic allowance requested before the entrywise operational
comparisons. -/
theorem tailPersistentSampleAllowance_lt {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    let entry :=
      (NormalizedPeriodData.ofScaledInverse data
        certificate.toScaledInverseCertificate).omega row column
    entry.coherent.allowance
        (Process.Sampling.stateAt entry.name.process entry.name.state
          (tailPersistentSampleIndex data
            certificate radius positive)) <
      comparisonTarget radius := by
  let entry :=
    (NormalizedPeriodData.ofScaledInverse data
      certificate.toScaledInverseCertificate).omega row column
  let start := tailEntryComparisonStart data
    certificate radius row column
  let persistent := tailPersistentSampleIndex data
    certificate radius positive
  have requestPositive :
      0 < entry.coherent.accuracyRequest
        (comparisonTarget radius) :=
    entry.coherent.accuracyRequest_pos
      (comparisonTarget_positive positive)
  have startAccurate :
      Process.Sampling.refinementTarget start <
        entry.coherent.accuracyRequest
          (comparisonTarget radius) :=
    Search.firstQuarterBelow_accurate 1 (by decide) 0
      (entry.coherent.accuracyRequest
        (comparisonTarget radius)) requestPositive
  have startOrder : start <= persistent :=

      tailEntryComparisonStart_le_persistentSampleIndex
      data certificate radius
      positive row column
  have persistentRequestSmall :
      Process.Sampling.refinementTarget persistent <
        entry.coherent.accuracyRequest
          (comparisonTarget radius) :=
    (quarterRadius_antitone (by decide) startOrder).trans_lt
      startAccurate
  exact Process.Coherence.Basic.Coherent.stateAt_allowance_lt entry.coherent
    entry.name.state persistent (comparisonTarget
      radius)
    (comparisonTarget_positive positive)
      persistentRequestSmall

/-- All tail entries can be evaluated at the one maximum retained index while retaining the strict operational
comparison bound, with the raw matrix read at the shifted index. -/
theorem tailPersistentSample_close_synchronized {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (radius : Coordinate) (positive : 0 < radius)
    (row column : Fin genus) :
    Basic.normSq
        ((Sampling.approximation
            ((NormalizedPeriodData.ofScaledInverse data
              certificate.toScaledInverseCertificate).omega row column).name).sample
            (tailPersistentSampleIndex data
              certificate radius positive) -
          Certificate.synchronizedNormalizedMatrix data
            (certificate.anchor +
              tailSynchronizedSampleIndex data
                certificate radius positive)
            row column) <
      comparisonTarget radius := by
  have close :=
    (tailEntryComparison data certificate radius
      positive row column).close

        (tailEntryComparison_left_le_persistentSampleIndex
        data certificate radius
        positive row column)

        (tailEntryComparison_right_le_synchronizedSampleIndex
        data certificate
        radius positive row column)
  simpa only [
    GeometricApproximation.toApproximation_sample,
    droppedSynchronizedEntryApproximation_sample]
      using close

/-- A sufficiently fine shared persistent tail request is automatically close to the one computed raw synchronized
matrix at the shifted retained index. -/
theorem tailCenterMatrix_close_synchronized {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (comparisonRadius : Coordinate)
      (comparisonPositive : 0 < comparisonRadius)
    (centerTarget : Coordinate) (centerPositive : 0
      < centerTarget)
    (centerSmall : centerTarget < comparisonTarget
      comparisonRadius)
    (row column : Fin genus) :
    Basic.normSq
        (Positivity.centerMatrix
            (NormalizedPeriodData.ofScaledInverse data
              certificate.toScaledInverseCertificate)
            centerTarget centerPositive row column -
          Certificate.synchronizedNormalizedMatrix data
            (certificate.anchor +
              tailSynchronizedSampleIndex data
                certificate comparisonRadius
                comparisonPositive) row column) <
      comparisonRadius ^ 2 := by
  let normalized := NormalizedPeriodData.ofScaledInverse data certificate.toScaledInverseCertificate
  let prepared := normalized.prepareOmegaEntry centerTarget centerPositive row column
  let channel := normalized.omega row column
  let stage := tailPersistentSampleIndex data certificate comparisonRadius comparisonPositive
  have estimate := prepared.center_close_of_possible (normalized.omegaEntry_mem_table row column) centerSmall.le
    (Process.Sampling.witnessAt_possible channel.name.process channel.name.state stage)
    (tailPersistentSampleAllowance_lt data certificate comparisonRadius comparisonPositive row column).le
    (tailPersistentSample_close_synchronized data certificate comparisonRadius comparisonPositive row column).le
  rw [Positivity.centerMatrix_apply, ← normalized.prepareOmegaEntry_center centerTarget centerPositive row column]
  exact estimate.trans_lt (thirtyEight_comparisonTarget_lt_sq comparisonPositive)

/-- Reindex the tail comparison by a displayed equality for a caller-supplied raw index. -/
theorem tailCenterMatrix_close_synchronized_of_index_eq {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (certificate : ScalarTailSeparationCertificate data.aMatrix)
    (comparisonRadius : Coordinate)
      (comparisonPositive : 0 < comparisonRadius)
    (rawIndex : Nat)
    (rawIndex_eq : rawIndex = certificate.anchor +
      tailSynchronizedSampleIndex data certificate
        comparisonRadius
        comparisonPositive)
    (centerTarget : Coordinate) (centerPositive : 0
      < centerTarget)
    (centerSmall : centerTarget < comparisonTarget
      comparisonRadius)
    (row column : Fin genus) :
    Basic.normSq
        (Positivity.centerMatrix
            (NormalizedPeriodData.ofScaledInverse data
              certificate.toScaledInverseCertificate)
            centerTarget centerPositive row column -
          Certificate.synchronizedNormalizedMatrix data
            rawIndex row column) <
      comparisonRadius ^ 2 := by
  subst rawIndex
  exact tailCenterMatrix_close_synchronized data
    certificate comparisonRadius
    comparisonPositive centerTarget centerPositive centerSmall row column

end Purelib.Curves.Hyperelliptic.Periods.Normalization.SynchronizedNormalization

end
