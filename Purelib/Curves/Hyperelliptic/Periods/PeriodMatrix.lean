module
public import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Apart
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Table.Basic
public import Purelib.Approximation.Gaussian.Table.CCL.Request
import Purelib.Approximation.Gaussian.Table.Request
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
public import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Path.Gaussian.Lifted.Family
import Purelib.Integration.Program.Gaussian.Sampling
import Purelib.LinearAlgebra.Matrix.Basic

public import Purelib.LinearAlgebra.Gaussian.QuadraticForm
public import Purelib.Approximation.Matrix.PivotedScaledInverse
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Tactic.Ring

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_respects
  sumNamed_equivalent_geometricSum
)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian.Sequence.Arithmetic

open Purelib.Data.Rat.Fraction.Order

open Purelib.LinearAlgebra.Matrix

open Purelib.Approximation.Rational.Geometric

open Purelib.Approximation.Gaussian

open Purelib.Algebra

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib

open Purelib.Geometry

open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.Approximation.Matrix.PivotedScaledInverse (completeApproximation completeApproximation_sample)

public section

/-!
# Persistent finite period matrices

This file assembles the algebraically certified period programs into finite
`A` and `B` matrices of coherent CCL names.  It also gives a constructive
normalization interface: synchronized finite samples compute the canonical
division-free scaled inverse of `A`, and one explicit apartness witness for
its scalar constructs every entry of `A^{-1}B` by finite CCL arithmetic.
-/

namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

open Purelib.LinearAlgebra.Gaussian.QuadraticForm
open Purelib.Curves.Hyperelliptic.Curves.AlgebraicDifferentials
export Purelib.Approximation.Matrix.Operational.Named (
  CoherentNamed NamedMatrix NamedEquivalent Coordinate Gaussian GeometricApproximation GeometricMatrix
  geometricNamed geometricDropEquivalent geometricNamed_drop_equivalent geometricExactApart
  possibleApartOfNamedApart sumBound sumBound_nonneg normSq_sumFin_le_sumBound sumBound_quarterRadius
  matrixProductErrorScale matrixProductErrorScale_nonneg matrixProductApproximation
  matrixProductApproximation_sample matrixMul scaleIdentity matrixMul_apply scaleIdentity_apply
  MatrixEquivalent transpose transpose_apply transpose_respects matrixMul_respects sampledMatrix
  sampledMatrix_apply geometricMatrixOfNamed geometricMatrixOfNamed_apply sample_geometricMatrixOfNamed
  canonicalScaledInverse canonicalScaledInverse_sample normSq_canonicalScaledInverse_one_scalar_sample
  canonicalInverseScalar canonicalAdjugate canonicalAdjugate_apply ScaledInverseCertificate
  ScalarCandidateLowerCertificate OneByOneEntryCandidateLowerCertificate
  OneByOneEntryDirectionalLowerCertificate oneByOneEntryApproximation OneByOneEntrySeparationCertificate
  ScalarSeparationCertificate scalarPrefixLowerSq scalarPrefixLowerSq_positive scalarPrefixLowerSq_le
  scalarTailClearanceAt oneByOneEntryTailClearanceAt oneByOneEntryTailClearanceAt_eq_scalarTailClearanceAt
  ScalarTailSeparationCertificate scalarTailSeparationAt? BoundedScalarTailSeparationCertificate
  scalarTailSeparationAtWithin? oneByOneEntryTailSeparationAtWithin? scalarTailSeparationWithin? inverseScalar
  normalize normalize_apply)

namespace MatrixEquivalent
export Purelib.Approximation.Matrix.Operational.Named.MatrixEquivalent (
  refl symm trans)
end MatrixEquivalent

namespace OneByOneEntryCandidateLowerCertificate
export Purelib.Approximation.Matrix.Operational.Named.OneByOneEntryCandidateLowerCertificate (
  toScalarCandidateLowerCertificate)
end OneByOneEntryCandidateLowerCertificate

namespace OneByOneEntryDirectionalLowerCertificate
export Purelib.Approximation.Matrix.Operational.Named.OneByOneEntryDirectionalLowerCertificate (
  toOneByOneEntryCandidateLowerCertificate)
end OneByOneEntryDirectionalLowerCertificate

namespace OneByOneEntrySeparationCertificate
export Purelib.Approximation.Matrix.Operational.Named.OneByOneEntrySeparationCertificate (
  ofAnchorZero ofAnchorZeroDirectional lowerSq lowerSq_positive toOneByOneEntryCandidateLowerCertificate
  toScalarCandidateLowerCertificate)
end OneByOneEntrySeparationCertificate

namespace ScalarSeparationCertificate
export Purelib.Approximation.Matrix.Operational.Named.ScalarSeparationCertificate (
  ofSampleNonzero lowerSq lowerSq_positive toScalarCandidateLowerCertificate)
end ScalarSeparationCertificate

namespace ScalarCandidateLowerCertificate
export Purelib.Approximation.Matrix.Operational.Named.ScalarCandidateLowerCertificate (
  toScaledInverseCertificate sample_scalar_nonzero sampledMatrix_leftKernel_trivial tailAnchor
  tailAnchor_clearance_positive toScalarTailSeparationCertificate)
end ScalarCandidateLowerCertificate

namespace ScalarTailSeparationCertificate
export Purelib.Approximation.Matrix.Operational.Named.ScalarTailSeparationCertificate (
  lowerSq lowerSq_positive sample_nonzero_of_anchor_le scalarSource sourceEquivalent
  toScaledInverseCertificate)
end ScalarTailSeparationCertificate

namespace ScaledInverseCertificate
export Purelib.Approximation.Matrix.Operational.Named.ScaledInverseCertificate (
  scalar scalarApart canonicalScalarEquivalent adjugate geometricProductEntry geometricProductEntry_sample
  geometricProductMatrix geometricProductMatrix_apply geometricTranspose geometricTranspose_apply
  sample_geometricProductMatrix geometricProduct_transpose_sample geometricNamedMatrix
  geometricNamedMatrix_apply named_equivalent_geometricOfNamed matrixMul_equivalent_geometricProduct
  matrixMul_equivalent_geometricProductMatrix geometricNamed_equivalent_of_samples
  coherentMul_equivalent_geometricMul matrix_equivalent_geometricOfNamed geometricProductMatrix_assoc
  matrixMul_assoc matrixMul_transpose scalarMul scalarMul_apply geometricScaleIdentity
  geometricScaleIdentity_apply sample_geometricScaleIdentity scaleIdentity_equivalent_geometric
  scaleIdentity_mul matrixMul_scaleIdentity transpose_scaleIdentity left_geometric_sample_identity
  right_geometric_sample_identity left_identity_canonical right_identity_canonical scaleIdentity_respects
  left_identity right_identity)
end ScaledInverseCertificate

/-- The standard zero-based differential basis `dx/y, x dx/y, ...`. -/
@[expose] def standardDifferential {genus : Nat} (index : Fin genus) :
    Hyperelliptic.Differentials.Basic.Differential genus :=
  ⟨index⟩

/-- All certified `a`- and `b`-period integration programs for one curve and
one common lifted symplectic cycle family. -/
structure PeriodData {genus : Nat} (curve : Hyperelliptic.Basic.HyperellipticCurve genus) where
  /-- The original paired lifted symplectic cycle refinements shared by both period matrices. -/ cycles :
    Path.Gaussian.Lifted.Family.PairedCycleRefinements 2 genus
  /-- The certified A-period integration program for each original differential and retained A-cycle. -/ aProgram :
    forall differential cycle : Fin genus,
    Hyperelliptic.Integration.Algebraic.Period.Basis.CertifiedPeriodProgram curve (standardDifferential differential)
      (cycles.aCycle cycle)
  /-- The certified B-period integration program for each original differential and retained B-cycle. -/ bProgram :
    forall differential cycle : Fin genus,
    Hyperelliptic.Integration.Algebraic.Period.Basis.CertifiedPeriodProgram curve (standardDifferential differential)
      (cycles.bCycle cycle)

constructive_injectivity PeriodData

namespace PeriodData

/-- Collect the original certified A-period program outputs in differential-by-cycle order. -/
@[expose] def aMatrix {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) : NamedMatrix genus :=
  SquareMatrix.matrixOfFn fun differential cycle =>
    (data.aProgram differential cycle).output

/-- Collect the original certified B-period program outputs in differential-by-cycle order. -/
@[expose] def bMatrix {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) : NamedMatrix genus :=
  SquareMatrix.matrixOfFn fun differential cycle =>
    (data.bProgram differential cycle).output

/-- The indexed A-matrix entry is exactly the corresponding retained integration program output. -/
@[simp] theorem aMatrix_apply {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : PeriodData curve)
    (differential cycle : Fin genus) :
    data.aMatrix differential cycle =
      (data.aProgram differential cycle).output := by
  exact SquareMatrix.matrixOfFn_apply _ _ _

/-- The indexed B-matrix entry is exactly the corresponding retained integration program output. -/
@[simp] theorem bMatrix_apply {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : PeriodData curve)
    (differential cycle : Fin genus) :
    data.bMatrix differential cycle =
      (data.bProgram differential cycle).output := by
  exact SquareMatrix.matrixOfFn_apply _ _ _

/-- Row-major materialization of any finite named matrix. -/
@[expose] def matrixChannels {genus : Nat} (matrix : NamedMatrix genus) :
    List CoherentNamed :=
  (List.ofFn fun row : Fin genus =>
    List.ofFn fun column : Fin genus => matrix row column).flatMap id

/-- Every indexed named matrix entry occurs in its retained row-major channel list. -/
theorem matrixEntry_mem_channels {genus : Nat} (matrix : NamedMatrix genus)
    (row column : Fin genus) :
    matrix row column ∈ matrixChannels matrix := by
  unfold matrixChannels
  apply Data.List.Flatten.mem_flatMap.mpr
  refine ⟨List.ofFn (fun column : Fin genus => matrix row column), ?_, ?_⟩
  · exact Data.List.OfFn.Basic.mem_ofFn.mpr ⟨row, rfl⟩
  · change matrix row column ∈
      List.ofFn (fun column : Fin genus => matrix row column)
    exact Data.List.OfFn.Basic.mem_ofFn.mpr ⟨column, rfl⟩

/-- One same-budget finite table containing both period matrices. -/
@[expose] def table {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) : Table.Basic.ChannelTable :=
  ⟨matrixChannels data.aMatrix ++ matrixChannels data.bMatrix⟩

/-- Every retained A-period entry belongs to the original shared period table. -/
theorem aEntry_mem_table {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (differential cycle : Fin genus) :
    data.aMatrix differential cycle ∈ data.table.channels := by
  apply Data.List.Membership.mem_append.mpr
  exact Or.inl (matrixEntry_mem_channels data.aMatrix differential cycle)

/-- Every retained B-period entry belongs to the original shared period table. -/
theorem bEntry_mem_table {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (differential cycle : Fin genus) :
    data.bMatrix differential cycle ∈ data.table.channels := by
  apply Data.List.Membership.mem_append.mpr
  exact Or.inr (matrixEntry_mem_channels data.bMatrix differential cycle)

/-- Every `A` entry answers one common table request with its enclosure,
semantic allowance, persistent bits, and exact parser certificate. -/
theorem aEntry_sharedRequest {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : PeriodData curve)
    (differential cycle : Fin genus)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (count : Nat) :
    Table.CCL.Request.RequestContract data.table.channels
      (data.aMatrix differential cycle) target positive count :=
  data.table.member_bitstream_and_allowance
    (data.aEntry_mem_table differential cycle) target positive count

/-- The corresponding same-budget contract for every `B` entry. -/
theorem bEntry_sharedRequest {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : PeriodData curve)
    (differential cycle : Fin genus)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (count : Nat) :
    Table.CCL.Request.RequestContract data.table.channels
      (data.bMatrix differential cycle) target positive count :=
  data.table.member_bitstream_and_allowance
    (data.bEntry_mem_table differential cycle) target positive count

/-- Shared finite refinement of one unnormalized A-period entry. -/
@[expose] def refinedAEntry {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) : Name.Basic.Named :=
  Table.Request.sharedName data.table.channels
    (data.aMatrix differential cycle) target positive

/-- Shared finite refinement of one unnormalized B-period entry. -/
@[expose] def refinedBEntry {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) : Name.Basic.Named :=
  Table.Request.sharedName data.table.channels
    (data.bMatrix differential cycle) target positive

/-- Displayed rational centre of one unnormalized A-period entry. -/
@[expose] def aCenter {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) : Gaussian :=
  let entry := data.refinedAEntry target positive differential cycle
  (entry.process.ball entry.state).center

/-- Displayed rational centre of one unnormalized B-period entry. -/
@[expose] def bCenter {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) : Gaussian :=
  let entry := data.refinedBEntry target positive differential cycle
  (entry.process.ball entry.state).center

/-- Displayed squared enclosure radius of one unnormalized A-period entry. -/
@[expose] def aRadiusSq {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) : Coordinate :=
  let entry := data.refinedAEntry target positive differential cycle
  (entry.process.ball entry.state).radiusSq

/-- Displayed squared enclosure radius of one unnormalized B-period entry. -/
@[expose] def bRadiusSq {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) : Coordinate :=
  let entry := data.refinedBEntry target positive differential cycle
  (entry.process.ball entry.state).radiusSq

/-- The shared A-entry request returns a squared radius strictly below its positive rational target. -/
theorem aRadiusSq_lt_target {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) :
    data.aRadiusSq target positive differential cycle < target := by
  unfold aRadiusSq refinedAEntry
  exact Table.Request.sharedName_radius_lt
    data.table.channels (data.aMatrix differential cycle) positive

/-- The shared B-entry request returns a squared radius strictly below its positive rational target. -/
theorem bRadiusSq_lt_target {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target)
    (differential cycle : Fin genus) :
    data.bRadiusSq target positive differential cycle < target := by
  unfold bRadiusSq refinedBEntry
  exact Table.Request.sharedName_radius_lt
    data.table.channels (data.bMatrix differential cycle) positive

/-- One finite Gaussian-rational A-period centre matrix. -/
@[expose] def aCenterMatrix {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target) :
    SquareMatrix Gaussian genus :=
  SquareMatrix.matrixOfFn fun differential cycle =>
    data.aCenter target positive differential cycle

/-- One finite Gaussian-rational B-period centre matrix. -/
@[expose] def bCenterMatrix {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (target : Coordinate) (positive : 0 < target) :
    SquareMatrix Gaussian genus :=
  SquareMatrix.matrixOfFn fun differential cycle =>
    data.bCenter target positive differential cycle

end PeriodData

/-- The witness-sampled `A` matrix entry and the refinement program's own
model sample at the same index are close, with a coefficient-independent
geometric allowance. -/
theorem sampledMatrix_aProgram_close {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (differential cycle : Fin genus) (index : Nat) :
    Gaussian.Norm.Basic.normSq
        (sampledMatrix data.aMatrix index differential cycle -
          ((data.aProgram differential cycle).integral.model index).integralSample) <=
      quarterRadius
        (max (data.aProgram differential cycle).integral.errorScale 1) index := open Purelib.Integration in by
  rw [show sampledMatrix data.aMatrix index differential cycle =
      (data.aProgram differential cycle).integral.approximation.sample
        (Process.Sampling.stateAt
          (data.aProgram differential cycle).integral.approximation.toProcess (0 : Nat) index) from by
    rw [sampledMatrix_apply, PeriodData.aMatrix_apply]
    rfl]
  exact Program.Gaussian.Basic.RefinementProgram.witness_sample_close
    (data.aProgram differential cycle).integral index

/-- The witness-sampled `B` matrix entry and the refinement program's own
model sample at the same index are close. -/
theorem sampledMatrix_bProgram_close {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (differential cycle : Fin genus) (index : Nat) :
    Gaussian.Norm.Basic.normSq
        (sampledMatrix data.bMatrix index differential cycle -
          ((data.bProgram differential cycle).integral.model index).integralSample) <=
      quarterRadius
        (max (data.bProgram differential cycle).integral.errorScale 1) index := open Purelib.Integration in by
  rw [show sampledMatrix data.bMatrix index differential cycle =
      (data.bProgram differential cycle).integral.approximation.sample
        (Process.Sampling.stateAt
          (data.bProgram differential cycle).integral.approximation.toProcess (0 : Nat) index) from by
    rw [sampledMatrix_apply, PeriodData.bMatrix_apply]
    rfl]
  exact Program.Gaussian.Basic.RefinementProgram.witness_sample_close
    (data.bProgram differential cycle).integral index

/-- Period data plus the finite nondegeneracy certificate needed to construct
its normalized period matrix. -/
structure NormalizedPeriodData {genus : Nat}
    (curve : Hyperelliptic.Basic.HyperellipticCurve genus) extends PeriodData curve where
  /-- The retained scaled-inverse certificate for this exact original A-period matrix. -/ aInverse :
    ScaledInverseCertificate toPeriodData.aMatrix

constructive_injectivity NormalizedPeriodData

namespace NormalizedPeriodData

/-- Form normalized period data from any operationally valid fraction-free
inverse presentation, including one obtained by certified tail deletion. -/
@[expose] def ofScaledInverse {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve)
    (inverse : ScaledInverseCertificate data.aMatrix) :
    NormalizedPeriodData curve where
  toPeriodData := data
  aInverse := inverse

/-- Normalization retains this exact raw period owner. -/
theorem ofScaledInverse_periodData {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (inverse : ScaledInverseCertificate data.aMatrix) :
    (ofScaledInverse data inverse).toPeriodData = data := rfl

/-- The displayed inverse is retained, including its actual scalar source. -/
theorem ofScaledInverse_aInverse {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodData curve) (inverse : ScaledInverseCertificate data.aMatrix) :
    (ofScaledInverse data inverse).aInverse = inverse := rfl

/-- Construct the normalized period matrix from the original A/B owners and retained inverse certificate. -/
@[expose] def omega {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : NormalizedPeriodData curve) : NamedMatrix genus :=
  normalize data.toPeriodData.aMatrix data.toPeriodData.bMatrix data.aInverse

/-- Operational symmetry is the finite constructive first bilinear relation. -/
structure SymmetryCertificate {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve) where
  /-- Operational equivalence between every retained normalized entry and its transposed entry. -/ symmetric : forall
    row column : Fin genus,
    NamedEquivalent (data.omega row column).name
      (data.omega column row).name

constructive_injectivity SymmetryCertificate

/-- Fraction-free form of the first bilinear relation after applying the
canonically derived adjugate: the numerator `adj(A) B` is operationally
symmetric. -/
structure NumeratorSymmetryCertificate {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve) where
  /-- Operational equivalence between each original adjugate-product numerator and its transposed entry. -/ symmetric :
    forall row column : Fin genus,
    NamedEquivalent
      (matrixMul data.aInverse.adjugate data.toPeriodData.bMatrix
        row column).name
      (matrixMul data.aInverse.adjugate data.toPeriodData.bMatrix
        column row).name

constructive_injectivity NumeratorSymmetryCertificate

/-- Numerator symmetry implies symmetry of the normalized period matrix by
multiplying both entries by the same persistent reciprocal scalar. -/
@[expose] def symmetryOfNumerator {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (certificate : NumeratorSymmetryCertificate data) :
    SymmetryCertificate data where
  symmetric := by
    intro row column
    simpa only [omega, normalize_apply,
      Name.Coherent.CoherentNamed.mul] using
      Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (matrixMul data.aInverse.adjugate data.toPeriodData.bMatrix row column)
        (matrixMul data.aInverse.adjugate data.toPeriodData.bMatrix column row)
        (inverseScalar data.aInverse) (inverseScalar data.aInverse)
        (certificate.symmetric row column)
        (Equivalence.NamedEquivalent.refl
          (inverseScalar data.aInverse).name)

/-- One shared finite table for the normalized period matrix. -/
@[expose] def omegaTable {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : NormalizedPeriodData curve) : Table.Basic.ChannelTable :=
  ⟨PeriodData.matrixChannels data.omega⟩

/-- Every retained normalized period entry occurs in its original shared request table. -/
theorem omegaEntry_mem_table {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (row column : Fin genus) :
    data.omega row column ∈ data.omegaTable.channels :=
  PeriodData.matrixEntry_mem_channels data.omega row column

/-- Every normalized entry answers a finite shared-table request with its
enclosure, allowance, persistent prefix, and exact parser certificate. -/
theorem omegaEntry_sharedRequest {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (row column : Fin genus)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (count : Nat) :
    Table.CCL.Request.RequestContract data.omegaTable.channels
      (data.omega row column) target positive count :=
  data.omegaTable.member_bitstream_and_allowance
    (data.omegaEntry_mem_table row column) target positive count

/-- Refine the original normalized entry through its shared table at the supplied positive rational target. -/
@[expose] def refinedOmegaEntry {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : Name.Basic.Named :=
  Table.Request.sharedName data.omegaTable.channels
    (data.omega row column) target positive

/-- Retain one normalized entry's shared refinement and evaluated ball.

The request is indexed by the original normalized matrix, its ordered channel
table, bounded row and column, and positive target. Both numerical readings
and their strict accuracy certificate come from the same returned ball. -/
@[expose] def prepareOmegaEntry {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target) (row column : Fin genus) :
    Table.Request.PreparedEntry data.omegaTable.channels (data.omega row column) target positive :=
  Table.Request.prepareEntry data.omegaTable.channels (data.omega row column) target positive

/-- The prepared entry retains exactly the original shared normalized-entry name. -/
theorem prepareOmegaEntry_name {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target) (row column : Fin genus) :
    (data.prepareOmegaEntry target positive row column).name = data.refinedOmegaEntry target positive row column :=
  (data.prepareOmegaEntry target positive row column).name_eq

/-- The prepared ball reads back to the ball of the original normalized-entry request. -/
theorem prepareOmegaEntry_ball {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target) (row column : Fin genus) :
    (data.prepareOmegaEntry target positive row column).ball =
      (data.refinedOmegaEntry target positive row column).process.ball
        (data.refinedOmegaEntry target positive row column).state :=
  (data.prepareOmegaEntry target positive row column).ball_readback

/-- Read the exact Gaussian center returned by the shared normalized-entry request. -/
@[expose] def omegaCenter {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : Gaussian.Basic.Canonical :=
  let entry := data.refinedOmegaEntry target positive row column
  (entry.process.ball entry.state).center

/-- Read the squared radius returned by the original shared normalized-entry request. -/
@[expose] def omegaRadiusSq {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) : Rat.Fraction.Rational :=
  let entry := data.refinedOmegaEntry target positive row column
  (entry.process.ball entry.state).radiusSq

/-- Every returned normalized-entry squared radius is nonnegative. -/
theorem omegaRadiusSq_nonneg {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) :
    0 <= data.omegaRadiusSq target positive row column := by
  unfold omegaRadiusSq
  exact ((data.refinedOmegaEntry target positive row column).process.ball
    (data.refinedOmegaEntry target positive row column).state).radiusSq_nonneg

/-- The shared finite request makes every displayed squared entry radius
strictly smaller than its rational request target. -/
theorem omegaRadiusSq_lt_target {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target)
    (row column : Fin genus) :
    data.omegaRadiusSq target positive row column < target := by
  unfold omegaRadiusSq refinedOmegaEntry
  exact Table.Request.sharedName_radius_lt
    data.omegaTable.channels (data.omega row column) positive

/-- The prepared center preserves the original normalized-entry scalar readback. -/
theorem prepareOmegaEntry_center {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target) (row column : Fin genus) :
    (data.prepareOmegaEntry target positive row column).center = data.omegaCenter target positive row column :=
  congrArg Enclosure.Ball.center (data.prepareOmegaEntry_ball target positive row column)

/-- The prepared radius preserves the original normalized-entry scalar readback. -/
theorem prepareOmegaEntry_radiusSq {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (target : Rat.Fraction.Rational) (positive : 0 < target) (row column : Fin genus) :
    (data.prepareOmegaEntry target positive row column).radiusSq = data.omegaRadiusSq target positive row column :=
  congrArg Enclosure.Ball.radiusSq (data.prepareOmegaEntry_ball target positive row column)

end NormalizedPeriodData

/-- A finite box certificate for one requested positivity check.  It proves
the strict rational lower bound for every matrix of readings consistent with
the finitely returned CCL balls, not for an assumed completed matrix. -/
structure PositiveRequestCertificate {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve)
    (vector : RationalVector genus) (_nonzero : NonzeroVector vector)
    (target : Coordinate) (positive : 0 < target) where
  /-- The retained positive rational target used by the actual shared matrix refinement. -/ refinementTarget :
    Coordinate
  /-- The retained shared refinement target is strictly positive. -/ refinementPositive : 0 < refinementTarget
  /-- The retained shared refinement target is strictly below the original request. -/ refinement_lt_target :
    refinementTarget < target
  /-- The retained rational strict lower bound for the imaginary quadratic form. -/ epsilon : Coordinate
  /-- The retained quadratic-form lower bound is strictly positive. -/ epsilon_positive : 0 < epsilon
  /-- Every Gaussian matrix compatible with the returned original entry balls satisfies the strict quadratic-form
bound. -/
  compatible_positive : forall candidate : GaussianMatrix genus,
    (forall row column : Fin genus,
      Gaussian.Norm.Basic.normSq
          (candidate row column -
            data.omegaCenter refinementTarget refinementPositive row column) <=
        data.omegaRadiusSq refinementTarget refinementPositive row column) ->
    epsilon < imaginaryQuadraticForm vector candidate

constructive_injectivity PositiveRequestCertificate

namespace PositiveRequestCertificate

/-- In particular, the finite rational centre matrix has the certified
positive lower bound. -/
theorem center_positive {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    {data : NormalizedPeriodData curve} {vector : RationalVector genus}
    {nonzero : NonzeroVector vector} {target : Coordinate}
    {positive : 0 < target}
    (certificate : PositiveRequestCertificate data vector nonzero target positive) :
    certificate.epsilon < imaginaryQuadraticForm vector
      (SquareMatrix.matrixOfFn fun row column =>
        data.omegaCenter certificate.refinementTarget
          certificate.refinementPositive row column) := by
  apply certificate.compatible_positive
  intro row column
  rw [SquareMatrix.matrixOfFn_apply,
    Gaussian.Basic.sub_self,
    Gaussian.Norm.Basic.normSq_zero]
  exact data.omegaRadiusSq_nonneg certificate.refinementTarget
    certificate.refinementPositive row column

end PositiveRequestCertificate

/-- Pointwise constructive positive-definiteness at every finite request. -/
structure PointwisePositivity {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve) where
  /-- Produce the retained finite matrix-box positivity certificate for each nonzero rational vector and positive
    request. -/ certify : forall (vector : RationalVector genus) (nonzero : NonzeroVector vector)
    (target : Coordinate) (positive : 0 < target),
    PositiveRequestCertificate data vector nonzero target positive

constructive_injectivity PointwisePositivity

/-- The finite constructive Riemann bilinear relations for the normalized
period matrix. -/
structure BilinearRelationsCertificate {genus : Nat}
    {curve : Hyperelliptic.Basic.HyperellipticCurve genus} (data : NormalizedPeriodData curve) where
  /-- The retained operational symmetry of the original fraction-free numerator matrix. -/ numeratorSymmetry :
    NormalizedPeriodData.NumeratorSymmetryCertificate data
  /-- The retained finite-request positivity constructor for the original normalized matrix. -/ positivity :
    PointwisePositivity data

constructive_injectivity BilinearRelationsCertificate

namespace BilinearRelationsCertificate

/-- Derive normalized matrix symmetry from the retained numerator symmetry using the original shared reciprocal. -/
@[expose] def symmetry {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    {data : NormalizedPeriodData curve}
    (certificate : BilinearRelationsCertificate data) :
    NormalizedPeriodData.SymmetryCertificate data :=
  data.symmetryOfNumerator certificate.numeratorSymmetry

end BilinearRelationsCertificate

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
