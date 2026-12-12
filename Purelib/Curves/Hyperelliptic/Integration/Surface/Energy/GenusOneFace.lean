module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Integration.Energy.AffineTriangle.Box
import Purelib.Integration.Energy.Polygon
public import Purelib.Integration.Polynomial.ConstantComparison
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
public import Purelib.Integration.Program.Gaussian.Sampling.Readback
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Polygon.Stokes.Commutator.Triangulation
import Init.Core
import Init.Data.Fin.Basic
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Family
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Tactic.Ring

public import Purelib.Curves.Hyperelliptic.Integration.Surface.Energy.Boundary

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Geometric

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Integration.Energy

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared

open Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared.PreparedEnergy

open Purelib.Data.Gaussian

open Purelib.Data.Rat

open Purelib.Geometry.Rational.Box

open Purelib.Geometry.Rational.Box.Gaussian

open Purelib.Integration.Energy

open Purelib.Integration.Energy.Cell
open _root_.Purelib.Integration.Energy renaming Cell -> Cell

open Purelib.Integration.Path.Lifted

open Purelib.Integration.Polynomial

open Purelib.Integration.Polynomial.Gaussian.Path.Basic

open Purelib.Integration.Program.Gaussian.Sampling

open Purelib.LinearAlgebra.Gaussian

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Polynomial.Clearance.Box

open Purelib.Polynomial.Geometry

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Topology

open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Roots.SquareRoot.Preparation.Bank

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes

open Purelib.Topology.Polygon.Stokes.Commutator

section
section
@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

/-!
# Genus-one canonical face energy lower certificates
-/

open Purelib.Data.Gaussian.Norm.Basic (normSq_eq_canonical)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (PeriodData sampledMatrix sampledMatrix_apply)

/-- First triangle of the canonical genus-one commutator polygon `0, a, a+b, b`, using the conjugate/value energy
primitive. -/
def genusOneUnitFirstTriangleEnergy
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) : Fraction.Rational :=
  let a := Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0)
  let b := Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0)
  AffineTriangle.primitiveTriangleEnergy
    PrimitivePoint.zero a (a.add b)

/-- Second triangle of the same canonical handle subdivision. -/
def genusOneUnitSecondTriangleEnergy
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) : Fraction.Rational :=
  let a := Polygon.energyPrimitivePoint (sampledMatrix data.aMatrix sampleIndex 0 0)
  let b := Polygon.energyPrimitivePoint (sampledMatrix data.bMatrix sampleIndex 0 0)
  AffineTriangle.primitiveTriangleEnergy
    PrimitivePoint.zero (a.add b) b

/-- The diagonal subdivision splits the handle energy into two equal oriented triangles. -/
theorem genusOneUnitFirstTriangleEnergy_eq_second
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    genusOneUnitFirstTriangleEnergy data sampleIndex =
      genusOneUnitSecondTriangleEnergy data sampleIndex := by
  unfold genusOneUnitFirstTriangleEnergy
    genusOneUnitSecondTriangleEnergy
  rw [AffineTriangle.primitiveTriangleEnergy_zero_left_add,
    AffineTriangle.primitiveTriangleEnergy_zero_add_right]

/-- The two canonical triangle energies add to the displayed unit second-bilinear period pairing. -/
theorem genusOneUnitTriangleEnergy_add_eq_raw
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    genusOneUnitFirstTriangleEnergy data sampleIndex +
        genusOneUnitSecondTriangleEnergy data sampleIndex =
      unnormalizedEnergyForm
        genusOneUnitCoefficients
        (sampledMatrix data.aMatrix sampleIndex)
        (sampledMatrix data.bMatrix sampleIndex) := by
  unfold genusOneUnitFirstTriangleEnergy
    genusOneUnitSecondTriangleEnergy
  rw [AffineTriangle.primitiveTriangleEnergy_zero_left_add,
    AffineTriangle.primitiveTriangleEnergy_zero_add_right]
  unfold Polygon.energyPrimitivePoint unnormalizedEnergyForm
  rw [periodPairingEnergy_one_eq]
  simp only [periodCombination_genusOne_unit,
    Basic.sub_im,
    Basic.mul_im,
    Fraction.Field.div_eq_mul_inv_direct]
  rw [show (2 : Fraction.Rational)⁻¹ = 2 * (4 : Fraction.Rational)⁻¹ by decide]
  ring1

/-- The direct A-program reading at one explicitly displayed internal refinement index. -/
def genusOneDirectASample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (index : Nat) : Basic.Canonical :=
  ((data.aProgram 0 0).integral.model index).integralSample

/-- The direct B-program reading at one explicitly displayed internal refinement index. -/
def genusOneDirectBSample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (index : Nat) : Basic.Canonical :=
  ((data.bProgram 0 0).integral.model index).integralSample

/-- Antisymmetric genus-one pairing of two independently refined direct program readings. -/
def genusOneDirectPairing
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (aIndex bIndex : Nat) : Basic.Canonical :=
  let a := genusOneDirectASample data aIndex
  let b := genusOneDirectBSample data bIndex
  a.conj * b - b.conj * a

/-- A synchronized named A-period sample is definitionally a direct reading of its originating finite refinement
program. -/
theorem sampledAEntry_eq_direct
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    sampledMatrix data.aMatrix sampleIndex 0 0 =
      genusOneDirectASample data
        (Readback.resampledRefinementIndex
          (data.aProgram 0 0).integral sampleIndex) := by
  rw [sampledMatrix_apply, PeriodData.aMatrix_apply]
  rfl

/-- The analogous direct-reading identity for the B-period. -/
theorem sampledBEntry_eq_direct
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    sampledMatrix data.bMatrix sampleIndex 0 0 =
      genusOneDirectBSample data
        (Readback.resampledRefinementIndex
          (data.bProgram 0 0).integral sampleIndex) := by
  rw [sampledMatrix_apply, PeriodData.bMatrix_apply]
  rfl

/-- Synchronized finite approximation to the antisymmetric genus-one period pairing `conj(A) B - conj(B) A`. The
construction retains the same sampler index in all four factors and binds each period sample once, so its geometric tail
estimate applies directly to the canonical commutator face without re-running either finite period program inside the
pointwise product. -/
def genusOnePairingApproximation
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) :
    GeometricApproximation :=
  let a := GeometricApproximation.ofNamed
    (data.aMatrix 0 0).name
  let b := GeometricApproximation.ofNamed
    (data.bMatrix 0 0).name
  let base := GeometricApproximation.sub
    (GeometricApproximation.mul
      (GeometricApproximation.conj a) b)
    (GeometricApproximation.mul
      (GeometricApproximation.conj b) a)
  { sample := fun sampleIndex =>
      let aSample := a.sample sampleIndex
      let bSample := b.sample sampleIndex
      aSample.conj * bSample - bSample.conj * aSample
    errorScale := base.errorScale
    errorScale_nonneg := base.errorScale_nonneg
    later_close := by
      intro earlier later order
      change Norm.Basic.normSq
          (base.sample later - base.sample earlier) <=
        quarterRadius base.errorScale earlier
      exact base.later_close order
    centerBound := base.centerBound
    centerBound_nonneg := base.centerBound_nonneg
    sample_bounded := by
      intro sampleIndex
      change Norm.Basic.normSq
          (base.sample sampleIndex) <= base.centerBound
      exact base.sample_bounded sampleIndex }

/-- Each retained pairing sample is the antisymmetrized product of the same synchronized A and B samples. -/
@[simp] theorem genusOnePairingApproximation_sample
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    (genusOnePairingApproximation data).sample sampleIndex =
      Basic.Canonical.conj
          (sampledMatrix data.aMatrix sampleIndex 0 0) *
        sampledMatrix data.bMatrix sampleIndex 0 0 -
      Basic.Canonical.conj
          (sampledMatrix data.bMatrix sampleIndex 0 0) *
        sampledMatrix data.aMatrix sampleIndex 0 0 := by
  simp only [genusOnePairingApproximation,
    GeometricApproximation.ofNamed_sample,
    sampledMatrix_apply, -eq_self, -iff_self]
  rfl

/-- The first commutator triangle is exactly one quarter of the imaginary antisymmetric period pairing at the same
finite sample index. -/
theorem
  genusOneUnitFirstTriangleEnergy_eq_pairing_im_div_four
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (sampleIndex : Nat) :
    genusOneUnitFirstTriangleEnergy data sampleIndex =
      ((genusOnePairingApproximation data).sample sampleIndex).im / 4 :=
        by
  unfold genusOneUnitFirstTriangleEnergy
  rw [AffineTriangle.primitiveTriangleEnergy_zero_left_add]
  rw [genusOnePairingApproximation_sample]
  rfl

/-- A direct-program form of the canonical genus-one face bound. It is deliberately asynchronous: the productive A and B
names can answer one external request using different internal refinement indices. Proving the bound for every displayed
pair of direct readings therefore suffices for the actual synchronized named matrix. -/
structure DirectGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- Every independently indexed original A/B pair satisfies the canonical half-face energy lower bound. -/ lower :
    forall aIndex bIndex : Nat,
    genusOneRawEnergy curve / 2 <=
      (genusOneDirectPairing data aIndex bIndex).im / 4

/-- Tail-only direct-program form of the canonical face theorem. The first external sample has already advanced each
originating refinement program to its independently computed initial accuracy index; only direct readings at or beyond
those two finite indices can occur in the named period matrix. -/
structure DirectTailGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- Every original A/B pair beyond its own initial resampling index satisfies the canonical half-face lower bound. -/
    lower : forall aIndex bIndex : Nat,
    Readback.resampledRefinementIndex (data.aProgram 0 0).integral 0 <= aIndex ->
    Readback.resampledRefinementIndex (data.bProgram 0 0).integral 0 <= bIndex ->
    genusOneRawEnergy curve / 2 <=
      (genusOneDirectPairing data aIndex bIndex).im / 4

/-- Minimal local genus-one face theorem. The reference box energy is split equally across the two canonical commutator
triangles, so only one local triangle inequality is independent. -/
structure GenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- Every synchronized first canonical triangle dominates half of the unit reference energy. -/ lower : forall
    sampleIndex : Nat,
    genusOneRawEnergy curve / 2 <=
      genusOneUnitFirstTriangleEnergy data sampleIndex

namespace DirectGenusOneCanonicalFaceLowerCertificate

/-- Transport a direct-program lower theorem through the exact finite sampler indices selected independently for the A
and B names. -/
theorem
  toCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : DirectGenusOneCanonicalFaceLowerCertificate data) :
    GenusOneCanonicalFaceLowerCertificate data where
  lower := by
    intro sampleIndex
    rw [genusOneUnitFirstTriangleEnergy_eq_pairing_im_div_four,
      genusOnePairingApproximation_sample,
      sampledAEntry_eq_direct,
        sampledBEntry_eq_direct]
    exact certificate.lower
      (Readback.resampledRefinementIndex
        (data.aProgram 0 0).integral sampleIndex)
      (Readback.resampledRefinementIndex
        (data.bProgram 0 0).integral sampleIndex)

end DirectGenusOneCanonicalFaceLowerCertificate

namespace DirectTailGenusOneCanonicalFaceLowerCertificate

/-- Transport a tail theorem for the two direct refinement programs through the monotonically advancing internal indices
selected by named sampling. -/
theorem
  toCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : DirectTailGenusOneCanonicalFaceLowerCertificate data)
      :
    GenusOneCanonicalFaceLowerCertificate data where
  lower := by
    intro sampleIndex
    rw [genusOneUnitFirstTriangleEnergy_eq_pairing_im_div_four,
      genusOnePairingApproximation_sample,
      sampledAEntry_eq_direct,
        sampledBEntry_eq_direct]
    exact certificate.lower
      (Readback.resampledRefinementIndex
        (data.aProgram 0 0).integral sampleIndex)
      (Readback.resampledRefinementIndex
        (data.bProgram 0 0).integral sampleIndex)
      (Readback.resampledRefinementIndex_zero_le
        (data.aProgram 0 0).integral sampleIndex)
      (Readback.resampledRefinementIndex_zero_le
        (data.bProgram 0 0).integral sampleIndex)

end DirectTailGenusOneCanonicalFaceLowerCertificate

/-- A uniform squared-movement allowance for the independently advancing direct A/B readings after the first public
sample. Each period program is compared with its own initial internal index, so no artificial synchronization of the two
executable refiners is required. -/
def genusOneDirectTailMovementBound
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) : Fraction.Rational :=
  let aProgram := (data.aProgram 0 0).integral
  let bProgram := (data.bProgram 0 0).integral
  let aAnchor := Readback.resampledRefinementIndex aProgram 0
  let bAnchor := Readback.resampledRefinementIndex bProgram 0
  8 *
    (quarterRadius aProgram.errorScale aAnchor *
        bProgram.centerBound +
      aProgram.centerBound *
        quarterRadius bProgram.errorScale bAnchor)

/-- Independent later A/B readings move their antisymmetric pairing by at most the displayed finite rectangle-tail
allowance. The factor eight pays first for the two product differences and then for antisymmetrization. -/
theorem genusOneDirectPairing_sub_anchor_normSq_le
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (aIndex bIndex : Nat)
    (aOrder :
      Readback.resampledRefinementIndex (data.aProgram 0 0).integral 0 <= aIndex)
    (bOrder :
      Readback.resampledRefinementIndex (data.bProgram 0 0).integral 0 <= bIndex) :
    Norm.Basic.normSq
        (genusOneDirectPairing data aIndex bIndex -
          genusOneDirectPairing data
            (Readback.resampledRefinementIndex (data.aProgram 0 0).integral 0)
            (Readback.resampledRefinementIndex (data.bProgram 0 0).integral 0)) <=
      genusOneDirectTailMovementBound data := by
  let aProgram := (data.aProgram 0 0).integral
  let bProgram := (data.bProgram 0 0).integral
  let aAnchor := Readback.resampledRefinementIndex aProgram 0
  let bAnchor := Readback.resampledRefinementIndex bProgram 0
  let a := genusOneDirectASample data aIndex
  let b := genusOneDirectBSample data bIndex
  let aBase := genusOneDirectASample data aAnchor
  let bBase := genusOneDirectBSample data bAnchor
  let productDifference := a.conj * b - aBase.conj * bBase
  have aReadback : a = (aProgram.model aIndex).integralSample := rfl
  have bReadback : b = (bProgram.model bIndex).integralSample := rfl
  have aBaseReadback : aBase = (aProgram.model aAnchor).integralSample := rfl
  have bBaseReadback : bBase = (bProgram.model bAnchor).integralSample := rfl
  have conjugateReadback (value : Basic.Canonical) :
      value.conj = Basic.conj value := rfl
  have aMovement :
      Norm.Basic.normSq (a - aBase) <=
        quarterRadius aProgram.errorScale aAnchor := by
    have scalar := aProgram.later_close (earlier := aAnchor) (later := aIndex) aOrder
    rw [← aReadback, ← aBaseReadback] at scalar
    rw [normSq_eq_canonical]
    exact scalar
  have bMovement :
      Norm.Basic.normSq (b - bBase) <=
        quarterRadius bProgram.errorScale bAnchor := by
    have scalar := bProgram.later_close (earlier := bAnchor) (later := bIndex) bOrder
    rw [← bReadback, ← bBaseReadback] at scalar
    rw [normSq_eq_canonical]
    exact scalar
  have aBaseBound :
      Norm.Basic.normSq aBase <=
        aProgram.centerBound :=
    by
      have scalar := aProgram.sample_bounded aAnchor
      rw [← aBaseReadback] at scalar
      rw [normSq_eq_canonical]
      exact scalar
  have bBound :
      Norm.Basic.normSq b <=
        bProgram.centerBound :=
    by
      have scalar := bProgram.sample_bounded bIndex
      rw [← bReadback] at scalar
      rw [normSq_eq_canonical]
      exact scalar
  have productIdentity :
      productDifference =
        (a - aBase).conj * b + aBase.conj * (b - bBase) := by
    apply Basic.ext <;>
      simp only [productDifference,
        Basic.Canonical.conj,
        Basic.sub_re,
        Basic.sub_im,
        Basic.add_re,
        Basic.add_im,
        Basic.mul_re,
        Basic.mul_im] <;> ring1
  have firstProduct :
      Norm.Basic.normSq ((a - aBase).conj * b) <=
        quarterRadius aProgram.errorScale aAnchor *
          bProgram.centerBound := by
    rw [Norm.Basic.normSq_mul, conjugateReadback,
      Norm.Basic.normSq_conj]
    exact Arithmetic.mul_le_mul_direct aMovement bBound
      (Norm.Basic.normSq_nonneg _)
      (quarterRadius_nonneg
        aProgram.errorScale_nonneg aAnchor)
  have secondProduct :
      Norm.Basic.normSq
          (aBase.conj * (b - bBase)) <=
        aProgram.centerBound *
          quarterRadius bProgram.errorScale bAnchor := by
    rw [Norm.Basic.normSq_mul, conjugateReadback,
      Norm.Basic.normSq_conj]
    exact Arithmetic.mul_le_mul_direct aBaseBound bMovement
      (Norm.Basic.normSq_nonneg _)
      aProgram.centerBound_nonneg
  have productBound :
      Norm.Basic.normSq productDifference <=
        2 *
          (quarterRadius aProgram.errorScale aAnchor *
              bProgram.centerBound +
            aProgram.centerBound *
              quarterRadius bProgram.errorScale
                bAnchor) := by
    rw [productIdentity]
    exact (Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add firstProduct secondProduct) (by decide))
  have pairingIdentity :
      genusOneDirectPairing data aIndex bIndex -
          genusOneDirectPairing data aAnchor bAnchor =
        productDifference - productDifference.conj := by
    apply Basic.ext <;>
      simp only [genusOneDirectPairing, a, b, aBase, bBase,
        productDifference,
        Basic.Canonical.conj,
        Basic.sub_re,
        Basic.sub_im,
        Basic.mul_re,
        Basic.mul_im] <;> ring1
  rw [pairingIdentity]
  calc
    Norm.Basic.normSq
        (productDifference - productDifference.conj) <=
      2 *
        (Norm.Basic.normSq productDifference +
          Norm.Basic.normSq
            productDifference.conj) :=
      Norm.Bounds.normSq_sub_le_two _ _
    _ = 4 * Norm.Basic.normSq productDifference := by
      rw [conjugateReadback, Norm.Basic.normSq_conj]
      ring1
    _ <= 4 *
        (2 *
          (quarterRadius aProgram.errorScale aAnchor *
              bProgram.centerBound +
            aProgram.centerBound *
              quarterRadius bProgram.errorScale
                bAnchor)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct productBound
        (by decide)
    _ = genusOneDirectTailMovementBound data := by
      unfold genusOneDirectTailMovementBound aProgram bProgram aAnchor
        bAnchor
      ring1

/-- A uniform squared-movement allowance from the zeroth internal readings of the independently advancing direct A/B
programs. Unlike `genusOneDirectTailMovementBound`, this quantity contains no executable resampling index, so an
explicit example can normalize it using only the cached program scales and center bounds. -/
def genusOneDirectZeroMovementBound
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) : Fraction.Rational :=
  let aProgram := (data.aProgram 0 0).integral
  let bProgram := (data.bProgram 0 0).integral
  8 *
    (quarterRadius aProgram.errorScale 0 *
        bProgram.centerBound +
      aProgram.centerBound *
        quarterRadius bProgram.errorScale 0)

/-- Every pair of direct program readings is close to the pair at internal index zero. This deliberately spends the
coarser zeroth-index tail allowance in exchange for avoiding reduction of either executable resampling index. -/
theorem genusOneDirectPairing_sub_zero_normSq_le
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) (aIndex bIndex : Nat) :
    Norm.Basic.normSq
        (genusOneDirectPairing data aIndex bIndex -
          genusOneDirectPairing data 0 0) <=
      genusOneDirectZeroMovementBound data := by
  let aProgram := (data.aProgram 0 0).integral
  let bProgram := (data.bProgram 0 0).integral
  let a := genusOneDirectASample data aIndex
  let b := genusOneDirectBSample data bIndex
  let aBase := genusOneDirectASample data 0
  let bBase := genusOneDirectBSample data 0
  let productDifference := a.conj * b - aBase.conj * bBase
  have aReadback : a = (aProgram.model aIndex).integralSample := rfl
  have bReadback : b = (bProgram.model bIndex).integralSample := rfl
  have aBaseReadback : aBase = (aProgram.model 0).integralSample := rfl
  have bBaseReadback : bBase = (bProgram.model 0).integralSample := rfl
  have conjugateReadback (value : Basic.Canonical) :
      value.conj = Basic.conj value := rfl
  have aMovement :
      Norm.Basic.normSq (a - aBase) <=
        quarterRadius aProgram.errorScale 0 := by
    have scalar := aProgram.later_close (earlier := 0) (later := aIndex) (Nat.zero_le aIndex)
    rw [← aReadback, ← aBaseReadback] at scalar
    rw [normSq_eq_canonical]
    exact scalar
  have bMovement :
      Norm.Basic.normSq (b - bBase) <=
        quarterRadius bProgram.errorScale 0 := by
    have scalar := bProgram.later_close (earlier := 0) (later := bIndex) (Nat.zero_le bIndex)
    rw [← bReadback, ← bBaseReadback] at scalar
    rw [normSq_eq_canonical]
    exact scalar
  have aBaseBound :
      Norm.Basic.normSq aBase <=
        aProgram.centerBound :=
    by
      have scalar := aProgram.sample_bounded 0
      rw [← aBaseReadback] at scalar
      rw [normSq_eq_canonical]
      exact scalar
  have bBound :
      Norm.Basic.normSq b <=
        bProgram.centerBound :=
    by
      have scalar := bProgram.sample_bounded bIndex
      rw [← bReadback] at scalar
      rw [normSq_eq_canonical]
      exact scalar
  have productIdentity :
      productDifference =
        (a - aBase).conj * b + aBase.conj * (b - bBase) := by
    apply Basic.ext <;>
      simp only [productDifference,
        Basic.Canonical.conj,
        Basic.sub_re,
        Basic.sub_im,
        Basic.add_re,
        Basic.add_im,
        Basic.mul_re,
        Basic.mul_im] <;> ring1
  have firstProduct :
      Norm.Basic.normSq ((a - aBase).conj * b) <=
        quarterRadius aProgram.errorScale 0 *
          bProgram.centerBound := by
    rw [Norm.Basic.normSq_mul, conjugateReadback,
      Norm.Basic.normSq_conj]
    exact Arithmetic.mul_le_mul_direct aMovement bBound
      (Norm.Basic.normSq_nonneg _)
      (quarterRadius_nonneg
        aProgram.errorScale_nonneg 0)
  have secondProduct :
      Norm.Basic.normSq
          (aBase.conj * (b - bBase)) <=
        aProgram.centerBound *
          quarterRadius bProgram.errorScale 0 := by
    rw [Norm.Basic.normSq_mul, conjugateReadback,
      Norm.Basic.normSq_conj]
    exact Arithmetic.mul_le_mul_direct aBaseBound bMovement
      (Norm.Basic.normSq_nonneg _)
      aProgram.centerBound_nonneg
  have productBound :
      Norm.Basic.normSq productDifference <=
        2 *
          (quarterRadius aProgram.errorScale 0 *
              bProgram.centerBound +
            aProgram.centerBound *
              quarterRadius bProgram.errorScale 0) := by
    rw [productIdentity]
    exact (Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (add_le_add firstProduct secondProduct) (by decide))
  have pairingIdentity :
      genusOneDirectPairing data aIndex bIndex -
          genusOneDirectPairing data 0 0 =
        productDifference - productDifference.conj := by
    apply Basic.ext <;>
      simp only [genusOneDirectPairing, a, b, aBase, bBase,
        productDifference,
        Basic.Canonical.conj,
        Basic.sub_re,
        Basic.sub_im,
        Basic.mul_re,
        Basic.mul_im] <;> ring1
  rw [pairingIdentity]
  calc
    Norm.Basic.normSq
        (productDifference - productDifference.conj) <=
      2 *
        (Norm.Basic.normSq productDifference +
          Norm.Basic.normSq
            productDifference.conj) :=
      Norm.Bounds.normSq_sub_le_two _ _
    _ = 4 * Norm.Basic.normSq productDifference := by
      rw [conjugateReadback, Norm.Basic.normSq_conj]
      ring1
    _ <= 4 *
        (2 *
          (quarterRadius aProgram.errorScale 0 *
              bProgram.centerBound +
            aProgram.centerBound *
              quarterRadius bProgram.errorScale 0)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct productBound
        (by decide)
    _ = genusOneDirectZeroMovementBound data := by
      unfold genusOneDirectZeroMovementBound aProgram bProgram
      ring1

/-- Finite asynchronous tail certificate for the canonical genus-one face. One exact positive margin at the pair of
first internal readings controls all later independently refined A/B readings when the rectangle-tail movement is
smaller than the squared margin. -/
structure
  AnchoredDirectTailGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- The direct pairing at the two original initial resampling indices has a strictly positive margin above four times
    the required half-energy floor. -/ tailMarginPositive :
    0 <
      (genusOneDirectPairing data
        (Readback.resampledRefinementIndex (data.aProgram 0 0).integral 0)
        (Readback.resampledRefinementIndex (data.bProgram 0 0).integral 0)).im -
          4 * (genusOneRawEnergy curve / 2)
  /-- The retained direct tail movement bound is strictly below the square of the positive anchor margin. -/
    tailMovementSmall :
    genusOneDirectTailMovementBound data <
      ((genusOneDirectPairing data
        (Readback.resampledRefinementIndex (data.aProgram 0 0).integral 0)
        (Readback.resampledRefinementIndex (data.bProgram 0 0).integral 0)).im -
          4 * (genusOneRawEnergy curve / 2)) ^ 2

namespace AnchoredDirectTailGenusOneCanonicalFaceLowerCertificate

/-- Promote one finite asynchronous anchor calculation to the universal direct-tail face inequality. -/
theorem
  toDirectTailGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate :
      AnchoredDirectTailGenusOneCanonicalFaceLowerCertificate data) :
    DirectTailGenusOneCanonicalFaceLowerCertificate data where
  lower := by
    intro aIndex bIndex aOrder bOrder
    let target := genusOneRawEnergy curve / 2
    let aAnchor :=
      Readback.resampledRefinementIndex (data.aProgram 0 0).integral 0
    let bAnchor :=
      Readback.resampledRefinementIndex (data.bProgram 0 0).integral 0
    let anchorValue := (genusOneDirectPairing data aAnchor bAnchor).im
    let sampleValue := (genusOneDirectPairing data aIndex bIndex).im
    let margin := anchorValue - 4 * target
    have marginPositive : 0 < margin := certificate.tailMarginPositive
    apply (Field.le_div_iff_pos
      (by decide : (0 : Fraction.Rational) < 4)).2
    change target * 4 <= sampleValue
    by_cases enough : 4 * target <= sampleValue
    · simpa only [mul_comm target] using enough
    · have sampleBelow : sampleValue < 4 * target :=
        Arithmetic.lt_of_not_ge_direct enough
      have marginBelowDifference :
          margin < anchorValue - sampleValue :=
        Arithmetic.sub_lt_sub_left_direct
          sampleBelow anchorValue
      have differencePositive : 0 < anchorValue - sampleValue :=
        marginPositive.trans marginBelowDifference
      have firstProduct :
          margin * margin < margin * (anchorValue - sampleValue) :=
        Arithmetic.mul_lt_mul_of_pos_left_direct
          marginPositive marginBelowDifference
      have secondProduct :
          margin * (anchorValue - sampleValue) <
            (anchorValue - sampleValue) * (anchorValue - sampleValue) :=
        Arithmetic.mul_lt_mul_of_pos_right_direct
          marginBelowDifference differencePositive
      have squareStrict :
          margin ^ 2 < (anchorValue - sampleValue) ^ 2 := by
        simpa only [pow_two] using firstProduct.trans secondProduct
      have imaginarySquareLe :
          (anchorValue - sampleValue) ^ 2 <=
            Norm.Basic.normSq
              (genusOneDirectPairing data aIndex bIndex -
                genusOneDirectPairing data aAnchor bAnchor) := by
        change (anchorValue - sampleValue) ^ 2 <=
          ((genusOneDirectPairing data aIndex bIndex).re -
              (genusOneDirectPairing data aAnchor bAnchor).re) ^ 2 +
            (sampleValue - anchorValue) ^ 2
        have reflected :
            (anchorValue - sampleValue) ^ 2 =
              (sampleValue - anchorValue) ^ 2 := by ring1
        rw [reflected]
        exact le_add_of_nonneg_left
          (Arithmetic.sq_nonneg_direct _)
      have movement := genusOneDirectPairing_sub_anchor_normSq_le
        data aIndex bIndex aOrder bOrder
      have forbidden : margin ^ 2 < genusOneDirectTailMovementBound data
        :=
        squareStrict.trans_le (imaginarySquareLe.trans movement)
      have cycle := certificate.tailMovementSmall.trans forbidden
      exact (lt_irrefl _ cycle).elim

/-- Direct route from the finite asynchronous anchor to the canonical face certificate consumed by the finite Riemann
period theorem. -/
theorem
  toCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate :
      AnchoredDirectTailGenusOneCanonicalFaceLowerCertificate data) :
    GenusOneCanonicalFaceLowerCertificate data :=
  certificate.toDirectTailGenusOneCanonicalFaceLowerCertificate.toCanonicalFaceLowerCertificate

end AnchoredDirectTailGenusOneCanonicalFaceLowerCertificate

/-- Finite zero-anchor certificate for the canonical genus-one face. It asks for one exact positive margin at internal
index zero and compares the coarser zero-index rectangle-tail allowance with its square. In return, it controls all
direct readings and never mentions an executable resampling index. -/
structure
  AnchoredDirectZeroGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- At original internal index zero, the direct pairing imaginary part exceeds four times the required half-energy
    floor. -/ zeroMarginPositive :
    0 < (genusOneDirectPairing data 0 0).im -
      4 * (genusOneRawEnergy curve / 2)
  /-- The all-index movement bound is strictly below the square of the retained positive index-zero margin. -/
    zeroMovementSmall :
    genusOneDirectZeroMovementBound data <
      ((genusOneDirectPairing data 0 0).im -
        4 * (genusOneRawEnergy curve / 2)) ^ 2

namespace AnchoredDirectZeroGenusOneCanonicalFaceLowerCertificate

/-- Promote the finite index-zero calculation to a lower theorem for every pair of independently refined direct
readings. -/
theorem
  toDirectGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate :
      AnchoredDirectZeroGenusOneCanonicalFaceLowerCertificate data) :
    DirectGenusOneCanonicalFaceLowerCertificate data where
  lower := by
    intro aIndex bIndex
    let target := genusOneRawEnergy curve / 2
    let anchorValue := (genusOneDirectPairing data 0 0).im
    let sampleValue := (genusOneDirectPairing data aIndex bIndex).im
    let margin := anchorValue - 4 * target
    have marginPositive : 0 < margin := certificate.zeroMarginPositive
    apply (Field.le_div_iff_pos
      (by decide : (0 : Fraction.Rational) < 4)).2
    change target * 4 <= sampleValue
    by_cases enough : 4 * target <= sampleValue
    · simpa only [mul_comm target] using enough
    · have sampleBelow : sampleValue < 4 * target :=
        Arithmetic.lt_of_not_ge_direct enough
      have marginBelowDifference :
          margin < anchorValue - sampleValue :=
        Arithmetic.sub_lt_sub_left_direct
          sampleBelow anchorValue
      have differencePositive : 0 < anchorValue - sampleValue :=
        marginPositive.trans marginBelowDifference
      have firstProduct :
          margin * margin < margin * (anchorValue - sampleValue) :=
        Arithmetic.mul_lt_mul_of_pos_left_direct
          marginPositive marginBelowDifference
      have secondProduct :
          margin * (anchorValue - sampleValue) <
            (anchorValue - sampleValue) * (anchorValue - sampleValue) :=
        Arithmetic.mul_lt_mul_of_pos_right_direct
          marginBelowDifference differencePositive
      have squareStrict :
          margin ^ 2 < (anchorValue - sampleValue) ^ 2 := by
        simpa only [pow_two] using firstProduct.trans secondProduct
      have imaginarySquareLe :
          (anchorValue - sampleValue) ^ 2 <=
            Norm.Basic.normSq
              (genusOneDirectPairing data aIndex bIndex -
                genusOneDirectPairing data 0 0) := by
        change (anchorValue - sampleValue) ^ 2 <=
          ((genusOneDirectPairing data aIndex bIndex).re -
              (genusOneDirectPairing data 0 0).re) ^ 2 +
            (sampleValue - anchorValue) ^ 2
        have reflected :
            (anchorValue - sampleValue) ^ 2 =
              (sampleValue - anchorValue) ^ 2 := by ring1
        rw [reflected]
        exact le_add_of_nonneg_left
          (Arithmetic.sq_nonneg_direct _)
      have movement := genusOneDirectPairing_sub_zero_normSq_le
        data aIndex bIndex
      have forbidden : margin ^ 2 < genusOneDirectZeroMovementBound data
        :=
        squareStrict.trans_le (imaginarySquareLe.trans movement)
      have cycle := certificate.zeroMovementSmall.trans forbidden
      exact (lt_irrefl _ cycle).elim

/-- Direct route from a finite index-zero calculation to the canonical face certificate consumed by the finite Riemann
period theorem. -/
theorem
  toCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate :
      AnchoredDirectZeroGenusOneCanonicalFaceLowerCertificate data) :
    GenusOneCanonicalFaceLowerCertificate data :=
  certificate.toDirectGenusOneCanonicalFaceLowerCertificate.toCanonicalFaceLowerCertificate

end AnchoredDirectZeroGenusOneCanonicalFaceLowerCertificate

/-- Finite form of the canonical genus-one face lower theorem. Only the samples before `anchor` are checked separately.
One positive imaginary margin at the anchor, together with a squared geometric tail bound smaller than that margin,
controls every later sample. -/
structure AnchoredGenusOneCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    (data : PeriodData curve) where
  /-- The retained synchronized sample index separating the checked finite prefix from the controlled tail. -/ anchor :
    Nat
  /-- Every synchronized sample before the retained anchor satisfies the canonical half-face lower bound. -/
    prefix_lower : forall sampleIndex, sampleIndex < anchor ->
    genusOneRawEnergy curve / 2 <=
      genusOneUnitFirstTriangleEnergy data sampleIndex
  /-- The synchronized pairing imaginary part at the retained anchor strictly exceeds four times the required
    half-energy floor. -/ tailMarginPositive :
    0 < ((genusOnePairingApproximation data).sample anchor).im -
      4 * (genusOneRawEnergy curve / 2)
  /-- The geometric error radius at the retained anchor is strictly below its positive margin squared. -/
    tailMovementSmall :
    quarterRadius
        (genusOnePairingApproximation data).errorScale anchor <
      (((genusOnePairingApproximation data).sample anchor).im -
        4 * (genusOneRawEnergy curve / 2)) ^ 2

constructive_injectivity AnchoredGenusOneCanonicalFaceLowerCertificate

namespace AnchoredGenusOneCanonicalFaceLowerCertificate

/-- Promote the bounded prefix and one tail check to the universal canonical face lower theorem. The proof compares
imaginary-coordinate motion with the full Gaussian squared-motion bound; it uses no limit or completeness principle. -/
theorem
  toCanonicalFaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : AnchoredGenusOneCanonicalFaceLowerCertificate data) :
    GenusOneCanonicalFaceLowerCertificate data where
  lower := by
    intro sampleIndex
    by_cases before : sampleIndex < certificate.anchor
    · exact certificate.prefix_lower sampleIndex before
    · have order : certificate.anchor <= sampleIndex := Nat.le_of_not_gt before
      let approximation := genusOnePairingApproximation data
      let target := genusOneRawEnergy curve / 2
      let anchorValue := (approximation.sample certificate.anchor).im
      let sampleValue := (approximation.sample sampleIndex).im
      let margin := anchorValue - 4 * target
      have marginPositive : 0 < margin := certificate.tailMarginPositive
      have movement := approximation.later_close order
      have targetOriented :
          genusOneUnitFirstTriangleEnergy data sampleIndex =
            sampleValue / 4 := by
        exact genusOneUnitFirstTriangleEnergy_eq_pairing_im_div_four
          data sampleIndex
      rw [targetOriented]
      apply (Field.le_div_iff_pos
        (by decide : (0 : Fraction.Rational) < 4)).2
      change target * 4 <= sampleValue
      by_cases enough : 4 * target <= sampleValue
      · simpa only [mul_comm target] using enough
      · have sampleBelow : sampleValue < 4 * target :=
          Arithmetic.lt_of_not_ge_direct enough
        have marginBelowDifference :
            margin < anchorValue - sampleValue :=
          Arithmetic.sub_lt_sub_left_direct
            sampleBelow anchorValue
        have differencePositive : 0 < anchorValue - sampleValue :=
          marginPositive.trans marginBelowDifference
        have firstProduct :
            margin * margin < margin * (anchorValue - sampleValue) :=
          Arithmetic.mul_lt_mul_of_pos_left_direct
            marginPositive marginBelowDifference
        have secondProduct :
            margin * (anchorValue - sampleValue) <
              (anchorValue - sampleValue) * (anchorValue - sampleValue) :=
          Arithmetic.mul_lt_mul_of_pos_right_direct
            marginBelowDifference differencePositive
        have squareStrict :
            margin ^ 2 < (anchorValue - sampleValue) ^ 2 := by
          simpa only [pow_two] using firstProduct.trans secondProduct
        have imaginarySquareLe :
            (anchorValue - sampleValue) ^ 2 <=
              Norm.Basic.normSq
                (approximation.sample sampleIndex -
                  approximation.sample certificate.anchor) := by
          change (anchorValue - sampleValue) ^ 2 <=
            ((approximation.sample sampleIndex).re -
                (approximation.sample certificate.anchor).re) ^ 2 +
              (sampleValue - anchorValue) ^ 2
          have reflected :
              (anchorValue - sampleValue) ^ 2 =
                (sampleValue - anchorValue) ^ 2 := by ring1
          rw [reflected]
          exact le_add_of_nonneg_left
            (Arithmetic.sq_nonneg_direct _)
        have forbidden : margin ^ 2 <
            quarterRadius approximation.errorScale
              certificate.anchor :=
          squareStrict.trans_le (imaginarySquareLe.trans movement)
        have cycle := certificate.tailMovementSmall.trans forbidden
        exact (lt_irrefl _ cycle).elim

end AnchoredGenusOneCanonicalFaceLowerCertificate

namespace GenusOneCanonicalFaceLowerCertificate

/-- Package the derived unit surface inequality at every synchronized sample. -/
theorem
  toUnitSurfaceLowerCertificate
    {curve : Basic.HyperellipticCurve 1}
    {data : PeriodData curve}
    (certificate : GenusOneCanonicalFaceLowerCertificate data) :
    GenusOneUnitSurfaceLowerCertificate data where
  lower := by
    intro sampleIndex
    have secondLower :
        genusOneRawEnergy curve / 2 <=
          genusOneUnitSecondTriangleEnergy data sampleIndex := by
      rw [← genusOneUnitFirstTriangleEnergy_eq_second data sampleIndex]
      exact certificate.lower sampleIndex
    calc
      genusOneRawEnergy curve =
          genusOneRawEnergy curve / 2 +
            genusOneRawEnergy curve / 2 := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        calc
          genusOneRawEnergy curve =
              genusOneRawEnergy curve *
                ((2 : Fraction.Rational)⁻¹ + (2 : Fraction.Rational)⁻¹) := by
            rw [show (2 : Fraction.Rational)⁻¹ + (2 : Fraction.Rational)⁻¹ = 1 by decide]
            ring1
          _ = genusOneRawEnergy curve * 2⁻¹ +
              genusOneRawEnergy curve * 2⁻¹ := by
            ring1
      _ <= genusOneUnitFirstTriangleEnergy data sampleIndex +
          genusOneUnitSecondTriangleEnergy data sampleIndex :=
        add_le_add (certificate.lower sampleIndex) secondLower
      _ = unnormalizedEnergyForm
          genusOneUnitCoefficients
          (sampledMatrix data.aMatrix sampleIndex)
          (sampledMatrix data.bMatrix sampleIndex) :=
        genusOneUnitTriangleEnergy_add_eq_raw data sampleIndex

end GenusOneCanonicalFaceLowerCertificate

end Purelib.Curves.Hyperelliptic.Integration.Surface.Energy

end
