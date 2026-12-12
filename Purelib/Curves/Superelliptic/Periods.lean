module

public import Purelib.Approximation.Matrix
public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.LinearAlgebra.Gaussian.QuadraticForm
public import Purelib.Integration.Rectangular.RawEnergyTail
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient.Requests
public import Purelib.Integration.Periods.NamedMatrixActionBound
public import Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity
import Purelib.Approximation.Matrix.Operational.Bilinear
import Purelib.Curves.Superelliptic.Periods.DegreeOne
import Purelib.Curves.Superelliptic.Periods.HigherDegree
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient.Comparison
import Purelib.Tactic.QuotientFreeOmega

/-!
# Uniform curve-only finite Riemann period theorem for superelliptic curves

Provides the uniform `SuperellipticPeriods` owner and `Curve.preparePeriods`
entry point for every squarefree superelliptic curve `y^m = f(x)` with `m ≥ 2`
and `deg(f) ≥ 1`, dispatching degree 1 to `Curve.prepareDegreeOnePeriods` and
higher degrees to `Curve.prepareHigherDegreePeriods`.
-/

namespace Purelib.Curves.Superelliptic

open Purelib.Approximation.Matrix (sampleMatrix)
open Purelib.Approximation.Matrix.Operational.Bilinear (normalize_left_mul_equivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (gaussianVectorOfRational)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
  (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Curves.Hyperelliptic.Integration (RawEnergyTail)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScaledInverseCertificate TailSynchronizedPreparation TailSynchronizedReading
    matrixMul normalize prepareTailSynchronizedQuotient prepareTailSynchronizedReading transpose)
open Purelib.Curves.Hyperelliptic.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)

/-- View any bounded superelliptic curve under the default `DegreeCertificate` shape while preserving
its exact defining polynomial, squarefree certificate, and differential dimension definitionally. -/
@[expose] public def Curve.withDefaultShape {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : Curve sheets where
  polynomial := curve.polynomial
  nonzero := curve.nonzero
  squarefree := curve.squarefree
  degreeShape := ⟨curve.degreePositive, curve.sheetsAtLeastTwo⟩

/-- The differential dimension of any bounded superelliptic curve equals its gcd-corrected genus. -/
public theorem Curve.differentialDimension_eq_genus_of_bounds {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.differentialDimension = curve.genusCertificate.genus :=
  curve.differentialDimension_eq_genus

/-- Normalized period matrix `Ω = A⁻¹ B`, synchronized quotient and Riemann bilinear relations. -/
public structure SuperellipticPeriodsNormalized {g : Nat} (aMatrix bMatrix : NamedMatrix g)
    (scalarFloor : ScalarTailLowerCertificate aMatrix) where
  /-- The retained scaled inverse certificate on the A-period matrix. -/
  aInverse : ScaledInverseCertificate aMatrix
  /-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
  omega : NamedMatrix g
  /-- Defining equation `Ω = A⁻¹ B`. -/
  omega_eq : omega = normalize aMatrix bMatrix aInverse
  /-- The synchronized tail quotient certifying strict positivity of `Im(Ω)`. -/
  synchronized : TailSynchronizedPreparation aMatrix bMatrix scalarFloor
  /-- First Riemann bilinear relation `A Bᵀ = B Aᵀ`. -/
  periodRelation : MatrixEquivalent (matrixMul aMatrix (transpose bMatrix))
    (matrixMul bMatrix (transpose aMatrix))
  /-- Symmetry `Ω = Ωᵀ` of the normalized period matrix. -/
  symmetry : MatrixEquivalent omega (transpose omega)

/-- Complete curve-only finite Riemann period theorem package for a superelliptic curve `y^m = f(x)`
with `m ≥ 2` and positive-degree squarefree `f`. -/
public structure SuperellipticPeriods {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) where
  /-- The retained named A-period matrix over the curve's holomorphic differential basis. -/
  aMatrix : NamedMatrix curve.differentialDimension
  /-- The retained named B-period matrix over the curve's holomorphic differential basis. -/
  bMatrix : NamedMatrix curve.differentialDimension
  /-- The retained raw unnormalized A/B energy tail. -/
  rawEnergy : RawEnergyTail aMatrix bMatrix
  /-- The retained uniform action bound on the A-period matrix. -/
  aBound : UniformActionBound aMatrix
  /-- The retained uniform action bound on the B-period matrix. -/
  bBound : UniformActionBound bMatrix
  /-- The retained scalar tail lower certificate on det(A). -/
  scalarFloor : ScalarTailLowerCertificate aMatrix
  /-- The normalized period matrix `Ω = A⁻¹ B`, synchronized quotient and Riemann bilinear relations. -/
  normalized : SuperellipticPeriodsNormalized aMatrix bMatrix scalarFloor

namespace SuperellipticPeriods

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

/-- The retained scaled inverse certificate on the A-period matrix. -/
public abbrev aInverse (periods : SuperellipticPeriods curve) : ScaledInverseCertificate periods.aMatrix :=
  periods.normalized.aInverse

/-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
public abbrev omega (periods : SuperellipticPeriods curve) : NamedMatrix curve.differentialDimension :=
  periods.normalized.omega

/-- Defining equation `Ω = A⁻¹ B`. -/
public theorem omega_eq (periods : SuperellipticPeriods curve) :
    periods.omega = normalize periods.aMatrix periods.bMatrix periods.aInverse :=
  periods.normalized.omega_eq

/-- The synchronized tail quotient certifying strict positivity of `Im(Ω)`. -/
public abbrev synchronized (periods : SuperellipticPeriods curve) :
    TailSynchronizedPreparation periods.aMatrix periods.bMatrix periods.scalarFloor :=
  periods.normalized.synchronized

/-- First Riemann bilinear relation `A Bᵀ = B Aᵀ`. -/
public abbrev periodRelation (periods : SuperellipticPeriods curve) :
    MatrixEquivalent (matrixMul periods.aMatrix (transpose periods.bMatrix))
      (matrixMul periods.bMatrix (transpose periods.aMatrix)) :=
  periods.normalized.periodRelation

/-- Symmetry `Ω = Ωᵀ` of the normalized period matrix. -/
public abbrev symmetry (periods : SuperellipticPeriods curve) :
    MatrixEquivalent periods.omega (transpose periods.omega) :=
  periods.normalized.symmetry

/-- The synchronized quotient samples obey the retained quantitative energy floor for every vector. -/
public theorem synchronized_energy_lower (periods : SuperellipticPeriods curve)
    (vector : RationalVector curve.differentialDimension) (index : Nat)
    (paid : periods.rawEnergy.threshold ≤ periods.scalarFloor.threshold + index) :
    periods.rawEnergy.lower * coefficientNormSq (gaussianVectorOfRational vector) /
        periods.aBound.scale ≤
      imaginaryQuadraticForm vector (sampleMatrix periods.synchronized.values index) :=
  periods.synchronized.energy_lower periods.rawEnergy periods.aBound vector index paid

/-- The retained normalized energy floor is strictly positive for every nonzero rational vector. -/
public theorem synchronized_floor_pos (periods : SuperellipticPeriods curve)
    (vector : RationalVector curve.differentialDimension) (nonzero : NonzeroVector vector) :
    0 < periods.rawEnergy.lower * coefficientNormSq (gaussianVectorOfRational vector) /
      periods.aBound.scale :=
  periods.rawEnergy.normalized_floor_positive periods.aBound vector nonzero

/-- Second Riemann bilinear relation: every paid synchronized sample of `Im(Ω)` has strictly
positive imaginary quadratic form on every nonzero rational vector. -/
public theorem synchronized_imaginaryQuadraticForm_pos (periods : SuperellipticPeriods curve)
    (vector : RationalVector curve.differentialDimension) (nonzero : NonzeroVector vector)
    (index : Nat) (paid : periods.rawEnergy.threshold ≤ periods.scalarFloor.threshold + index) :
    0 < imaginaryQuadraticForm vector (sampleMatrix periods.synchronized.values index) :=
  (periods.synchronized_floor_pos vector nonzero).trans_le
    (periods.synchronized_energy_lower vector index paid)

/-- In dimension zero (genus zero), positivity holds vacuously at every stage. -/
public theorem zero_dim_positive_sample (periods : SuperellipticPeriods curve)
    (hZero : curve.differentialDimension = 0)
    (vector : RationalVector curve.differentialDimension) (nonzero : NonzeroVector vector)
    (index : Nat) :
    0 < imaginaryQuadraticForm vector (sampleMatrix periods.synchronized.values index) :=
  (Nat.not_lt_zero nonzero.index.val (hZero ▸ nonzero.index.isLt)).elim

/-- Operational equivalence linking the symmetric normalized period matrix `Ω = A⁻¹ B` with
the retained synchronized positive-definite quotient `periods.synchronized.values`. -/
public def omega_equivalent_synchronized (periods : SuperellipticPeriods curve) :
    MatrixEquivalent periods.omega
      (ScaledInverseCertificate.geometricNamedMatrix periods.synchronized.values) := by
  let comparison := periods.synchronized.prepareNamedComparison periods.aInverse
  have hEq : periods.omega = comparison.1.val := periods.omega_eq.trans comparison.1.property.symm
  exact hEq ▸ comparison.2

/-- The normalized period matrix `Ω = A⁻¹ B` operationally satisfies `A Ω = B`. -/
public def aMatrix_mul_omega_equivalent_bMatrix (periods : SuperellipticPeriods curve) :
    MatrixEquivalent (matrixMul periods.aMatrix periods.omega) periods.bMatrix :=
  periods.omega_eq ▸ normalize_left_mul_equivalent periods.aMatrix periods.bMatrix periods.aInverse

/-- Read an accurate finite sample of `Ω` within any positive squared tolerance `requested`
together with a strictly positive rational lower bound on `Im(vᵀ Ω v)` for any nonzero rational vector. -/
public def prepareReading (periods : SuperellipticPeriods curve)
    (vector : RationalVector curve.differentialDimension) (nonzero : NonzeroVector vector)
    (requested : Rational) (positive : 0 < requested) :
    TailSynchronizedReading periods.synchronized.values vector requested :=
  prepareTailSynchronizedReading periods.aMatrix periods.bMatrix periods.rawEnergy
    periods.scalarFloor periods.aBound periods.synchronized vector nonzero requested positive

/-- The retained period-matrix dimension equals the curve's gcd-corrected genus. -/
public theorem dimension_eq_genus [Curve.Bounds curve] (_periods : SuperellipticPeriods curve) :
    curve.differentialDimension = curve.genusCertificate.genus :=
  curve.differentialDimension_eq_genus

end SuperellipticPeriods

/-- Trivial coercive energy tail in dimension zero. -/
private def rawEnergyZero {n : Nat} (hZero : n = 0) (a b : NamedMatrix n) : RawEnergyTail a b := by
  cases hZero
  refine ⟨0, 1, by decide, fun stage _ c => ?_⟩
  have hL : coefficientNormSq c = 0 := rfl
  have hR : Purelib.LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm c
      (Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.sampledMatrix a stage)
      (Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.sampledMatrix b stage) = 0 :=
    Purelib.LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm_eq_zero_of_aPeriods_zero _ _ _
      fun i => Fin.elim0 i
  rw [hL, hR]
  decide +kernel

/-- Lift `Curve.prepareDegreeOnePeriods` into the uniform `SuperellipticPeriods` owner. -/
private def preparePeriodsOfDegreeOne {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (degreeOne : curve.polynomial.natDegree = 1) : SuperellipticPeriods curve :=
  let prepared := (curve.prepareDegreeOnePeriods degreeOne).2
  let hZero : curve.differentialDimension = 0 :=
    curve.differentialDimension_eq_zero_of_degree_one degreeOne
  let noIdx (i : Fin curve.differentialDimension) : False :=
    Nat.not_lt_zero i.val (hZero ▸ i.isLt)
  let rawEnergy := rawEnergyZero hZero prepared.aMatrix prepared.bMatrix
  let aBound := UniformActionBound.build prepared.aMatrix
  let bBound := UniformActionBound.build prepared.bMatrix
  let scalarFloor := rawEnergy.inverseLower bBound
  let synchronized := prepareTailSynchronizedQuotient prepared.aMatrix prepared.bMatrix scalarFloor
  {
    aMatrix := prepared.aMatrix
    bMatrix := prepared.bMatrix
    rawEnergy := rawEnergy
    aBound := aBound
    bBound := bBound
    scalarFloor := scalarFloor
    normalized :=
      { aInverse := prepared.inverse
        omega := prepared.omega
        omega_eq := prepared.omega_eq
        synchronized := synchronized
        periodRelation := fun row => (noIdx row).elim
        symmetry := prepared.symmetry }
  }

/-- Lift `HigherDegreePeriods` on `curve.withDefaultShape` into `SuperellipticPeriods curve`. -/
private def SuperellipticPeriods.ofHigherDegree {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (P : HigherDegreePeriods curve.withDefaultShape) : SuperellipticPeriods curve :=
  {
    aMatrix := P.aMatrix
    bMatrix := P.bMatrix
    rawEnergy := P.rawEnergy
    aBound := P.aBound
    bBound := P.bBound
    scalarFloor := P.scalarFloor
    normalized :=
      { aInverse := P.aInverse
        omega := P.omega
        omega_eq := P.omega_eq
        synchronized := P.synchronized
        periodRelation := P.periodRelation
        symmetry := P.symmetry }
  }

/-- Construct the complete curve-only finite Riemann period theorem package for any superelliptic
curve `y^m = f(x)` with `m ≥ 2` and positive-degree squarefree `f`.

Dispatches degree-1 curves to `Curve.prepareDegreeOnePeriods` and higher-degree curves
(coprime or non-coprime, any genus including genus 0) to `Curve.prepareHigherDegreePeriods`. -/
@[nospecialize] public def Curve.preparePeriods {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : SuperellipticPeriods curve :=
  if hOne : curve.polynomial.natDegree = 1 then
    preparePeriodsOfDegreeOne curve hOne
  else
    have hHigher : 1 < curve.withDefaultShape.polynomial.natDegree := by
      have hPos := curve.degreePositive
      change 1 < curve.polynomial.natDegree
      omega0
    SuperellipticPeriods.ofHigherDegree curve
      (curve.withDefaultShape.prepareHigherDegreePeriods hHigher)

end Purelib.Curves.Superelliptic
