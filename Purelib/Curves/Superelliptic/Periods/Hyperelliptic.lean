module

public import Purelib.Approximation.Matrix
public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
public import Purelib.Curves.Hyperelliptic.Differentials.PowerCurve
public import Purelib.Curves.Hyperelliptic.Topology.Profile
public import Purelib.Curves.Superelliptic.Periods
public import Purelib.Curves.Superelliptic.Topology.RiemannHurwitz
public import Purelib.Data.Rat.Fraction
public import Purelib.LinearAlgebra.Gaussian.QuadraticForm
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem

/-!
# Recovery of the hyperelliptic (`m = 2`) Riemann period theorem

Specializes the general superelliptic curve-only period theorem
`Curve.preparePeriods` to any `HyperellipticCurve genus` (`m = 2`, odd or even
degree), certifying exact agreement of differential dimension, differential-basis
transport, genus, Riemann–Hurwitz Euler characteristic, and `Fin genus` Siegel
period-matrix contracts (symmetry, `A Ω = B`, `A Bᵀ = B Aᵀ`, positive-definite
imaginary quadratic form readings, and exact genus-zero matrix equivalence)
alongside the untouched `Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem.riemann_period_theorem`.
-/

namespace Purelib.Curves.Superelliptic

open Purelib.Approximation.Matrix (GeometricMatrix sampleMatrix)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation (curveBounds)
open Purelib.Curves.Hyperelliptic.Differentials.Basic renaming Differential → HyperellipticDifferential
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
  (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScaledInverseCertificate TailSynchronizedReading matrixMul transpose)

/-- A hyperelliptic curve of genus `g` viewed as a 2-sheet superelliptic curve has genus `g`. -/
public theorem HyperellipticCurve.superelliptic_genus_eq {genus : Nat}
    (curve : HyperellipticCurve genus) :
    (Curve.genusCertificate curve).genus = genus :=
  (Curve.differentialDimension_eq_genus curve).symm.trans curve.differentialDimension_eq

/-- The standalone Riemann–Hurwitz Euler characteristic of a hyperelliptic curve viewed as a
2-sheet superelliptic cover equals `2 - 2 · genus`. -/
public theorem HyperellipticCurve.superelliptic_eulerCharacteristic {genus : Nat}
    (curve : HyperellipticCurve genus) :
    curve.sewnBranchedCover.eulerCharacteristic = 2 - 2 * (genus : Int) := by
  rw [curve.sewnBranchedCover_eulerCharacteristic,
    HyperellipticCurve.superelliptic_genus_eq curve]

/-- The 2-sheet superelliptic Riemann–Hurwitz Euler characteristic agrees exactly with the
hyperelliptic cellular model Euler characteristic used by `PeriodTheorem.riemann_period_theorem`. -/
public theorem HyperellipticCurve.superelliptic_eulerCharacteristic_eq_cellModel {genus : Nat}
    (curve : HyperellipticCurve genus) :
    curve.sewnBranchedCover.eulerCharacteristic =
      curve.cellModel.eulerCharacteristic := by
  rw [HyperellipticCurve.superelliptic_eulerCharacteristic curve,
    curve.cellModel_eulerCharacteristic]

/-- Standard-to-superelliptic differential transport is a bijection preserving exponents and denominator power `1`. -/
public theorem HyperellipticCurve.differential_basis_transport {genus : Nat}
    (curve : HyperellipticCurve genus) :
    (∀ d : HyperellipticDifferential genus, HyperellipticDifferential.ofCurve curve (d.onCurve curve) = d) ∧
      (∀ d : Superelliptic.Differential curve, (HyperellipticDifferential.ofCurve curve d).onCurve curve = d) ∧
      (∀ d : HyperellipticDifferential genus, (d.onCurve curve).exponent = d.exponent) ∧
      (∀ d : HyperellipticDifferential genus, (d.onCurve curve).denominatorPower = 1) :=
  ⟨fun d => d.ofCurve_onCurve curve,
   fun d => HyperellipticDifferential.onCurve_ofCurve curve d,
   fun d => d.onCurve_exponent curve,
   fun d => d.onCurve_denominatorPower curve⟩

/-- Obtain the superelliptic finite Riemann period theorem package for any hyperelliptic curve
(`m = 2`, odd or even degree) directly from the uniform `Curve.preparePeriods` entry point. -/
public def HyperellipticCurve.prepareSuperellipticPeriods {genus : Nat}
    (curve : HyperellipticCurve genus) : SuperellipticPeriods curve :=
  curve.preparePeriods

/-- Joint recovery certificate pairing the general superelliptic period theorem on a hyperelliptic
curve (`m = 2`) with the existing `PeriodTheorem.riemann_period_theorem` result on the same curve. -/
public structure HyperellipticPeriodComparison {genus : Nat} (curve : HyperellipticCurve genus) where
  /-- Complete superelliptic period package from `Curve.preparePeriods`. -/
  superelliptic : SuperellipticPeriods curve
  /-- Exact identity with `HyperellipticCurve.prepareSuperellipticPeriods`. -/
  superelliptic_eq : superelliptic = HyperellipticCurve.prepareSuperellipticPeriods curve
  /-- Complete hyperelliptic period package from the untouched `PeriodTheorem.riemann_period_theorem`. -/
  hyperelliptic : PeriodTheorem.Result curve
  /-- Exact identity with `PeriodTheorem.riemann_period_theorem`. -/
  hyperelliptic_eq : hyperelliptic = PeriodTheorem.riemann_period_theorem curve
  /-- Exact differential dimension agreement `curve.differentialDimension = genus`. -/
  dimension_eq : curve.differentialDimension = genus
  /-- Exact genus agreement between the superelliptic profile and the hyperelliptic genus parameter. -/
  genus_eq : (Curve.genusCertificate curve).genus = genus
  /-- Exact Euler characteristic agreement between the sewn 2-sheet cover and the hyperelliptic cell model. -/
  euler_eq : curve.sewnBranchedCover.eulerCharacteristic =
    curve.cellModel.eulerCharacteristic

/-- Construct the joint `m = 2` recovery certificate for any hyperelliptic curve (odd or even degree). -/
public def HyperellipticCurve.compareSuperellipticAndHyperelliptic {genus : Nat}
    (curve : HyperellipticCurve genus) : HyperellipticPeriodComparison curve where
  superelliptic := HyperellipticCurve.prepareSuperellipticPeriods curve
  superelliptic_eq := rfl
  hyperelliptic := PeriodTheorem.riemann_period_theorem curve
  hyperelliptic_eq := rfl
  dimension_eq := curve.differentialDimension_eq
  genus_eq := HyperellipticCurve.superelliptic_genus_eq curve
  euler_eq := HyperellipticCurve.superelliptic_eulerCharacteristic_eq_cellModel curve

namespace HyperellipticPeriodComparison

/-- Transport a named matrix across an exact dimension equality. -/
private def castNamedMatrix {m n : Nat} (h : m = n) (matrix : NamedMatrix m) : NamedMatrix n :=
  h ▸ matrix

/-- Transport a geometric matrix across an exact dimension equality. -/
private def castGeometricMatrix {m n : Nat} (h : m = n) (matrix : GeometricMatrix m) :
    GeometricMatrix n :=
  h ▸ matrix

/-- Transport `MatrixEquivalent (A Bᵀ) (B Aᵀ)` across an exact dimension equality. -/
private def castPeriodRelation {m n : Nat} (h : m = n) (a b : NamedMatrix m)
    (rel : MatrixEquivalent (matrixMul a (transpose b)) (matrixMul b (transpose a))) :
    MatrixEquivalent
      (matrixMul (castNamedMatrix h a) (transpose (castNamedMatrix h b)))
      (matrixMul (castNamedMatrix h b) (transpose (castNamedMatrix h a))) := by
  cases h
  exact rel

/-- Transport matrix symmetry across an exact dimension equality. -/
private def castSymmetry {m n : Nat} (h : m = n) (omega : NamedMatrix m)
    (sym : MatrixEquivalent omega (transpose omega)) :
    MatrixEquivalent (castNamedMatrix h omega) (transpose (castNamedMatrix h omega)) := by
  cases h
  exact sym

/-- Transport `A Ω ≈ B` across an exact dimension equality. -/
private def castMulEquivalent {m n : Nat} (h : m = n) (a omega b : NamedMatrix m)
    (eqv : MatrixEquivalent (matrixMul a omega) b) :
    MatrixEquivalent (matrixMul (castNamedMatrix h a) (castNamedMatrix h omega))
      (castNamedMatrix h b) := by
  cases h
  exact eqv

/-- Transport `Ω ≈ synchronized` across an exact dimension equality. -/
private def castOmegaSynchronized {m n : Nat} (h : m = n) (omega : NamedMatrix m)
    (sync : GeometricMatrix m)
    (eqv : MatrixEquivalent omega (ScaledInverseCertificate.geometricNamedMatrix sync)) :
    MatrixEquivalent (castNamedMatrix h omega)
      (ScaledInverseCertificate.geometricNamedMatrix (castGeometricMatrix h sync)) := by
  cases h
  exact eqv

/-- Transport a synchronized reading constructor across an exact dimension equality. -/
private def castPrepareReading {m n : Nat} (h : m = n) (sync : GeometricMatrix m)
    (read : ∀ (v : RationalVector m), NonzeroVector v → ∀ (req : Rational), 0 < req →
      TailSynchronizedReading sync v req)
    (vector : RationalVector n) (nonzero : NonzeroVector vector)
    (requested : Rational) (positive : 0 < requested) :
    TailSynchronizedReading (castGeometricMatrix h sync) vector requested := by
  cases h
  exact read vector nonzero requested positive

/-- Transport strict positivity of `Im(vᵀ Ω v)` across an exact dimension equality. -/
private theorem castImaginaryQuadraticFormPos {m n : Nat} (h : m = n) (sync : GeometricMatrix m)
    (index : Nat)
    (hPos : ∀ (v : RationalVector m), NonzeroVector v →
      0 < imaginaryQuadraticForm v (sampleMatrix sync index))
    (vector : RationalVector n) (nonzero : NonzeroVector vector) :
    0 < imaginaryQuadraticForm vector (sampleMatrix (castGeometricMatrix h sync) index) := by
  cases h
  exact hPos vector nonzero

/-- The superelliptic A-period matrix viewed directly in `Fin genus` coordinates. -/
public def superellipticAMatrix {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) : NamedMatrix genus :=
  castNamedMatrix comp.dimension_eq comp.superelliptic.aMatrix

/-- The superelliptic B-period matrix viewed directly in `Fin genus` coordinates. -/
public def superellipticBMatrix {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) : NamedMatrix genus :=
  castNamedMatrix comp.dimension_eq comp.superelliptic.bMatrix

/-- The superelliptic normalized period matrix `Ω = A⁻¹ B` viewed directly in `Fin genus` coordinates. -/
public def superellipticOmega {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) : NamedMatrix genus :=
  castNamedMatrix comp.dimension_eq comp.superelliptic.omega

/-- The superelliptic synchronized quotient matrix viewed directly in `Fin genus` coordinates. -/
public def superellipticSynchronized {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) : GeometricMatrix genus :=
  castGeometricMatrix comp.dimension_eq comp.superelliptic.synchronized.values

/-- The hyperelliptic normalized period matrix `Ω` from `PeriodTheorem.riemann_period_theorem`. -/
public def hyperellipticOmega {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) : NamedMatrix genus :=
  comp.hyperelliptic.omega

/-- First Riemann bilinear relation `A Bᵀ = B Aᵀ` for the `Fin genus`-indexed superelliptic period matrices. -/
public def superelliptic_periodRelation {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent
      (matrixMul comp.superellipticAMatrix (transpose comp.superellipticBMatrix))
      (matrixMul comp.superellipticBMatrix (transpose comp.superellipticAMatrix)) :=
  castPeriodRelation comp.dimension_eq comp.superelliptic.aMatrix comp.superelliptic.bMatrix
    comp.superelliptic.periodRelation

/-- Symmetry `Ω = Ωᵀ` of the `Fin genus`-indexed superelliptic normalized period matrix. -/
public def superelliptic_omega_symmetric {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent comp.superellipticOmega (transpose comp.superellipticOmega) :=
  castSymmetry comp.dimension_eq comp.superelliptic.omega comp.superelliptic.symmetry

/-- Operational relation `A Ω = B` in `Fin genus` coordinates for the superelliptic pipeline. -/
public def superelliptic_aMatrix_mul_omega_equivalent_bMatrix {genus : Nat}
    {curve : HyperellipticCurve genus} (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent (matrixMul comp.superellipticAMatrix comp.superellipticOmega)
      comp.superellipticBMatrix :=
  castMulEquivalent comp.dimension_eq comp.superelliptic.aMatrix comp.superelliptic.omega
    comp.superelliptic.bMatrix comp.superelliptic.aMatrix_mul_omega_equivalent_bMatrix

/-- Operational equivalence of `comp.superellipticOmega` with its `Fin genus` synchronized quotient stream. -/
public def superelliptic_omega_equivalent_synchronized {genus : Nat}
    {curve : HyperellipticCurve genus} (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent comp.superellipticOmega
      (ScaledInverseCertificate.geometricNamedMatrix comp.superellipticSynchronized) :=
  castOmegaSynchronized comp.dimension_eq comp.superelliptic.omega
    comp.superelliptic.synchronized.values comp.superelliptic.omega_equivalent_synchronized

/-- Symmetry `Ω = Ωᵀ` of the hyperelliptic normalized period matrix as `MatrixEquivalent`. -/
public def hyperelliptic_omega_symmetric {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent comp.hyperellipticOmega (transpose comp.hyperellipticOmega) := by
  intro row column
  unfold hyperellipticOmega
  rw [PeriodMatrix.transpose_apply]
  exact comp.hyperelliptic.omega_symmetric row column

/-- Prepare a positive-definite synchronized reading of `comp.superellipticSynchronized` directly on any
nonzero `RationalVector genus`. -/
public def superelliptic_prepareReading {genus : Nat} {curve : HyperellipticCurve genus}
    (comp : HyperellipticPeriodComparison curve)
    (vector : RationalVector genus) (nonzero : NonzeroVector vector)
    (requested : Rational) (positive : 0 < requested) :
    TailSynchronizedReading comp.superellipticSynchronized vector requested :=
  castPrepareReading comp.dimension_eq comp.superelliptic.synchronized.values
    (fun v nz req pos => comp.superelliptic.prepareReading v nz req pos)
    vector nonzero requested positive

/-- Second Riemann bilinear relation in `Fin genus` coordinates for the superelliptic pipeline:
every paid synchronized sample of `Im(Ω)` is strictly positive on every nonzero `RationalVector genus`. -/
public theorem superelliptic_imaginaryQuadraticForm_pos {genus : Nat}
    {curve : HyperellipticCurve genus} (comp : HyperellipticPeriodComparison curve)
    (vector : RationalVector genus) (nonzero : NonzeroVector vector)
    (index : Nat)
    (paid : comp.superelliptic.rawEnergy.threshold ≤
      comp.superelliptic.scalarFloor.threshold + index) :
    0 < imaginaryQuadraticForm vector (sampleMatrix comp.superellipticSynchronized index) :=
  castImaginaryQuadraticFormPos comp.dimension_eq comp.superelliptic.synchronized.values index
    (fun v nz => comp.superelliptic.synchronized_imaginaryQuadraticForm_pos v nz index paid)
    vector nonzero

/-- Second Riemann bilinear relation in `Fin genus` coordinates for the hyperelliptic pipeline:
the requested normalized-matrix center has strictly positive imaginary quadratic form on any nonzero
`RationalVector genus`. -/
public theorem hyperelliptic_imaginaryQuadraticForm_pos {genus : Nat}
    {curve : HyperellipticCurve genus} (comp : HyperellipticPeriodComparison curve)
    (vector : RationalVector genus) (nonzero : NonzeroVector vector)
    (target : Rational) (positive : 0 < target) :
    let request := comp.hyperelliptic.omega_positive_request vector nonzero target positive
    0 < imaginaryQuadraticForm vector
      (matrixOfFn fun row column =>
        comp.hyperelliptic.analytic.normalized.omegaCenter request.refinementTarget
          request.refinementPositive row column) :=
  comp.hyperelliptic.omega_center_imaginaryQuadraticForm_positive vector nonzero target positive

/-- In genus zero (both odd degree `1` and even degree `2`), the superelliptic and hyperelliptic
A-period matrices are operationally equivalent. -/
public def genusZero_aMatrix_equivalent {curve : HyperellipticCurve 0}
    (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent comp.superellipticAMatrix comp.hyperelliptic.periodData.aMatrix :=
  fun row => Fin.elim0 row

/-- In genus zero (both odd degree `1` and even degree `2`), the superelliptic and hyperelliptic
B-period matrices are operationally equivalent. -/
public def genusZero_bMatrix_equivalent {curve : HyperellipticCurve 0}
    (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent comp.superellipticBMatrix comp.hyperelliptic.periodData.bMatrix :=
  fun row => Fin.elim0 row

/-- In genus zero (both odd degree `1` and even degree `2`), the superelliptic and hyperelliptic
normalized period matrices `Ω` are operationally equivalent. -/
public def genusZero_omega_equivalent {curve : HyperellipticCurve 0}
    (comp : HyperellipticPeriodComparison curve) :
    MatrixEquivalent comp.superellipticOmega comp.hyperellipticOmega :=
  fun row => Fin.elim0 row

end HyperellipticPeriodComparison

end Purelib.Curves.Superelliptic
