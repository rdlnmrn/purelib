module

public import Purelib.Approximation.Matrix.Operational.Bilinear
public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.Integration.Rectangular.RawEnergyTail
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient
public import Purelib.Integration.Periods.NamedMatrixActionBound
import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyAfterCut
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceBase
import Purelib.LinearAlgebra.Matrix.Basic

/-! # Curve-only finite Riemann period theorem for higher-degree superelliptic curves -/

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.Curves.Hyperelliptic.Integration (RawEnergyTail)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScaledInverseCertificate TailSynchronizedPreparation matrixMul normalize
    prepareTailSynchronizedQuotient transpose)
open Purelib.Curves.Hyperelliptic.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (prepareCollarsAtCapsForEnergy)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars
  (ModelScalars prepareModelGeometryAtLeast prepareModelGeometryAtLeast_models)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments
open Periods.HigherDegree

/-- Normalized period matrix `Ω = A⁻¹ B`, synchronized quotient and Riemann bilinear relations. -/
public structure HigherDegreePeriodsNormalized {g : Nat} (aMatrix bMatrix : NamedMatrix g)
    (scalarFloor : ScalarTailLowerCertificate aMatrix) where
  /-- The retained scaled inverse certificate on A. -/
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

/-- Complete curve-only period theorem data for a higher-degree superelliptic curve `y^m = f(x)`. -/
public structure HigherDegreePeriods {sheets : Nat} (curve : Curve sheets) where
  /-- The retained named A-period matrix over the curve's holomorphic differential basis. -/
  aMatrix : NamedMatrix curve.differentialDimension
  /-- The retained named B-period matrix over the curve's holomorphic differential basis. -/
  bMatrix : NamedMatrix curve.differentialDimension
  /-- The retained raw unnormalized A/B energy tail. -/
  rawEnergy : RawEnergyTail aMatrix bMatrix
  /-- The retained uniform action bound on A. -/
  aBound : UniformActionBound aMatrix
  /-- The retained uniform action bound on B. -/
  bBound : UniformActionBound bMatrix
  /-- The retained scalar tail lower certificate on det(A). -/
  scalarFloor : ScalarTailLowerCertificate aMatrix
  /-- The normalized period matrix `Ω = A⁻¹ B`, synchronized quotient and Riemann bilinear relations. -/
  normalized : HigherDegreePeriodsNormalized aMatrix bMatrix scalarFloor

namespace HigherDegreePeriods

/-- The retained scaled inverse certificate on A. -/
public abbrev aInverse {sheets : Nat} {curve : Curve sheets} (periods : HigherDegreePeriods curve) :
    ScaledInverseCertificate periods.aMatrix :=
  periods.normalized.aInverse

/-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
public abbrev omega {sheets : Nat} {curve : Curve sheets} (periods : HigherDegreePeriods curve) :
    NamedMatrix curve.differentialDimension :=
  periods.normalized.omega

/-- Defining equation `Ω = A⁻¹ B`. -/
public theorem omega_eq {sheets : Nat} {curve : Curve sheets} (periods : HigherDegreePeriods curve) :
    periods.omega = normalize periods.aMatrix periods.bMatrix periods.aInverse :=
  periods.normalized.omega_eq

/-- The synchronized tail quotient certifying strict positivity of `Im(Ω)`. -/
public abbrev synchronized {sheets : Nat} {curve : Curve sheets} (periods : HigherDegreePeriods curve) :
    TailSynchronizedPreparation periods.aMatrix periods.bMatrix periods.scalarFloor :=
  periods.normalized.synchronized

/-- First Riemann bilinear relation `A Bᵀ = B Aᵀ`. -/
public abbrev periodRelation {sheets : Nat} {curve : Curve sheets} (periods : HigherDegreePeriods curve) :
    MatrixEquivalent (matrixMul periods.aMatrix (transpose periods.bMatrix))
      (matrixMul periods.bMatrix (transpose periods.aMatrix)) :=
  periods.normalized.periodRelation

/-- Symmetry `Ω = Ωᵀ` of the normalized period matrix. -/
public abbrev symmetry {sheets : Nat} {curve : Curve sheets} (periods : HigherDegreePeriods curve) :
    MatrixEquivalent periods.omega (transpose periods.omega) :=
  periods.normalized.symmetry

end HigherDegreePeriods

/-- Package a `PurePeriods curve.differentialDimension` into `HigherDegreePeriods curve`. -/
private def HigherDegreePeriods.ofPure {sheets : Nat} (curve : Curve sheets)
    (P : PurePeriods curve.differentialDimension) : HigherDegreePeriods curve :=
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

/-- Trivial coercive energy tail in dimension zero. -/
private def rawEnergyZero {n : Nat} (hZero : n = 0) (a b : NamedMatrix n) : RawEnergyTail a b := by
  cases hZero
  refine ⟨0, 1, by decide, fun stage _ c => ?_⟩
  have hL : Curves.Hyperelliptic.Readings.PreparedObservationCoercivity.coefficientNormSq c = 0 := rfl
  have hR : LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm c
      (Curves.Hyperelliptic.Periods.PeriodMatrix.sampledMatrix a stage)
      (Curves.Hyperelliptic.Periods.PeriodMatrix.sampledMatrix b stage) = 0 :=
    LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm_eq_zero_of_aPeriods_zero _ _ _ fun i => Fin.elim0 i
  rw [hL, hR]
  decide +kernel

/-- Curve-only higher-degree period package when the curve has genus zero (`differentialDimension = 0`). -/
private def prepareZeroDimHigherDegreePeriods {sheets : Nat} (curve : Curve sheets)
    (hZero : curve.differentialDimension = 0) : HigherDegreePeriods curve :=
  let noIdx (i : Fin curve.differentialDimension) : False := Nat.not_lt_zero i.val (hZero ▸ i.isLt)
  let aMatrix : NamedMatrix curve.differentialDimension := matrixOfFn fun row => (noIdx row).elim
  let bMatrix := aMatrix
  let rawEnergy := rawEnergyZero hZero aMatrix bMatrix
  let aBound := UniformActionBound.build aMatrix
  let bBound := UniformActionBound.build bMatrix
  let scalarFloor := rawEnergy.inverseLower bBound
  let aInverse := scalarFloor.toScalarTailSeparationCertificate.toScaledInverseCertificate
  let omega := normalize aMatrix bMatrix aInverse
  let synchronized := prepareTailSynchronizedQuotient aMatrix bMatrix scalarFloor
  {
    aMatrix := aMatrix
    bMatrix := bMatrix
    rawEnergy := rawEnergy
    aBound := aBound
    bBound := bBound
    scalarFloor := scalarFloor
    normalized :=
      { aInverse := aInverse
        omega := omega
        omega_eq := rfl
        synchronized := synchronized
        periodRelation := fun row => (noIdx row).elim
        symmetry := fun row => (noIdx row).elim }
  }

set_option cleanup.letToHave false in
/-- Assemble `HigherDegreePeriods` from a nominal `PreparedBase`. -/
private def periodsOfBase {sheets : Nat} {curve : Curve sheets}
    {atLeastTwo : 2 ≤ sheets} {higher : 1 < curve.polynomial.natDegree} {posDim : 0 < curve.differentialDimension}
    (B : PreparedBase curve atLeastTwo higher posDim) : HigherDegreePeriods curve := by
  rcases B with ⟨neighborhoods, products, charts, refRows, saved, fibres, endpoints, canonFrame, floors⟩
  refine (fun unpacked => ?_) (⟨canonFrame.toFrame, saved.meshes, saved.realized, ⟨rfl⟩,
    floors.scalars, floors.uniformOrdinary, floors.diskChordMax, floors.depth⟩ :
      (frame : FixedSlopeFrame saved.source) ×
      (prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩) ×
      (realized : prepared.VertexPreparation) ×
      PLift (SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩) ×
      (scalars : ModelScalars prepared) ×
      (uniformOrdinary : UniformOrdinaryFloor prepared scalars) ×
      (diskChordMax : {maximum : Rational // 0 < maximum ∧
        2 * uniformDiskSlope charts * maximum * ((sheets : Rational) * 1024 + 1) <
          closedEnergyReserve uniformOrdinary.ordinaryFloor}) ×
      {depth : Nat //
        uniformOrdinary.minimumDepth ≤ depth ∧
        (prepareOriginalRimAngularDepth saved diskChordMax.val diskChordMax.property.1
          uniformOrdinary.minimumDepth).val ≤ depth})
  rcases unpacked with ⟨frame, prepared, realized, ⟨sameOrdinary⟩, scalars, uniformOrdinary, diskChordMax, minDepth⟩
  clear canonFrame floors
  refine (fun energyCollars => ?_) (prepareCollarsAtCapsForEnergy frame.domains prepared realized frame.paidAt
    3 1 (by decide) (uniformCapSlope frame)
    (branchEnergyReserve uniformOrdinary.ordinaryFloor curve.polynomial.natDegree)
    (uniformCapSlope_nonnegative frame)
    (branchEnergyReserve_positive uniformOrdinary.ordinaryFloor_pos curve.polynomial.natDegree))
  have hMod := prepareModelGeometryAtLeast_models (domains := frame.domains) prepared realized
    energyCollars.val scalars atLeastTwo 0 0 minDepth.val
  revert hMod
  rcases prepareModelGeometryAtLeast (domains := frame.domains) prepared realized
    energyCollars.val scalars atLeastTwo 0 0 minDepth.val with
    ⟨⟨⟨fine, fineOrdered⟩, fineRealized, caps, fineCoords, models⟩, hGeomDepth⟩
  intro hMod
  rcases @prepareSurfaceClosure sheets curve neighborhoods higher saved.source frame.domains
    prepared realized 3 1 _ energyCollars.val fine fineRealized caps with ⟨attached, perimeter, closed⟩
  refine (fun heldPayments => ?_) (prepareSourcePaymentsWithChords curve products charts refRows
    (prepareReciprocals charts refRows 3) saved (Nat.max 7 fine.1) 11 fibres endpoints)
  let b : BaseContext :=
    {
      base := { sheets, curve, neighborhoods, higher, products, charts, refRows }
      saved, frame, prepared, realized, sameOrdinary, scalars, uniformOrdinary, diskChordMax
    }
  exact HigherDegreePeriods.ofPure curve <|
    (assemblyDataAfterClosure b energyCollars fineOrdered models attached perimeter closed heldPayments).toPurePeriods
      (assemblyDataAfterClosure_valid b energyCollars fineOrdered models hMod
        ((minDepth.property.1.trans hGeomDepth).trans (Nat.le_add_left fine.1 prepared.cells.depth))
        (minDepth.property.2.trans hGeomDepth) attached perimeter closed heldPayments)

/-- Curve-only higher-degree period package when `0 < curve.differentialDimension`. -/
private def preparePositiveDimHigherDegreePeriods {sheets : Nat} (curve : Curve sheets)
    (atLeastTwo : 2 ≤ sheets) (higher : 1 < curve.polynomial.natDegree)
    (posDim : 0 < curve.differentialDimension) : HigherDegreePeriods curve :=
  periodsOfBase (prepareBase curve atLeastTwo higher posDim)

/-- Construct the complete curve-only finite Riemann period theorem package for any superelliptic curve
`y^m = f(x)` with `m ≥ 2` and `deg(f) > 1`. -/
public def Curve.prepareHigherDegreePeriods {sheets : Nat} (curve : Curve sheets)
    (higher : 1 < curve.polynomial.natDegree) :
    HigherDegreePeriods curve :=
  if hPos : 0 < curve.differentialDimension then
    preparePositiveDimHigherDegreePeriods curve curve.sheetsAtLeastTwo higher hPos
  else
    prepareZeroDimHigherDegreePeriods curve (Nat.eq_zero_of_not_pos hPos)

end Purelib.Curves.Superelliptic
