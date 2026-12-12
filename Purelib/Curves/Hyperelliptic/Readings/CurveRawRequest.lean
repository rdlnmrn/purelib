module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonAutomaticRegularRaw
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawRequest
public import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.OriginalRawRequest
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddSourcePreparation
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddEnergyBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.OriginalLower
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

public section

/- Acquire one later face cache and prove odd raw coercivity on the original A/B samples. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawAcquisition

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (Prepared)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawRequest (OddRawRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential sampledMatrix)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower (surfaceLowerConstant)
open Purelib.LinearAlgebra.Gaussian.Energy (unnormalizedEnergyForm)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests.NewtonPreparation (outerCount)

variable {genus : Nat} {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    BasedBranchBank lifted} {sheet : Fin
    2}
  {ordered : Ordered bank
    sheet} {paired : Paired ordered} {prepared :
    Prepared paired}
  {observations : ProtectedObservations base.bank.toBranchCellBank}
  {preparation : NewtonPreparation base.bank.toBranchCellBank} {radius : Data.Rat.Fraction.Rational}
  {collar : Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap} {first : Fin genus} {floor : Nat}
  (request : OddRawRequest prepared observations preparation radius regular first floor)

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Periods in
/-- Numerical cache and raw period samples for an odd raw request.

Both are tied to the original retained grid domains and the supplied stage; the period samples reuse that exact cache.
-/
structure OddRawAcquisition (stage : Nat) where
  /-- Actual basis-indexed numerical cache on the retained grid domains. -/ cache :
    Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics request.grid.domains stage
  /-- Raw period samples built from that exact cache and request owners. -/ periods :
    NewtonRawPeriodSamples.Request.RawPeriodSamples prepared request.sewing request.period cache

constructive_injectivity OddRawAcquisition

namespace OddRawAcquisition

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Curves.Hyperelliptic.Periods in
/-- Acquire the basis cache once and derive its raw period samples.

Builds each standard differential's face primitive bank at the selected stage, then passes that dependent cache to the
retained period and sewing requests. -/
@[expose] def build (stage : Nat) : OddRawAcquisition request stage :=
  let cache : Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics request.grid.domains stage :=
    Vector.DependentVector.ofFn fun row =>
    Meshes.PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank.build (standardDifferential row) stage
      request.grid.domains
  ⟨cache, NewtonRawPeriodSamples.Request.RawPeriodSamples.build prepared request.sewing request.period cache⟩

variable {request} {stage : Nat} (acquired : OddRawAcquisition request stage)

include acquired

open Purelib.Curves.Hyperelliptic in
open Purelib.LinearAlgebra.Gaussian in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The retained acquisition supplies a positive lower bound for original period energy.

After the raw request index, combines its exact source occurrence, coercivity, annular, sewing, exterior and
matrix-comparison certificates using the actual cached readings. -/
theorem lower (later : request.index ≤ stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    surfaceLowerConstant observations / 2 * PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      Energy.unnormalizedEnergyForm coefficients
        (sampledMatrix prepared.periodData.aMatrix stage)
        (sampledMatrix prepared.periodData.bMatrix stage) :=

    OriginalLower.CommonBasisPreparation.RequestedSurfaceRuns.SourceSurfaceAcquisition.CoercivitySchedule.original_lower
    request.coercivity acquired.cache coefficients
    (NewtonOddSourcePreparation.OddSourcePreparation.occurrence_member request.source request.branch)
    (request.coercivity_le.trans later) request.grid.neighbors
    (NewtonRawEnergyBudget.rawEnergyAllowance_positive observations)
    acquired.periods.triangles acquired.periods.surfaces acquired.periods.pairs acquired.periods.selected
    acquired.periods.periods request.period.cut (request.period_le.trans later)
    request.sewing.sewing (request.sewing_le.trans later)
    request.joining.joining ((request.joining.joining_le request.grid request.sewing).trans (request.joining_le.trans
      later))
    request.sewing.annular acquired.periods.annular (request.annular_le.trans later) acquired.periods.holes
    request.source.component_eq
    (NewtonRawOddEnergyBudget.rawOddPhysicalTarget_positive observations)
    (le_refl _) request.branch request.degree
    (NewtonRawEnergyBudget.rawEnergyGridTarget_remaining observations
      (Meshes.Newton.Annulus.AreaRequests.NewtonPreparation.outerCount preparation))
    (NewtonRawEnergyBudget.rawEnergyGridTarget_annular observations
      (Meshes.Newton.Annulus.AreaRequests.NewtonPreparation.outerCount preparation))
    rfl rfl rfl request.comparison (request.comparison_le.trans later) request.sheet_eq

end OddRawAcquisition

namespace OddRawRequest

open Purelib.LinearAlgebra.Gaussian in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Acquire and prove the original period-energy lower bound at a later stage.

Builds the stage cache and raw samples for this request, then applies their retained coercivity certificate with half
the surface lower constant. -/
theorem lower (stage : Nat) (later : request.index ≤ stage) (coefficients :
  LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    surfaceLowerConstant observations / 2 * PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      Energy.unnormalizedEnergyForm coefficients
        (sampledMatrix prepared.periodData.aMatrix stage)
        (sampledMatrix prepared.periodData.bMatrix stage) :=
  (OddRawAcquisition.build request stage).lower later coefficients

end OddRawRequest
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawAcquisition

end

public section

/- Construct every auxiliary owner for odd raw coercivity from the
retained corrected period preparation and the intrinsic odd-degree case. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonAutomaticOddRaw

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (Prepared)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawRequest (OddRawRequest)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower (surfaceLowerConstant
  surfaceLowerConstant_positive)
open Purelib.LinearAlgebra.Gaussian.Energy (unnormalizedEnergyForm)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (sampledMatrix)
open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    BasedBranchBank lifted} {sheet : Fin
    2}
  {ordered : Ordered bank
    sheet} {paired : Paired ordered}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
/-- Automatically constructed odd-degree raw-energy certificate.

Retains the original degree, protected observations, Newton preparation, reciprocal collar and cap bounds, actual
unit-radius request and a positive lower constant with its exact identity. -/
structure AutomaticOddRaw (prepared : Meshes.PuncturedGrid.Paired.PeriodPrograms.Prepared paired) (first : Fin genus)
  (floor : Nat) where
  /-- Odd-degree equation for the original curve polynomial. -/ degree : curve.polynomial.natDegree = 2 * genus + 1
  /-- Actual protected observations on the original branch bank. -/ observations : ProtectedObservations
    base.bank.toBranchCellBank
  /-- Newton preparation retaining that branch bank. -/ preparation : NewtonPreparation base.bank.toBranchCellBank
  /-- Reciprocal exterior collar of the original curve. -/ collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data
    curve
  /-- Inner inverse cap over the retained collar. -/ cap : Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar
  /-- Regular-region bounds for that exact cap. -/ regular : Charts.Reciprocal.Disk.RegularBounds.Data cap
  /-- Actual odd raw-energy request at unit radius. -/ request : OddRawRequest prepared observations preparation 1
    regular first floor
  /-- Cached positive energy lower constant. -/ lower : Fraction.Rational
  /-- The cached lower constant is half the protected surface lower constant. -/ lower_eq : lower = surfaceLowerConstant
    observations / 2
  /-- Strict positivity of the retained lower constant. -/ lower_positive : 0 < lower

constructive_injectivity AutomaticOddRaw

namespace AutomaticOddRaw

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Construct all data for the odd-degree original-energy bound.

Builds protected observations and Newton data from the original branch bank, constructs the reciprocal regular region
and unit-radius grid, and retains the resulting odd raw request. -/
@[expose] def build (prepared : Meshes.PuncturedGrid.Paired.PeriodPrograms.Prepared paired) (degree :
  curve.polynomial.natDegree = 2 * genus + 1) (first : Fin genus) (floor : Nat) :
    AutomaticOddRaw prepared first floor :=
  let observations := ProtectedObservations.build base.bank.toBranchCellBank
  let preparation := NewtonPreparation.build base.bank.toBranchCellBank
  let collar := Charts.Reciprocal.ReciprocalExteriorCollar.Data.build curve
  let cap := Charts.Reciprocal.ReciprocalInnerInverse.Data.build curve collar 0
  let regular := Charts.Reciprocal.Disk.RegularBounds.Data.build cap
  let grid := NewtonRawEnergyGrid.RawEnergyGrid.build observations preparation 1 (by decide)
  let request := OddRawRequest.build prepared observations preparation 1 regular grid first floor degree
  ⟨degree, observations, preparation, collar, cap, regular, request, surfaceLowerConstant observations / 2, rfl,
    Fraction.Order.Field.div_pos_direct (surfaceLowerConstant_positive observations) (by decide)⟩

variable {prepared : Prepared paired} {first : Fin
  genus} {floor : Nat}

open Purelib.LinearAlgebra.Gaussian in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The retained automatic lower constant bounds original sampled period energy.

At every stage after the actual request index, applies the odd raw certificate to the supplied coefficient vector and
original A/B sampled matrices. -/
theorem accurate (data : AutomaticOddRaw prepared first floor) (stage : Nat)
    (later : data.request.index ≤ stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    data.lower * PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      Energy.unnormalizedEnergyForm coefficients
        (sampledMatrix prepared.periodData.aMatrix stage) (sampledMatrix prepared.periodData.bMatrix stage) := by
  rw [data.lower_eq]
  exact NewtonOddRawAcquisition.OddRawRequest.lower data.request stage later coefficients

end AutomaticOddRaw
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonAutomaticOddRaw

end

public section

/- Curve-only raw coercivity for both degree cases on the actual corrected period bank.
The empty genus retains a direct finite certificate and acquires no geometry. -/
namespace Purelib.Curves.Hyperelliptic.Readings.CurveRawRequest.PairedPeriodBank

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank (PairedPeriodBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonAutomaticOddRaw (AutomaticOddRaw)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonAutomaticRegularRaw (AutomaticRegularRaw)
open Purelib.LinearAlgebra.Gaussian.Energy (unnormalizedEnergyForm)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (sampledMatrix)

open Purelib.Curves.Hyperelliptic in
/-- Degree-sensitive retained data for a curve's raw-energy request.

Genus zero uses the unit payload; a positive-genus retained period bank stores either the actual odd or regular
construction, while an empty positive-genus bank is impossible. -/
@[expose] def RawPayload : {genus : Nat} → {curve : HyperellipticCurve genus} →
  PairedPeriodBank curve → Nat → Type _
  | 0, _, _, _ => PUnit
  | _ + 1, _, .empty _, _ => PEmpty
  | genus + 1, _, .retained prepared, floor =>
      Sum (AutomaticOddRaw prepared ⟨0, Nat.zero_lt_succ genus⟩ floor) (AutomaticRegularRaw prepared floor)

variable {genus : Nat} {curve : HyperellipticCurve genus}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
open Purelib.LinearAlgebra.Gaussian in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Uniform original period-energy lower bound after a retained index.

The positive lower constant multiplies the coefficient squared-norm sum and bounds the original sampled A/B energy at
every later stage. -/
@[expose] def RawAccuracy (bank : PairedPeriodBank curve) (lower :
  Rational) (index : Nat) : Prop :=
  ∀ stage, index ≤ stage → ∀ coefficients : Energy.GaussianVector genus,
    lower * PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      unnormalizedEnergyForm coefficients
        (sampledMatrix bank.periodData.aMatrix stage) (sampledMatrix bank.periodData.bMatrix stage)

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
/-- Retained curve raw-energy payload with a positive lower bound.

Keeps the actual degree-dependent construction, lower constant and numerical index, with the requested floor and uniform
later-stage accuracy certificate. -/
structure RawRequest (bank : PairedPeriodBank curve) (floor : Nat) where
  /-- Actual genus- and degree-dependent retained construction. -/ payload : RawPayload bank floor
  /-- Positive rational energy lower constant. -/ lower : Rational
  /-- Strict positivity of the retained lower constant. -/ lower_positive : 0 < lower
  /-- Numerical index after which the energy certificate holds. -/ index : Nat
  /-- The retained index respects the requested floor. -/ floor_le : floor ≤ index
  /-- Uniform original sampled-period energy bound at every later stage. -/ accurate : RawAccuracy bank lower index

constructive_injectivity RawRequest

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
/-- Construct a raw-energy request for an actual paired period bank.

Handles genus zero directly, eliminates the impossible empty positive-genus case, and retains the original odd or even
degree construction with its exact bound and index. -/
@[expose] def rawRequest : {genus : Nat} → {curve : HyperellipticCurve genus} → (bank :
  PairedPeriodBank curve) →
    (floor : Nat) → RawRequest bank floor
  | 0, _, _, floor =>
      ⟨PUnit.unit, 1, by decide, floor, Nat.le_refl _, fun _ _ _ => by
        change (1 : Rational) * 0 ≤ 0 / 2
        decide⟩
  | genus + 1, _, .empty zero, _ => Fin.elim0 (Fin.cast zero (⟨0, Nat.zero_lt_succ genus⟩ : Fin (genus + 1)))
  | genus + 1, curve, .retained prepared, floor =>
      match curve.degreeShape with
      | .odd degree =>
          let data := AutomaticOddRaw.build prepared degree ⟨0, Nat.zero_lt_succ genus⟩ floor
          ⟨.inl data, data.lower, data.lower_positive, data.request.index, data.request.floor_le,
            fun stage later coefficients => data.accurate stage later coefficients⟩
      | .even degree =>
          let data := AutomaticRegularRaw.build prepared degree floor
          ⟨.inr data, data.lower, data.lower_positive, data.request.index, data.request.floor_le,
            fun stage later coefficients => data.accurate ⟨0, Nat.zero_lt_succ genus⟩ stage later coefficients⟩

end Purelib.Curves.Hyperelliptic.Readings.CurveRawRequest.PairedPeriodBank

namespace Purelib.Curves.Hyperelliptic.Readings.CurveRawRequest.ClearGrid

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank (PairedPeriodBank)
open Purelib.Curves.Hyperelliptic.Readings.CurveRawRequest.PairedPeriodBank (RawRequest rawRequest)

open Purelib.Curves.Hyperelliptic in
/-- Construct the raw-energy certificate from a curve and stage floor.

Uses the curve's actual constructed paired period bank and retains its degree-sensitive request payload and uniform
energy bound. -/
@[expose] def curveRawRequest {genus : Nat} (curve : HyperellipticCurve genus) (floor : Nat) :
    RawRequest (PairedPeriodBank.ofCurve curve) floor :=
  rawRequest (PairedPeriodBank.ofCurve curve) floor

end Purelib.Curves.Hyperelliptic.Readings.CurveRawRequest.ClearGrid

end
