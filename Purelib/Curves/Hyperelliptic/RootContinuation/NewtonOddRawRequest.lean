module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.CoercivitySchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddCoercivityPreparation
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
public import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSchedule
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddExteriorSchedule
public import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodGeometry
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalEnergyComparison
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddSourcePreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnEnergyRequest
import Purelib.Curves.Hyperelliptic.Periods.NewtonCanonicalPeriodReadback
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonHomogeneousAnnularRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousCutRequest
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddEnergyBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.LocalEnergy
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonCanonicalMatrixRequest
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Topology.NewtonOddSurfaceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Polynomial.Dense.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.QuotientFreeOmega

public section

/-! A computed common tail for odd raw coercivity on the original corrected period owner. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawRequest

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (Prepared)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid (RawEnergyGrid)
open Purelib.Curves.Hyperelliptic.Topology.NewtonOddSurfaceGeometry (OddSurfaceGeometry)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddSourcePreparation (OddSourcePreparation)
open _root_.Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis (CoercivitySchedule)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget (rawEnergyAllowance)
open Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSchedule (RawPeriodSchedule)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalEnergyComparison (OriginalEnergyComparison)
open Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodGeometry (periodGeometry)
open Purelib.Curves.Hyperelliptic.Periods.NewtonCanonicalPeriodReadback (canonicalPeriodSheet)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule (SewingSchedule)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddExteriorSchedule (OddExteriorSchedule)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddCoercivityPreparation.OddSourcePreparation (ownerLengths
  coercivity)
open Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower (surfaceLowerConstant
  surfaceLowerConstant_positive)

variable {genus : Nat} {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin
    2}
  {ordered : Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank
    sheet} {paired : Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered}
  (prepared : Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms.Prepared paired)
  (observations : ProtectedObservations base.bank.toBranchCellBank)
  (preparation : NewtonPreparation base.bank.toBranchCellBank) (radius : Data.Rat.Fraction.Rational)
  {collar : Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  (regular : Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap)

namespace OddRawRequestTypes

variable {observations preparation radius regular}
  (grid : RawEnergyGrid observations preparation radius)

/-- Odd surface geometry over the exact retained raw-energy grid. -/
@[expose] def Geometry := OddSurfaceGeometry observations grid.partitions regular grid.domains

/-- Odd source preparation indexed by the retained geometry, basis and floor. -/
@[expose] def Source (geometry : Geometry (regular := regular) grid) (first : Fin genus) (floor : Nat) :=
  OddSourcePreparation observations grid.partitions regular grid.domains geometry first floor

open Purelib.Curves.Hyperelliptic in
/-- Coercivity schedule retaining the original grid and source acquisition.

Keeps the exact owner lengths, excision, compatible partitions and raw-energy allowance with both original numerical
floors. -/
@[expose] def Coercivity {geometry : Geometry (regular := regular) grid} {first : Fin genus} {floor : Nat}
    (source : Source grid geometry first floor) :=
  Curves.Hyperelliptic.Meshes.Newton.Basis.CoercivitySchedule geometry.shared source.acquired
    (ownerLengths source) floor floor grid.excision grid.compatible
    (rawEnergyAllowance observations)

/-- Numerical index of the retained odd coercivity schedule. -/
@[expose] def stage {geometry : Geometry (regular := regular) grid} {first : Fin genus} {floor : Nat}
    {source : Source grid geometry first floor} (schedule : Coercivity grid source) : Nat := schedule.index

end OddRawRequestTypes

open Purelib.Curves.Hyperelliptic in
/-- Degree and reciprocal-origin ramification certificates for an odd-degree curve. -/
structure OddCurveDegree (curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus) : Prop where
  /-- The original polynomial has degree twice the genus plus one. -/
  degree : curve.polynomial.natDegree = 2 * genus + 1
  /-- The reciprocal origin has ramification order one. -/
  branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1

/-- Retained raw-energy grid, odd surface geometry, source preparation and sewing schedule. -/
structure OddRawGeometry (first : Fin genus) (floor : Nat) where
  /-- Actual retained raw-energy grid. -/
  grid : RawEnergyGrid observations preparation radius
  /-- Shared odd surface geometry on that exact grid. -/
  geometry : OddRawRequestTypes.Geometry (regular := regular) grid
  /-- Original odd source preparation at the selected basis and floor. -/
  source : OddRawRequestTypes.Source grid geometry first floor
  /-- Sewing and annular requests for the retained grid. -/
  sewing : SewingSchedule grid floor

/-- Selected period sheet together with period, joining, coercivity and original-energy schedules. -/
structure OddRawSchedules {first : Fin genus} {floor : Nat}
    (core : OddRawGeometry observations preparation radius regular first floor) where
  /-- Selected sheet of the refined period geometry. -/
  newSheet : Fin 2
  /-- The selected sheet is exactly the canonical period sheet. -/
  sheet_eq : newSheet = canonicalPeriodSheet (lifted := lifted) (sheet := sheet) (periodGeometry core.grid)
  /-- Physical period and cut requests retaining the selected sheet. -/
  period : RawPeriodSchedule prepared core.sewing newSheet floor floor
  /-- Odd exterior joining schedule retaining the sewing data. -/
  joining : OddExteriorSchedule core.grid core.sewing floor
  /-- Actual source coercivity schedule for the retained grid. -/
  coercivity : OddRawRequestTypes.Coercivity core.grid core.source
  /-- Original-energy comparison at half the protected surface lower constant. -/
  comparison : OriginalEnergyComparison prepared (periodGeometry core.grid)
    (surfaceLowerConstant observations / 2) floor

/-- Synchronized raw-energy request for an odd-degree curve.

Retains the degree and ramification certificates, actual grid, geometry and source, sewing and period requests, selected
refined sheet, exterior joining, coercivity and original-energy comparison. -/
structure OddRawRequest (first : Fin genus) (floor : Nat) where
  /-- Degree and reciprocal-origin ramification certificates for the odd curve. -/
  oddCurve : OddCurveDegree curve
  /-- Retained raw-energy grid, odd surface geometry, source preparation and sewing schedule. -/
  core : OddRawGeometry observations preparation radius regular first floor
  /-- Selected period sheet together with period, joining, coercivity and comparison schedules. -/
  schedules : OddRawSchedules prepared observations preparation radius regular core
  /-- Common numerical index for the retained request families. -/
  index : Nat
  /-- Exact nested maximum of period, joining, coercivity and comparison indices. -/
  index_eq : index = max schedules.period.cut.index
    (max schedules.joining.index (max (OddRawRequestTypes.stage core.grid schedules.coercivity)
      schedules.comparison.request.index))

constructive_injectivity OddRawRequest

namespace OddRawRequest

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Assemble the odd raw-energy request on a retained grid.

Derives origin order one from the odd degree, constructs each dependent request using the same grid owners, and records
the exact maximum of their numerical indices. -/
@[expose] def build (grid : RawEnergyGrid observations preparation radius) (first : Fin genus) (floor : Nat)
    (degree : curve.polynomial.natDegree = 2 * genus + 1) :
    OddRawRequest prepared observations preparation radius regular first floor := by
  have branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1 := by
    have balance := Charts.Reciprocal.HyperellipticReciprocal.degree_balance curve
    rw [degree] at balance
    omega
  let geometry := OddSurfaceGeometry.build observations grid.partitions regular grid.domains
  let source := OddSourcePreparation.build observations grid.partitions regular grid.domains geometry first floor
  let sewing := SewingSchedule.build grid floor
  let newSheet := canonicalPeriodSheet (lifted := lifted) (sheet := sheet) (periodGeometry grid)
  let period := RawPeriodSchedule.build prepared sewing newSheet floor floor
  let joining := OddExteriorSchedule.build grid sewing floor
  let coercivity := NewtonOddCoercivityPreparation.OddSourcePreparation.coercivity
    source grid.excision grid.compatible floor branch
  let comparison := OriginalEnergyComparison.build prepared (periodGeometry grid) (surfaceLowerConstant observations /
    2)
    (Fraction.Order.Field.div_pos_direct (surfaceLowerConstant_positive observations) (by decide)) floor
  exact ⟨⟨degree, branch⟩, ⟨grid, geometry, source, sewing⟩,
    ⟨newSheet, rfl, period, joining, coercivity, comparison⟩,
    max period.cut.index (max joining.index (max (OddRawRequestTypes.stage grid coercivity) comparison.request.index)),
    rfl⟩

section
variable {prepared observations preparation radius regular} {first : Fin genus} {floor : Nat}

/-- The original polynomial has degree twice the genus plus one. -/
theorem degree (request : OddRawRequest prepared observations preparation radius regular first floor) :
    curve.polynomial.natDegree = 2 * genus + 1 :=
  request.oddCurve.degree

open Purelib.Curves.Hyperelliptic in
/-- The reciprocal origin has ramification order one. -/
theorem branch (request : OddRawRequest prepared observations preparation radius regular first floor) :
    Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1 :=
  request.oddCurve.branch

/-- Actual retained raw-energy grid. -/
abbrev grid (request : OddRawRequest prepared observations preparation radius regular first floor) :
    RawEnergyGrid observations preparation radius :=
  request.core.grid

/-- Shared odd surface geometry on that exact grid. -/
abbrev geometry (request : OddRawRequest prepared observations preparation radius regular first floor) :
    OddRawRequestTypes.Geometry (regular := regular) request.grid :=
  request.core.geometry

/-- Original odd source preparation at the selected basis and floor. -/
abbrev source (request : OddRawRequest prepared observations preparation radius regular first floor) :
    OddRawRequestTypes.Source request.grid request.geometry first floor :=
  request.core.source

/-- Sewing and annular requests for the retained grid. -/
abbrev sewing (request : OddRawRequest prepared observations preparation radius regular first floor) :
    SewingSchedule request.grid floor :=
  request.core.sewing

/-- Selected sheet of the refined period geometry. -/
abbrev newSheet (request : OddRawRequest prepared observations preparation radius regular first floor) : Fin 2 :=
  request.schedules.newSheet

/-- The selected sheet is exactly the canonical period sheet. -/
theorem sheet_eq (request : OddRawRequest prepared observations preparation radius regular first floor) :
    request.newSheet = canonicalPeriodSheet (lifted := lifted) (sheet := sheet) (periodGeometry request.grid) :=
  request.schedules.sheet_eq

/-- Physical period and cut requests retaining the selected sheet. -/
abbrev period (request : OddRawRequest prepared observations preparation radius regular first floor) :
    RawPeriodSchedule prepared request.sewing request.newSheet floor floor :=
  request.schedules.period

/-- Odd exterior joining schedule retaining the sewing data. -/
abbrev joining (request : OddRawRequest prepared observations preparation radius regular first floor) :
    OddExteriorSchedule request.grid request.sewing floor :=
  request.schedules.joining

/-- Actual source coercivity schedule for the retained grid. -/
abbrev coercivity (request : OddRawRequest prepared observations preparation radius regular first floor) :
    OddRawRequestTypes.Coercivity request.grid request.source :=
  request.schedules.coercivity

/-- Original-energy comparison at half the protected surface lower constant. -/
abbrev comparison (request : OddRawRequest prepared observations preparation radius regular first floor) :
    OriginalEnergyComparison prepared (periodGeometry request.grid)
      (surfaceLowerConstant observations / 2) floor :=
  request.schedules.comparison

end

variable {prepared observations preparation radius regular} {first : Fin genus} {floor : Nat}
  (request : OddRawRequest prepared observations preparation radius regular first floor)

/-- The retained period cut index lies below the raw request index. -/
theorem period_le : request.period.cut.index ≤ request.index := by
  rw [request.index_eq]
  exact Data.Nat.Order.le_max_left _ _

/-- The exterior joining schedule index lies below the raw request index. -/
theorem joining_le : request.joining.index ≤ request.index := by
  rw [request.index_eq]
  exact (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)

/-- The retained coercivity stage lies below the raw request index. -/
theorem coercivity_le : OddRawRequestTypes.stage request.grid request.coercivity ≤ request.index := by
  rw [request.index_eq]
  exact (Data.Nat.Order.le_max_left _ _).trans ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _
    _))

/-- The original-energy matrix comparison index lies below the raw request index. -/
theorem comparison_le : request.comparison.request.index ≤ request.index := by
  rw [request.index_eq]
  exact (Data.Nat.Order.le_max_right _ _).trans ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _
    _))

/-- The actual sewing request index lies below the raw request index. -/
theorem sewing_le : request.sewing.sewing.index ≤ request.index :=
  request.sewing.sewing_le.trans ((request.joining.sewing_le request.grid request.sewing).trans request.joining_le)

/-- The actual annular request index lies below the raw request index. -/
theorem annular_le : request.sewing.annular.index ≤ request.index :=
  request.sewing.annular_le.trans ((request.joining.sewing_le request.grid request.sewing).trans request.joining_le)

/-- The odd raw request respects its requested floor. -/
theorem floor_le : floor ≤ request.index := request.coercivity.floor_le.trans request.coercivity_le

end OddRawRequest
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOddRawRequest
