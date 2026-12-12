module
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartSamples

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyEndBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ChartComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.EnergyEndAssembly
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapJoins
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid

open Purelib

open Purelib.Data.Rat

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

public section

/-!
# Acquire the actual odd surface energy after all original root-join stages

The canonical odd exterior has one root-closed component. Its retained
component supplies every join request before the shared chart readings.
The resulting energy and endpoint bank refer to the same samples.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.OddRootEnergy

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation (Entry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Request
  (ChartRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {localTarget localArea chartTarget : InverseRootPolynomial.Coordinate} {floor index depth readingIndex :
    Nat} {box : Rational.Box}
  {sample : Charts.Reciprocal.Cap.Primitives.Sample cap differential index box} {shared :
    Face.PrimitiveData.FacePrimitiveBank differential index domains}

/-- Select the existing component, without preparing its program again. -/
@[expose] def singleComponent (prepared :
  ExteriorProgram.AllSurfacePreparation
  regular domains differential) (one : prepared.components.length = 1) :
    { component :
      ExteriorProgram.SurfaceComponent
      regular domains differential // prepared.components = [component] } :=
  match equal : prepared.components with
  | [] => by rw [equal] at one; cases one
  | [component] => ⟨component, rfl⟩
  | _ :: _ :: tail => by
      have impossible : tail.length + 2 = 1 := by simpa only [equal, List.length_cons] using one
      omega

/-- The original all-surface preparation has exactly one component when the reciprocal origin has order one. -/
theorem build_odd_component_count (regular : Charts.Reciprocal.Disk.RegularBounds.Data cap)
    (domains : Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars)
      (differential : Differentials.Basic.Differential genus)
    (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1) :

      (ExteriorProgram.AllSurfacePreparation.build
      regular domains differential).components.length = 1 := by
  change ((PeriodPrograms.exteriorPrograms lifted differential).map
    (ExteriorProgram.SurfaceComponent.build
    regular domains)).length = 1
  rw [List.Map.length_map]
  cases shape : curve.degreeShape with
  | even degree =>
      have empty : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 0 := by rw
        [Charts.Reciprocal.HyperellipticReciprocal.originOrder, shape]
      exact Nat.noConfusion (empty.symm.trans branch)
  | odd degree => rw [PeriodPrograms.exteriorPrograms, shape]; rfl

namespace Request.ChartRequest

variable {prepared :
  ExteriorProgram.AllSurfacePreparation
  regular domains differential} {target areaTarget : InverseRootPolynomial.Coordinate}
  {request : AllSurfacePreparation.Request prepared target
    areaTarget floor} {charts :
    AllSurfacePreparation.Request.ChartRequest request
    chartTarget}

/-- Retained root-return request, chart plan, evaluation, shared energy and endpoint bank for
`RootEnergyAcquisition`. -/
structure RootEnergyData (charts : ChartRequest request chartTarget)
    (component : ExteriorProgram.SurfaceComponent regular domains differential)
    (joining energyTarget : InverseRootPolynomial.Coordinate) (energyFloor : Nat)
    {sampleIndex : Nat}
    (sampleValue : Charts.Reciprocal.Cap.Primitives.Sample cap differential sampleIndex collar.box)
    (sharedValue : Face.PrimitiveData.FacePrimitiveBank differential sampleIndex domains)
    (sampleDepth sampleReadingIndex : Nat) where
  /-- The original component's retained junction and closing root-return request. -/
  roots : ExteriorProgram.SurfacePreparation.EnergyRootRequest component.prepared joining floor
  /-- The original chart plan for the retained cap sample. -/
  plan : ChartRequest.Plan charts sampleValue
  /-- The actual shared chart evaluation on the retained samples and stages. -/
  evaluated : ChartRequest.Plan.Evaluation plan sharedValue
    sampleDepth sampleReadingIndex
  /-- The cached shared energy on that exact original chart evaluation. -/
  energy : ChartRequest.Plan.SharedEnergy evaluated energyTarget energyFloor
  /-- The actual endpoint bank on the retained joined component spine. -/
  ends : Charts.Reciprocal.Disk.EnergyEndBank sampleValue sampleReadingIndex energy.depth
    charts.localChart roots.joined.spine.bank

/-- Stage, occurrence-readback, endpoint-bank and residual-bound laws for `RootEnergyAcquisition`. -/
structure RootEnergyLaws (charts : ChartRequest request chartTarget)
    (component : ExteriorProgram.SurfaceComponent regular domains differential)
    (joining energyTarget : InverseRootPolynomial.Coordinate) (depthFloor energyFloor : Nat)
    {sampleIndex : Nat}
    (sampleValue : Charts.Reciprocal.Cap.Primitives.Sample cap differential sampleIndex collar.box)
    (sharedValue : Face.PrimitiveData.FacePrimitiveBank differential sampleIndex domains)
    (sampleDepth sampleReadingIndex : Nat)
    (data : RootEnergyData charts component joining energyTarget energyFloor
      sampleValue sharedValue sampleDepth sampleReadingIndex) : Prop where
  /-- The retained sample index meets the original chart request. -/
  later : charts.index ≤ sampleIndex
  /-- The depth is exactly the maximum of the supplied floor and original chart depth. -/
  depth_eq : sampleDepth = max depthFloor charts.depth
  /-- The reading index is exactly the maximum of the original chart stage and root-return index. -/
  readingIndex_eq : sampleReadingIndex = max data.plan.stage data.roots.index
  /-- The evaluated entries retain exactly the original component's ordered occurrences. -/
  occurrences_eq :
    data.evaluated.samples.values.map (fun entry => entry.entry.occurrence) = component.prepared.occurrences
  /-- The endpoint bank is exactly the original root request's readback of the same energy data. -/
  ends_eq : ∀ branch : HyperellipticReciprocal.originOrder curve = 1,
    data.ends = data.roots.endBank data.evaluated.samples.values data.energy.data branch occurrences_eq
  /-- The endpoint residual satisfies the original parent-count and allocated chart/root-return bound. -/
  residual_bound : Gaussian.Norm.Basic.normSq data.ends.residual ≤
    2 * ((component.program.cache.parents.length : InverseRootPolynomial.Coordinate) *
      ((component.program.cache.parents.length : InverseRootPolynomial.Coordinate) * (80 *
        charts.localChart + 2 * data.roots.allowance)) +
        (80 * charts.localChart + 2 * data.roots.allowance))

/-- The actual odd surface energy and endpoint bank acquired after all original root-join stages.

The shared sample, face primitives and chart readings retain their exact component occurrences and a certified residual
bound. -/
structure RootEnergyAcquisition (charts : ChartRequest request chartTarget)
    (component : ExteriorProgram.SurfaceComponent regular domains differential)
    (joining energyTarget : InverseRootPolynomial.Coordinate) (depthFloor energyFloor : Nat) where
  /-- The retained common polynomial sample index. -/
  index : Nat
  /-- The actual cap primitive sample at the retained common index. -/
  sample : Charts.Reciprocal.Cap.Primitives.Sample cap differential index collar.box
  /-- The original face primitive bank at that same index. -/
  shared : Face.PrimitiveData.FacePrimitiveBank differential index domains
  /-- The retained common source refinement depth. -/
  depth : Nat
  /-- The retained endpoint reading index after chart and root-return preparation. -/
  readingIndex : Nat
  /-- Retained root-return request, chart plan, evaluation, shared energy and endpoint bank. -/
  data : RootEnergyData charts component joining energyTarget energyFloor sample shared depth readingIndex
  /-- Stage, occurrence-readback, endpoint-bank and residual-bound laws for this acquisition. -/
  laws : RootEnergyLaws charts component joining energyTarget depthFloor energyFloor sample shared
    depth readingIndex data

constructive_injectivity RootEnergyAcquisition

namespace RootEnergyAcquisition

/-- The original component's retained junction and closing root-return request. -/
abbrev roots {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    ExteriorProgram.SurfacePreparation.EnergyRootRequest component.prepared joining floor :=
  acquisition.data.roots

/-- The original chart plan for the retained cap sample. -/
abbrev plan {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    ChartRequest.Plan charts acquisition.sample :=
  acquisition.data.plan

/-- The actual shared chart evaluation on the retained samples and stages. -/
abbrev evaluated {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    ChartRequest.Plan.Evaluation acquisition.plan acquisition.shared
      acquisition.depth acquisition.readingIndex :=
  acquisition.data.evaluated

/-- The cached shared energy on that exact original chart evaluation. -/
abbrev energy {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    ChartRequest.Plan.SharedEnergy acquisition.evaluated energyTarget energyFloor :=
  acquisition.data.energy

/-- The actual endpoint bank on the retained joined component spine. -/
abbrev ends {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    Charts.Reciprocal.Disk.EnergyEndBank acquisition.sample acquisition.readingIndex acquisition.energy.depth
      charts.localChart acquisition.roots.joined.spine.bank :=
  acquisition.data.ends

/-- The retained sample index meets the original chart request. -/
theorem later {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    charts.index ≤ acquisition.index :=
  acquisition.laws.later

/-- The depth is exactly the maximum of the supplied floor and original chart depth. -/
theorem depth_eq {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    acquisition.depth = max depthFloor charts.depth :=
  acquisition.laws.depth_eq

/-- The reading index is exactly the maximum of the original chart stage and root-return index. -/
theorem readingIndex_eq {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    acquisition.readingIndex = max acquisition.plan.stage acquisition.roots.index :=
  acquisition.laws.readingIndex_eq

/-- The evaluated entries retain exactly the original component's ordered occurrences. -/
theorem occurrences_eq {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    acquisition.evaluated.samples.values.map (fun entry => entry.entry.occurrence) =
      component.prepared.occurrences :=
  acquisition.laws.occurrences_eq

/-- The endpoint bank is exactly the original root request's readback of the same energy data. -/
theorem ends_eq {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    ∀ branch : HyperellipticReciprocal.originOrder curve = 1,
      acquisition.ends =
        acquisition.roots.endBank acquisition.evaluated.samples.values acquisition.energy.data branch
          acquisition.occurrences_eq :=
  acquisition.laws.ends_eq

/-- The endpoint residual satisfies the original parent-count and allocated chart/root-return bound. -/
theorem residual_bound {component : ExteriorProgram.SurfaceComponent regular domains differential}
    {joining energyTarget : InverseRootPolynomial.Coordinate} {depthFloor energyFloor : Nat}
    (acquisition : RootEnergyAcquisition charts component joining energyTarget depthFloor energyFloor) :
    Gaussian.Norm.Basic.normSq acquisition.ends.residual ≤
      2 * ((component.program.cache.parents.length : InverseRootPolynomial.Coordinate) *
        ((component.program.cache.parents.length : InverseRootPolynomial.Coordinate) * (80 *
          charts.localChart + 2 * acquisition.roots.allowance)) +
          (80 * charts.localChart + 2 * acquisition.roots.allowance)) :=
  acquisition.laws.residual_bound

end RootEnergyAcquisition

/-- Choose the original cross-segment and closing requests first; every
later endpoint and fan belongs to the supplied shared bank. Its numerical
stage may already have been raised by the standard-period requests. -/
@[expose] def acquireRootEnergy (charts :
  AllSurfacePreparation.Request.ChartRequest request
  chartTarget)
    (component :
      ExteriorProgram.SurfaceComponent
      regular domains differential) (single : prepared.components = [component])
    (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1)
    (joining energyTarget : InverseRootPolynomial.Coordinate) (joinPositive : 0 < joining) (energyPositive
      : 0 < energyTarget)
    (depthFloor energyFloor : Nat) {index : Nat}
    (sample : Charts.Reciprocal.Cap.Primitives.Sample cap differential index collar.box)
    (shared : Face.PrimitiveData.FacePrimitiveBank differential index domains) (later
      : charts.index ≤ index) :
    RootEnergyAcquisition charts
      component joining energyTarget depthFloor energyFloor := open Approximation in by
  let roots :=
    ExteriorProgram.SurfacePreparation.EnergyRootRequest.build
    component.prepared joining joinPositive floor
  let plan :=
    AllSurfacePreparation.Request.ChartRequest.Plan.build
    charts sample
  let depth := max depthFloor charts.depth
  let readingIndex := max plan.stage roots.index
  let evaluated := plan.evaluate shared depth readingIndex later (Nat.Order.le_max_right _ _)
    (Nat.Order.le_max_left _ _)
  let energy := evaluated.energy branch energyTarget energyPositive energyFloor
  have occurrences : evaluated.samples.values.map (fun entry => entry.entry.occurrence) = component.prepared.occurrences
    := by
    calc
      _ = (evaluated.samples.values.map ChartSamples.ChartedEntry.entry).map
        Entry.occurrence := by
        rw [List.Map.map_map];
        rfl
      _ = component.prepared.occurrences := by
        rw [evaluated.samples.entries_eq, request.occurrences_eq, prepared.occurrences_eq, single]
        change component.prepared.occurrences ++ [] = component.prepared.occurrences
        exact List.Append.append_nil _
  let ends := roots.endBank evaluated.samples.values energy.data branch occurrences
  have nonnegative : 0 ≤ charts.localChart := charts.localChart_eq ▸ (Rational.Budget.Aggregate.perTerm_positive
    charts.positive _).le
  have bound := roots.endBank_bound evaluated.samples.values energy.data branch occurrences nonnegative
    (Nat.Order.le_max_right _ _)
  have counted : ((component.prepared.occurrences.map (fun item => item.compared.entered.cache.parents)).flatten.length
    : Nat) =
      component.program.cache.parents.length := congrArg List.length component.prepared.parents_eq
  rw [counted] at bound
  exact ⟨index, sample, shared, depth, readingIndex,
    ⟨roots, plan, evaluated, energy, ends⟩,
    ⟨later, rfl, rfl, occurrences, (fun _ => rfl), bound⟩⟩

end Request.ChartRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.OddRootEnergy
