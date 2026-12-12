module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Branches.BranchConfiguration
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PointBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SharedSums
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourIntersection
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementPrograms
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Periods.PreparedCoveredPeriodComparison
import Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveCover
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains
import Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates
import Purelib.Topology.Surface.Cut.IntegralPairing
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.SharedPeriods
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.ScalarSums
import Init.Data.List.Basic
import Init.Data.Nat.Basic
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.BoundaryWord
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Family
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PreparedRootClosedPeriodBank
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Tactic.Ring

public section

/-!
# Automatic requested accuracy for the original standard periods

Geometric counts and scalar budgets are selected before the original A/B
request polynomials. The same retained domains then supply shared numerical
values with certified error below the requested tolerance on the whole tail.
-/

section

open Purelib
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.PointBanks.RegularPrimitiveSplits
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SharedSums.RegularPrimitiveSplits.SheetEntries
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodFragments
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodReadback
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Curves.Hyperelliptic.Periods.PreparedCoveredPeriodComparison.PreparedPrimitiveChargeBounds
open Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveCover
open Purelib.Curves.Hyperelliptic.Readings
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
open Purelib.Curves.Hyperelliptic.Topology
open Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank.FaceDomainBank (stepsBound)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates.PreparedRefinementRootEndpoints (RootClosedState)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (Named)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank (FaceScalarBudgets)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes (FaceSharedMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourIntersection (IntersectionRow)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodReadback.IntersectionRow (PrimitiveComparison)
open Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveCover (CoveredPeriodStage)
open Purelib.Curves.Hyperelliptic.Periods.PreparedCoveredPeriodComparison.PreparedPrimitiveChargeBounds (
  CoveredPeriodRequest)
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledSumRequest)
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (IndicesAbove)
open Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore (standardDifferentials)
open Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementPrograms (rawPeriodDataOfData)
open Purelib.Approximation.Rational.Budget.Aggregate (perTerm)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.PeriodFragments (GridFragments)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree}
  {base : FramedPuncturedGrid curve
    (Branches.BranchConfiguration.configurationOfData curve branches).branches higher}
  {lifted : LiftedPuncturedGrid base}
  {integral : Topology.Surface.Cut.IntegralPairing.CutBoundaryWord lifted.cutBoundaryWord}
  {index differential : Fin genus} {row :
    IntersectionRow lifted integral index}
  {minimum : Nat} {target : Rational} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods

/-- Geometry, original request polynomials, and their scalar certificates are prepared before the final numerical bank.
Later contact floors reuse this data without rerunning the original covered-stage preparation. -/
structure RequestedPreparation (row : TourIntersection.IntersectionRow lifted integral index) (differential : Fin genus)
    (minimum : Nat) (target : Rational) (domains : DomainBanks.FaceDomainBank lifted.frames
      base.faces.regulars) : Type 2 where
  /-- The cached finite bound on all original grid and analytic fragments. -/ pieces : Nat
  /-- The retained face scalar budgets for the original differential, fragment count and quarter target. -/ scalars :
    FaceScalarBudgets (PeriodMatrix.standardDifferential differential) pieces (target / 4) domains
  /-- The original A/B covered-period comparison prepared with the quarter target. -/ comparison :
    IntersectionRow.PrimitiveComparison row differential minimum (target / 4)
  /-- The actual shared-grid splitting of the original A/B primitive requests. -/ fragments :
    GridFragments comparison
  /-- The actual fragment sheet assignments on the original retained face domains. -/ assignments :
    GridFragments.SheetAssignments fragments domains
  /-- Every original A request polynomial is prepared above the retained common scalar stage. -/ a_indices :
    IndicesAbove (FaceScalarBudgets.index scalars) comparison.a.request.requests
  /-- Every original B request polynomial is prepared above that same scalar stage. -/ b_indices :
    IndicesAbove (FaceScalarBudgets.index scalars) comparison.b.request.requests
  /-- The actual A splitting and analytic step count are bounded by the retained fragment allowance. -/ a_count :
    fragments.a.splits.count * (2 * FaceDomainBank.stepsBound domains + 5) ≤ pieces
  /-- The actual B splitting and analytic step count are bounded by the retained fragment allowance. -/ b_count :
    fragments.b.splits.count * (2 * FaceDomainBank.stepsBound domains + 5) ≤ pieces

constructive_injectivity RequestedPreparation

/-- A total requested comparison of both original standard programs. All counts, selected indices, shared values and
verified error bounds are retained. -/
structure RequestedSharedReadings (row : TourIntersection.IntersectionRow lifted integral index) (differential : Fin
  genus)
    (minimum : Nat) (target : Rational) (domains : DomainBanks.FaceDomainBank lifted.frames
      base.faces.regulars)
    (extraPoints : List Data.Gaussian.Basic.Canonical) extends
      RequestedPreparation row differential minimum
      target domains where
  /-- The shared original A/B numerical readings on the retained domains, extra points and scalar floor. -/ shared :
    SharedPeriods.SharedReadings assignments (Aggregate.perTerm (target / 4) pieces / 64) extraPoints
    (FaceScalarBudgets.index scalars)
  /-- The retained A reading error is strictly below the original quarter target. -/ a_small : shared.a.bound < target /
    4
  /-- The retained B reading error is strictly below the original quarter target. -/ b_small : shared.b.bound < target /
    4

constructive_injectivity RequestedSharedReadings

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods.RequestedPreparation

/-- Every local request obtained from the retained original cover is above the supplied stage floor. -/
theorem ofCover_indices {source : Differentials.Basic.Differential genus}
    {root : Named}
    {initial : RootClosedState curve source root}
    {targets : List (Differentials.Basic.Differential genus)} {count minimum : Nat}
    (cover : CoveredPeriodStage initial targets count minimum) (differential :
      Differentials.Basic.Differential genus)
    (target : Rational) (positive : 0 < target) (floor : Nat) :
    IndicesAbove floor (CoveredPeriodRequest.ofCover cover differential target
      positive floor).request.requests := by
  let requested := CoveredPeriodRequest.ofCover cover differential target positive floor
  have equal : requested.request.minimumIndex = floor := ControlledSumRequest.acquire_minimumIndex ..
  exact equal ▸ requested.request.indices_ge

/-- Domain preparation and original coverage determine the sufficient finite scalar index. Neither original polynomial
bank is prepared twice. -/
@[expose] def build (row : TourIntersection.IntersectionRow lifted integral index) (differential : Fin genus) (minimum :
  Nat)
    (target : Rational) (positive : 0 < target) (domains : DomainBanks.FaceDomainBank lifted.frames
      base.faces.regulars) :
    RequestedPreparation row differential minimum
      target domains := by
  let aCover := CoveredPeriodStage.acquire row.period.aInitial (PreparedRefinementProgramCore.standardDifferentials
    genus) genus minimum
  let bCover := CoveredPeriodStage.acquire row.period.bInitial (PreparedRefinementProgramCore.standardDifferentials
    genus) genus minimum
  let parents := aCover.retained.current.state.parents.length + bCover.retained.current.state.parents.length
  let gridCount := base.bank.grid.vertical.length + base.bank.grid.horizontal.length + 1
  let analyticCount := 2 * FaceDomainBank.stepsBound domains + 5
  let pieces := parents * gridCount * analyticCount
  have smallPositive : 0 < target / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
  let scalars := FaceScalarBudgets.build (PeriodMatrix.standardDifferential differential) pieces (target / 4)
    smallPositive domains
  let floor := FaceScalarBudgets.index scalars
  let a := CoveredPeriodRequest.ofCover aCover (PeriodMatrix.standardDifferential differential) (target / 4)
    smallPositive floor
  let b := CoveredPeriodRequest.ofCover bCover (PeriodMatrix.standardDifferential differential) (target / 4)
    smallPositive floor
  let comparison : IntersectionRow.PrimitiveComparison row differential minimum (target / 4) := ⟨a, b, max a.stage
    b.stage, rfl⟩
  let fragments := GridFragments.build comparison
  let assignments := fragments.assign domains
  have aIndices : IndicesAbove floor comparison.a.request.requests :=
    ofCover_indices ..
  have bIndices : IndicesAbove floor comparison.b.request.requests :=
    ofCover_indices ..
  have aCount : fragments.a.splits.count * analyticCount ≤ pieces := by
    have splitBound := fragments.a.splits.count_le
    simp only [fragments.axes.vertical_eq, fragments.axes.horizontal_eq, Map.length_map, -eq_self, -iff_self]
      at splitBound
    have parentCount : (comparison.a.cover.retained.current.state.parents.map
        (PreparedEdgeRecasting.recastCenteredEdge (PeriodMatrix.standardDifferential differential))).length ≤ parents :=
          by
      rw [Map.length_map]
      exact Nat.le_add_right _ _
    simp only [Map.length_map, -eq_self, -iff_self] at parentCount
    exact Nat.mul_le_mul_right analyticCount (splitBound.trans (Nat.mul_le_mul_right gridCount parentCount))
  have bCount : fragments.b.splits.count * analyticCount ≤ pieces := by
    have splitBound := fragments.b.splits.count_le
    simp only [fragments.axes.vertical_eq, fragments.axes.horizontal_eq, Map.length_map, -eq_self, -iff_self]
      at splitBound
    have parentCount : (comparison.b.cover.retained.current.state.parents.map
        (PreparedEdgeRecasting.recastCenteredEdge (PeriodMatrix.standardDifferential differential))).length ≤ parents :=
          by
      rw [Map.length_map]
      exact Nat.le_add_left _ _
    simp only [Map.length_map, -eq_self, -iff_self] at parentCount
    exact Nat.mul_le_mul_right analyticCount (splitBound.trans (Nat.mul_le_mul_right gridCount parentCount))
  exact ⟨pieces, scalars, comparison, fragments, assignments, aIndices, bIndices, aCount, bCount⟩

/-- Read both actual period programs from the bank already used by the surface and observation consumers. The threshold
is computed by `build`. -/
@[expose] def readWith (prepared :
  RequestedPreparation row differential minimum
  target domains)
    (positive : 0 < target) (extraPoints : List Data.Gaussian.Basic.Canonical) {stage : Nat}
    (numerics : FacePrimitiveBank (PeriodMatrix.standardDifferential differential) stage domains)
    (later : FaceScalarBudgets.index prepared.scalars ≤ stage) :
    RequestedSharedReadings row differential minimum
      target domains extraPoints := by
  let points := (SheetEntries.points prepared.assignments.a ++ SheetEntries.points prepared.assignments.b) ++
    extraPoints
  let budgets := FaceScalarBudgets.meshes points prepared.scalars
  let meshes := FaceSharedMeshes.build budgets numerics
    ((FaceScalarBudgets.meshes_index prepared.scalars points).le.trans later)
  let shared : SharedPeriods.SharedReadings prepared.assignments
      (Aggregate.perTerm (target / 4) prepared.pieces / 64) extraPoints
      (FaceScalarBudgets.index prepared.scalars) :=
    ⟨points, rfl, budgets, stage, stage, by
      rewrite [FaceScalarBudgets.meshes_index]
      exact Nat.le_antisymm (Data.Nat.Order.le_max_left _ _)
        (Data.Nat.Order.max_le (Nat.le_refl _) (Data.Nat.Order.max_le later later)),
      numerics, meshes,
      SharedSum.build meshes prepared.assignments.a
        (fun _ member => List.mem_append_left _ (List.mem_append_left _ member)),
      SharedSum.build meshes prepared.assignments.b
        (fun _ member => List.mem_append_left _ (List.mem_append_right _ member))⟩
  have smallPositive : 0 < target / 4 := Fraction.Order.Field.div_pos_direct positive (by decide)
  exact ⟨prepared, shared,
    shared.a.bound_lt smallPositive later prepared.a_indices prepared.a_count,
    shared.b.bound_lt smallPositive later prepared.b_indices prepared.b_count⟩

/-- Reading with the supplied numerical bank preserves its exact original stage. -/
theorem readWith_index (prepared :
  RequestedPreparation row differential minimum
  target domains)
    (positive : 0 < target) (extraPoints : List Data.Gaussian.Basic.Canonical) {stage : Nat}
    (numerics : FacePrimitiveBank (PeriodMatrix.standardDifferential differential) stage domains)
    (later : FaceScalarBudgets.index prepared.scalars ≤ stage) :
    (prepared.readWith positive extraPoints numerics later).shared.numericalIndex = stage := rfl

/-- Reading both retained periods reuses exactly the supplied original numerical bank. -/
theorem readWith_numerics (prepared :
  RequestedPreparation row differential minimum
  target domains)
    (positive : 0 < target) (extraPoints : List Data.Gaussian.Basic.Canonical) {stage : Nat}
    (numerics : FacePrimitiveBank (PeriodMatrix.standardDifferential differential) stage domains)
    (later : FaceScalarBudgets.index prepared.scalars ≤ stage) :
    HEq (prepared.readWith positive extraPoints numerics later).shared.numerics numerics := HEq.rfl

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods.RequestedPreparation

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods.RequestedSharedReadings

/-- A quarter-target local error pays the original two-part aggregate comparison target. -/
private theorem pay {error target : Rational} (small : error < target / 4) : 2 * error + 2 * (target / 4) <
  target := by
  have bound := Fraction.Order.Arithmetic.add_lt_add_right_direct
    (Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) small) (2 *
      (target / 4))
  exact bound.trans_eq (by
    rw [show 2 * (target / 4) + 2 * (target / 4) = (target / 4) * 4 by ring1]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))

/-- The retained shared A reading approximates the original standard A period throughout its requested stage tail. -/
theorem a_accurate {extraPoints : List Data.Gaussian.Basic.Canonical}
    (requested : RequestedSharedReadings row
      differential minimum target domains extraPoints)
    (stage : Nat) (later : requested.comparison.stage ≤ stage) :
    Data.Gaussian.Norm.Basic.normSq (requested.shared.a.value -
      (((PreparedRefinementPrograms.rawPeriodDataOfData curve branches).aProgram differential index).integral.model
        stage).integralSample) < target :=
  (requested.shared.a_accurate stage later).trans
    (pay requested.a_small)

/-- The retained shared B reading approximates the original standard B period throughout its requested stage tail. -/
theorem b_accurate {extraPoints : List Data.Gaussian.Basic.Canonical}
    (requested : RequestedSharedReadings row
      differential minimum target domains extraPoints)
    (stage : Nat) (later : requested.comparison.stage ≤ stage) :
    Data.Gaussian.Norm.Basic.normSq (requested.shared.b.value -
      (((PreparedRefinementPrograms.rawPeriodDataOfData curve branches).bProgram differential index).integral.model
        stage).integralSample) < target :=
  (requested.shared.b_accurate stage later).trans
    (pay requested.b_small)

/-- The retained common numerical stage meets the actual supplied point-bank budgets. -/
theorem budgets_le {extraPoints : List Gaussian}
    (requested : RequestedSharedReadings row differential minimum target domains extraPoints) :
    requested.shared.budgets.index ≤ requested.shared.numericalIndex := by
  rewrite [requested.shared.numericalIndex_eq]
  exact (Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)

/-- View a GIVEN certified readWith result as its original numerical execution, without running readWith again.

All input bank/Frame/domain objects and exact observations are forwarded
from the supplied result. Its whole original factory is used only in the
erased proof of the original shared-mesh build identity. No A/B cover,
request, source model, primitive bank or observation is acquired again.
-/
def toAcquisition (prepared : RequestedPreparation row differential minimum target domains)
    (positive : 0 < target) (extraPoints : List Gaussian) {stage : Nat}
    (numerics : FacePrimitiveBank (PeriodMatrix.standardDifferential differential) stage domains)
    (later : FaceScalarBudgets.index prepared.scalars ≤ stage)
    (cached : {value : RequestedSharedReadings row differential minimum target domains extraPoints //
      value = prepared.readWith positive extraPoints numerics later}) :
    FaceSharedMeshes.Acquisition cached.val.shared.budgets cached.val.shared.numerics cached.val.budgets_le := by
  have whole : cached.val.shared.meshes = FaceSharedMeshes.build cached.val.shared.budgets
      cached.val.shared.numerics cached.val.budgets_le := by
    rcases cached with ⟨value, factory⟩
    cases factory
    rfl
  exact ⟨⟨base.bank.toBranchCellBank, lifted.frames, base.faces.regulars, domains,
      PeriodMatrix.standardDifferential differential, cached.val.shared.points,
      Aggregate.perTerm (target / 4) cached.val.pieces / 64,
      PreparedPrimitiveSamples.differentialNumerator (PeriodMatrix.standardDifferential differential),
      cached.val.shared.numericalIndex⟩,
    cached.val.shared.budgets, cached.val.shared.numerics, cached.val.shared.meshes,
    ⟨rfl, rfl, rfl, whole⟩⟩

/-- The numerical view forwards the literal given old shared observation cache. -/
theorem toAcquisition_shared (prepared : RequestedPreparation row differential minimum target domains)
    (positive : 0 < target) (extraPoints : List Gaussian) {stage : Nat}
    (numerics : FacePrimitiveBank (PeriodMatrix.standardDifferential differential) stage domains)
    (later : FaceScalarBudgets.index prepared.scalars ≤ stage)
    (cached : {value : RequestedSharedReadings row differential minimum target domains extraPoints //
      value = prepared.readWith positive extraPoints numerics later}) :
    (toAcquisition prepared positive extraPoints numerics later cached).shared = cached.val.shared.meshes := by
  unfold toAcquisition
  rfl

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedStandardPeriods.RequestedSharedReadings

end
