module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ReciprocalAreaComparison
import Purelib.Integration.Path.IncrementArea
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPlans
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ReciprocalCapPreparation
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Riemann.Integration.PreparedParentSplitting
import Purelib.Riemann.Integration.RectangularPrimitiveAccuracy
import Purelib.Riemann.Meshes.GridLiftedBoundaryLoops
import Purelib.Riemann.Meshes.PuncturedGridFaces
import Purelib.Riemann.Paths.PreparedPathDecomposition
import Purelib.Riemann.Paths.PreparedPathParentCaches
import Purelib.Riemann.Readings.PreparedPrimitiveSamples
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

public section

/-!
# Shared surface/cap requests across every exterior occurrence

One request pays the full occurrence count before choosing the common cap
and face index. Area concatenation retains every internal excursion and all
cross terms between segment totals. The retained source paths, shared
triangle edges and cap paths are consumed without a second preparation.
-/

section

open Purelib
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalSideArea
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Integration.Path

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPlans
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Riemann.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (AllSurfacePreparation SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison (CapRequest)
open Purelib.Riemann.Normalization
open Purelib.Integration.Path.IncrementArea (Summary)
open Purelib.Approximation.Rational.Budget.Aggregate (perTerm perTerm_positive count_mul_perTerm_lt)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential :
    Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

/-- Read the maximum of zero and all actual exterior occurrence source bounds. -/
@[expose] def sourceMaximum : List (SurfaceOccurrence regular domains differential) →
  Coordinate
  | [] => 0
  | head :: tail => max head.cap.sourceBound
    (sourceMaximum
    tail)

/-- The retained exterior source-bound maximum is nonnegative. -/
theorem sourceMaximum_nonnegative (occurrences : List (SurfaceOccurrence regular domains differential))
  : 0 ≤ sourceMaximum
  occurrences := by
  cases occurrences with
  | nil => exact le_rfl
  | cons head tail => exact head.cap.sourceBound_nonnegative.trans (Fraction.Order.Basic.le_max_left _ _)

/-- Every actual original exterior occurrence source bound is below the retained maximum. -/
theorem sourceBound_le (occurrences : List (SurfaceOccurrence regular domains differential)) :
    ∀ item ∈ occurrences, item.cap.sourceBound ≤
      sourceMaximum occurrences
      := by
  induction occurrences with
  | nil => intro item member; cases member
  | cons head tail ih =>
      intro item member
      rcases Membership.mem_cons.mp member with rfl | member
      · exact Fraction.Order.Basic.le_max_left _ _
      · exact (ih item member).trans (Fraction.Order.Basic.le_max_right _ _)

set_option genInjectivity false in
/-- One actual exterior surface occurrence and its paid source/cap comparison request. -/
structure Entry (regular : RegularBounds.Data cap) (domains : FaceDomainBank lifted.frames
  base.faces.regulars)
    (differential : Differential genus) (target areaTarget : Coordinate)
      (floor : Nat) where
  /-- The exact original surface occurrence retained by this request. -/ occurrence : SurfaceOccurrence
    regular domains differential
  /-- The actual cap comparison request on this occurrence's existing preparation. -/ request :
    CapRequest occurrence.cap target areaTarget floor

constructive_injectivity Entry

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Entry

/-- Prepare the supplied original exterior occurrence's cap comparison at the requested positive total and area targets.
-/
@[expose] def build (occurrence : SurfaceOccurrence regular domains differential) (target areaTarget :
  Coordinate)
    (positive : 0 < target) (areaPositive : 0 < areaTarget) (floor : Nat) :
      Entry regular domains
      differential target areaTarget floor :=
  ⟨occurrence, CapRequest.build occurrence.cap target areaTarget positive areaPositive floor⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Entry

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Entry

variable {target areaTarget : Coordinate} {floor : Nat}

/-- Read the common model stage paying every actual occurrence request and the caller floor. -/
@[expose] def maximum : List
  (Entry regular domains
  differential target areaTarget floor) → Nat
  | [] => floor
  | head :: tail => max head.request.index
    (maximum
    tail)

/-- Read the common reading stage paying every actual occurrence request and the caller floor. -/
@[expose] def readingMaximum : List
  (Entry regular domains
  differential target areaTarget floor) → Nat
  | [] => floor
  | head :: tail => max head.request.readingIndex
    (readingMaximum
    tail)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Entry

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

set_option genInjectivity false in
/-- Count-paid occurrence slope, side-area budget, component period plans, and common local allowance for
`Request`. -/
structure RequestBudgets (prepared : ExteriorProgram.AllSurfacePreparation regular domains differential)
    (target areaTarget : Coordinate) where
  /-- The cached actual exterior occurrence count. -/
  count : Nat
  /-- The cached common source bound across all original exterior occurrences. -/
  slope : Coordinate
  /-- The retained full-side area budget on this exact occurrence count and source bound. -/
  budget : SideAreaBudget slope count areaTarget
  /-- The cached period plans on the original exterior components. -/
  periods : ComponentPeriodPlans target prepared.components
  /-- The cached minimum local allowance required by the original period plans. -/
  periodLocal : Coordinate
  /-- The cached minimum coefficient allowance required by the original period plans. -/
  periodCoefficient : Coordinate
  /-- The cached positive allowance simultaneously paying original count, area and period obligations. -/
  localTarget : Coordinate

set_option genInjectivity false in
/-- Ordered occurrence request entries and common model and reading stages for `Request`. -/
structure RequestEntries
    {prepared : ExteriorProgram.AllSurfacePreparation regular domains differential}
    {target areaTarget : Coordinate}
    (budgets : RequestBudgets prepared target areaTarget) (floor : Nat) where
  /-- The complete ordered request bank on the original surface occurrences. -/
  entries : List (Entry regular domains differential budgets.localTarget budgets.budget.areaTarget floor)
  /-- The cached common model stage for all original occurrence requests. -/
  index : Nat
  /-- The cached common reading stage for all original occurrence requests. -/
  readingIndex : Nat

set_option genInjectivity false in
/-- Count, source-slope, period-minimum, local-allowance, positivity, and payment laws for `Request`. -/
structure RequestBudgetLaws
    {prepared : ExteriorProgram.AllSurfacePreparation regular domains differential}
    {target areaTarget : Coordinate}
    (budgets : RequestBudgets prepared target areaTarget) : Prop where
  /-- The count cache is exactly the original preparation's occurrence-list length. -/
  count_eq : budgets.count = prepared.occurrences.length
  /-- The slope cache is exactly the maximum of the original occurrence source bounds. -/
  slope_eq : budgets.slope = sourceMaximum prepared.occurrences
  /-- The local period allowance is exactly the retained plans' minimum. -/
  periodLocal_eq : budgets.periodLocal = budgets.periods.localMinimum
  /-- The coefficient allowance is exactly the retained plans' minimum. -/
  periodCoefficient_eq : budgets.periodCoefficient = budgets.periods.coefficientMinimum
  /-- The allowance is exactly the minimum of the count-paid total, side-area, local-period and coefficient
  budgets. -/
  localTarget_eq : budgets.localTarget =
    min (min (Aggregate.perTerm target budgets.count) budgets.budget.totalTarget)
      (min budgets.periodLocal budgets.periodCoefficient)
  /-- The retained common local allowance is strictly positive. -/
  positive : 0 < budgets.localTarget
  /-- The actual occurrence count squared times the retained allowance is below the original total target. -/
  total_paid :
    (budgets.count : Coordinate) * ((budgets.count : Coordinate) * budgets.localTarget) < target

set_option genInjectivity false in
/-- Occurrence-projection, entry-count, and stage-maximum readback laws for `Request`. -/
structure RequestEntryLaws
    {prepared : ExteriorProgram.AllSurfacePreparation regular domains differential}
    {target areaTarget : Coordinate} {floor : Nat}
    {budgets : RequestBudgets prepared target areaTarget}
    (schedule : RequestEntries budgets floor) : Prop where
  /-- The request entries project to exactly the original occurrence list. -/
  occurrences_eq : schedule.entries.map Entry.occurrence = prepared.occurrences
  /-- The number of actual request entries equals the cached occurrence count. -/
  count_entries : schedule.entries.length = budgets.count
  /-- The model stage is exactly the retained entry maximum. -/
  index_eq : schedule.index = Entry.maximum schedule.entries
  /-- The reading stage is exactly the retained entry reading maximum. -/
  readingIndex_eq : schedule.readingIndex = Entry.readingMaximum schedule.entries

set_option genInjectivity false in
/-- The complete count-paid source/cap request on the original exterior occurrence bank.

One common allowance pays total, area and retained period obligations before model and reading stages are selected. -/
structure Request (prepared : ExteriorProgram.AllSurfacePreparation regular domains differential)
    (target areaTarget : Coordinate) (floor : Nat) where
  /-- Count-paid occurrence slope, side-area budget, period plans, and common local allowance. -/
  budgets : RequestBudgets prepared target areaTarget
  /-- Ordered occurrence request entries and common model and reading stages. -/
  schedule : RequestEntries budgets floor
  /-- Budget, allowance, positivity, and payment laws for this request. -/
  budgetLaws : RequestBudgetLaws budgets
  /-- Occurrence-projection, count, and stage-maximum laws for this request. -/
  entryLaws : RequestEntryLaws schedule

constructive_injectivity Request

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Request

variable {prepared :
  ExteriorProgram.AllSurfacePreparation
  regular domains differential} {target areaTarget : Coordinate}
  {floor : Nat}

/-- The cached actual exterior occurrence count. -/
abbrev count (request : Request prepared target areaTarget floor) : Nat :=
  request.budgets.count

/-- The count cache is exactly the original preparation's occurrence-list length. -/
theorem count_eq (request : Request prepared target areaTarget floor) :
    request.count = prepared.occurrences.length :=
  request.budgetLaws.count_eq

/-- The cached common source bound across all original exterior occurrences. -/
abbrev slope (request : Request prepared target areaTarget floor) : Coordinate :=
  request.budgets.slope

/-- The slope cache is exactly the maximum of the original occurrence source bounds. -/
theorem slope_eq (request : Request prepared target areaTarget floor) :
    request.slope = sourceMaximum prepared.occurrences :=
  request.budgetLaws.slope_eq

/-- The retained full-side area budget on this exact occurrence count and source bound. -/
abbrev budget (request : Request prepared target areaTarget floor) :
    SideAreaBudget request.slope request.count areaTarget :=
  request.budgets.budget

/-- The cached period plans on the original exterior components. -/
abbrev periods (request : Request prepared target areaTarget floor) :
    ComponentPeriodPlans target prepared.components :=
  request.budgets.periods

/-- The cached minimum local allowance required by the original period plans. -/
abbrev periodLocal (request : Request prepared target areaTarget floor) : Coordinate :=
  request.budgets.periodLocal

/-- The local period allowance is exactly the retained plans' minimum. -/
theorem periodLocal_eq (request : Request prepared target areaTarget floor) :
    request.periodLocal = request.periods.localMinimum :=
  request.budgetLaws.periodLocal_eq

/-- The cached minimum coefficient allowance required by the original period plans. -/
abbrev periodCoefficient (request : Request prepared target areaTarget floor) : Coordinate :=
  request.budgets.periodCoefficient

/-- The coefficient allowance is exactly the retained plans' minimum. -/
theorem periodCoefficient_eq (request : Request prepared target areaTarget floor) :
    request.periodCoefficient = request.periods.coefficientMinimum :=
  request.budgetLaws.periodCoefficient_eq

/-- The cached positive allowance simultaneously paying original count, area and period obligations. -/
abbrev localTarget (request : Request prepared target areaTarget floor) : Coordinate :=
  request.budgets.localTarget

/-- The allowance is exactly the minimum of the count-paid total, side-area, local-period and coefficient budgets. -/
theorem localTarget_eq (request : Request prepared target areaTarget floor) :
    request.localTarget =
      min (min (Aggregate.perTerm target request.count) request.budget.totalTarget)
        (min request.periodLocal request.periodCoefficient) :=
  request.budgetLaws.localTarget_eq

/-- The retained common local allowance is strictly positive. -/
theorem positive (request : Request prepared target areaTarget floor) :
    0 < request.localTarget :=
  request.budgetLaws.positive

/-- The actual occurrence count squared times the retained allowance is below the original total target. -/
theorem total_paid (request : Request prepared target areaTarget floor) :
    (request.count : Coordinate) * ((request.count : Coordinate) * request.localTarget) < target :=
  request.budgetLaws.total_paid

/-- The complete ordered request bank on the original surface occurrences. -/
abbrev entries (request : Request prepared target areaTarget floor) :
    List (Entry regular domains differential request.localTarget request.budget.areaTarget floor) :=
  request.schedule.entries

/-- The request entries project to exactly the original occurrence list. -/
theorem occurrences_eq (request : Request prepared target areaTarget floor) :
    request.entries.map Entry.occurrence = prepared.occurrences :=
  request.entryLaws.occurrences_eq

/-- The number of actual request entries equals the cached occurrence count. -/
theorem count_entries (request : Request prepared target areaTarget floor) :
    request.entries.length = request.count :=
  request.entryLaws.count_entries

/-- The cached common model stage for all original occurrence requests. -/
abbrev index (request : Request prepared target areaTarget floor) : Nat :=
  request.schedule.index

/-- The model stage is exactly the retained entry maximum. -/
theorem index_eq (request : Request prepared target areaTarget floor) :
    request.index = Entry.maximum request.entries :=
  request.entryLaws.index_eq

/-- The cached common reading stage for all original occurrence requests. -/
abbrev readingIndex (request : Request prepared target areaTarget floor) : Nat :=
  request.schedule.readingIndex

/-- The reading stage is exactly the retained entry reading maximum. -/
theorem readingIndex_eq (request : Request prepared target areaTarget floor) :
    request.readingIndex = Entry.readingMaximum request.entries :=
  request.entryLaws.readingIndex_eq

/-- Allocate one positive count-paid allowance across the original occurrence and period obligations, then cache all
requests and common stages. -/
@[expose] def build (prepared : ExteriorProgram.AllSurfacePreparation regular domains differential) (target areaTarget :
  Coordinate)
    (positive : 0 < target) (areaPositive : 0 < areaTarget) (floor : Nat) :
      Request prepared target
      areaTarget floor := by
  let count := prepared.occurrences.length
  let slope := AllSurfacePreparation.sourceMaximum
    prepared.occurrences
  let budget := SideAreaBudget.build slope
    (AllSurfacePreparation.sourceMaximum_nonnegative
    _) count areaTarget areaPositive
  let periods := ComponentPeriodPlans.build target positive prepared.components
  let periodLocal := periods.localMinimum
  let periodCoefficient := periods.coefficientMinimum
  let localTarget := min (min (Aggregate.perTerm target count) budget.totalTarget) (min periodLocal periodCoefficient)
  have localPositive : 0 < localTarget := Fraction.Order.Basic.lt_min (Fraction.Order.Basic.lt_min
    (Aggregate.perTerm_positive positive _) budget.total_positive)
    (Fraction.Order.Basic.lt_min periods.local_positive periods.coefficient_positive)
  let entries := prepared.occurrences.map (fun occurrence =>
    Entry.build occurrence
    localTarget budget.areaTarget localPositive budget.area_positive floor)
  have occurrencesEq : entries.map
    Entry.occurrence =
    prepared.occurrences := by
    change (prepared.occurrences.map _).map _ = _
    rw [Map.map_map]
    change prepared.occurrences.map (fun item => item) = prepared.occurrences
    induction prepared.occurrences with
    | nil => rfl
    | cons head tail ih => exact congrArg (List.cons head) ih
  have paid : (count : Coordinate) * ((count : Coordinate) * localTarget) <
    target :=
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct ((Fraction.Order.Basic.min_le_left _ _).trans
        (Fraction.Order.Basic.min_le_left _ _))
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)))
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count))).trans_lt (Aggregate.count_mul_perTerm_lt positive
        count)
  exact ⟨⟨count, slope, budget, periods, periodLocal, periodCoefficient, localTarget⟩,
    ⟨entries, Entry.maximum entries, Entry.readingMaximum entries⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, localPositive, paid⟩,
    ⟨occurrencesEq, Map.length_map .., rfl, rfl⟩⟩

/-- The retained local allowance pays the original side-area total-error obligation. -/
theorem local_le (request :
  Request prepared target
  areaTarget floor) : request.localTarget ≤ request.budget.totalTarget := by
  rw [request.localTarget_eq]
  exact (Fraction.Order.Basic.min_le_left _ _).trans (Fraction.Order.Basic.min_le_right _ _)

/-- The retained local allowance pays every original component period's local obligation. -/
theorem local_period_le (request :
  Request prepared target
  areaTarget floor) : request.localTarget ≤ request.periods.localMinimum := by
  rw [request.localTarget_eq, ← request.periodLocal_eq]
  exact (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)

/-- The retained local allowance pays every original component period's coefficient obligation. -/
theorem coefficient_period_le (request :
  Request prepared target
  areaTarget floor) : request.localTarget ≤ request.periods.coefficientMinimum := by
  rw [request.localTarget_eq, ← request.periodCoefficient_eq]
  exact (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)

/-- Every actual member occurrence satisfies the request's cached common source bound. -/
theorem entry_bound (request :
  Request prepared target
  areaTarget floor) (entry :
  Entry regular domains
  differential request.localTarget request.budget.areaTarget floor)
    (member : entry ∈ request.entries) : entry.occurrence.cap.sourceBound ≤ request.slope := by
  exact (AllSurfacePreparation.sourceBound_le _ _
    (request.occurrences_eq ▸ Map.mem_map.mpr ⟨entry, member, rfl⟩)).trans_eq request.slope_eq.symm

/-- The retained request occurrences read exactly the complete original exterior boundary edges in order. -/
theorem indexed_eq (request :
  Request prepared target
  areaTarget floor) :
    request.entries.map (fun entry => entry.occurrence.placement.indexed) = lifted.exteriorBoundaries.flatten := by
  have equal := congrArg (List.map (fun occurrence => occurrence.placement.indexed)) request.occurrences_eq
  simp only [Map.map_map, Function.comp_def, -eq_self, -iff_self] at equal
  exact equal.trans prepared.indexed_eq

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Request

variable {localTarget localArea : Coordinate} {floor index depth
  readingIndex : Nat} {box : Geometry.Rational.Box}
  {sample : Primitives.Sample cap differential index box}
  {shared : FacePrimitiveBank differential index
    domains}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

set_option genInjectivity false in
/-- One original exterior occurrence evaluated on the shared cap and face banks.

The actual shared face increment retains separate comparisons to the cached source and cap totals. -/
structure SampledEntry (sample : Primitives.Sample cap differential index box)
    (shared : FacePrimitiveBank differential index domains) (depth readingIndex : Nat)
    (localTarget localArea : Coordinate) (floor : Nat) where
  /-- The exact original exterior request consumed by this numerical entry. -/ entry :
    Entry regular domains
    differential localTarget localArea floor
  /-- The actual retained cap comparison at the supplied common depth and reading stage. -/ evaluated :
    CapRequest.Evaluation entry.request sample depth readingIndex
  /-- The cached shared face-bank increment at this exact original occurrence placement. -/ increment :
    InverseRootPolynomial.Gaussian
  /-- The increment cache equals the original shared bank's exact edge increment. -/ increment_eq : increment =
    shared.edgeIncrement entry.occurrence.placement.location
  /-- The actual face increment and retained source total satisfy the prescribed local source allowance. -/ source_close
    : Basic.normSq (increment - evaluated.left.total) < (localTarget / 4) / 4
  /-- The actual face increment and retained cap total satisfy the original local target. -/ integral_close :
    Basic.normSq (increment - evaluated.right.total) < localTarget

constructive_injectivity SampledEntry

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.SampledEntry

/-- Consume the supplied retained cap evaluation and its exact shared face reference. Chart acquisition and ordinary
acquisition use this same path. -/
@[expose] def ofEvaluation (entry :
  Entry regular domains
  differential localTarget localArea floor)
    (evaluated : CapRequest.Evaluation entry.request sample depth readingIndex)
    (later : entry.request.budget.grid.index ≤ index) :
    SampledEntry (regular :=
      regular) sample shared depth readingIndex localTarget localArea floor :=
  ⟨entry, evaluated, shared.edgeIncrement entry.occurrence.placement.location, rfl,
    evaluated.corner_source_error entry.occurrence.aligned later shared,
    evaluated.corner_error entry.occurrence.aligned later shared⟩

/-- Evaluate the original occurrence request and retain its exact shared face increment at the supplied paid stages. -/
@[expose] def build (entry :
  Entry regular domains
  differential localTarget localArea floor)
    (later : entry.request.index ≤ index) (readingLater : entry.request.readingIndex ≤ readingIndex) :
    SampledEntry (regular :=
      regular) sample shared depth readingIndex localTarget localArea floor :=
  ofEvaluation
    entry (entry.request.evaluate sample depth readingIndex later readingLater) ((Data.Nat.Order.le_max_right _ _).trans
    later)

/-- Read the actual original source and cap paths already retained by this evaluated occurrence. -/
@[expose] def pair (value :
  SampledEntry (regular :=
  regular) sample shared depth readingIndex localTarget localArea floor) : List InverseRootPolynomial.Gaussian × List
  Gaussian :=
  (value.evaluated.sourcePath,
    value.evaluated.capPath)

/-- Concatenate the actual retained source summaries, preserving all original path totals and area cross terms. -/
@[expose] def leftSummary : (values : List
  (SampledEntry (regular :=
  regular) sample shared depth readingIndex localTarget localArea floor)) →
    Summary (((values.map
      pair).map
      Prod.fst).flatten)
  | [] => Summary.build []
  | head :: tail => head.evaluated.left.append
    (leftSummary
    tail)

/-- Concatenate the actual retained cap summaries, preserving all original path totals and area cross terms. -/
@[expose] def rightSummary : (values : List
  (SampledEntry (regular :=
  regular) sample shared depth readingIndex localTarget localArea floor)) →
    Summary (((values.map
      pair).map
      Prod.snd).flatten)
  | [] => Summary.build []
  | head :: tail => head.evaluated.right.append
    (rightSummary
    tail)

/-- The actual shared face increment satisfies the original source-slope magnitude bound when the local target is at
most one. -/
theorem increment_bound (value :
  SampledEntry (regular :=
  regular) sample shared depth readingIndex localTarget localArea floor)
    {slope : Coordinate} (sourceLe : value.entry.occurrence.cap.sourceBound ≤ slope) (small :
      localTarget ≤ 1) :
    Basic.normSq value.increment ≤ 2 * (slope + 1) := by
  have positive := value.entry.request.positive.le
  have quarterNonnegative := Fraction.Order.Field.div_nonneg_direct positive (by
      decide : (0 : Coordinate) ≤ 4)
  have error := value.source_close.le.trans ((Fraction.Order.Field.divide_le_self quarterNonnegative (by decide)).trans
    ((Fraction.Order.Field.divide_le_self positive (by decide)).trans small))
  have estimate := Bounds.normSq_add_le_two value.evaluated.left.total
    (value.increment - value.evaluated.left.total)
  rw [show value.evaluated.left.total + (value.increment - value.evaluated.left.total) =
    value.increment by ring1] at estimate
  exact estimate.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (add_le_add (value.evaluated.source_bounded.trans sourceLe) error) (by decide))

/-- The actual retained source/cap paths satisfy their local area and total-error bounds and common source-slope
magnitude bounds. -/
theorem pair_bounds (value :
  SampledEntry (regular :=
  regular) sample shared depth readingIndex localTarget localArea floor)
    {slope : Coordinate} (slopeNonnegative : 0 ≤ slope) (sourceLe :
      value.entry.occurrence.cap.sourceBound ≤ slope)
    (small : localTarget ≤ 1) :
    Basic.normSq (IncrementArea.pathArea value.pair.1 - IncrementArea.pathArea value.pair.2)
      ≤ localArea ∧
    Basic.normSq (Sum.Basic.gaussianSum value.pair.1 -
      Sum.Basic.gaussianSum value.pair.2) ≤ localTarget ∧
    Basic.normSq (Sum.Basic.gaussianSum value.pair.1) ≤ 2 * (slope +
      1) ∧ Basic.normSq (Sum.Basic.gaussianSum value.pair.2) ≤ 2 *
      (slope + 1) := by
  dsimp only
    [pair]
  rw [← value.evaluated.left.area_eq, ← value.evaluated.right.area_eq,
    ← value.evaluated.left.total_eq, ← value.evaluated.right.total_eq]
  have sourceBound := value.evaluated.source_bounded.trans sourceLe
  have totalBound := value.evaluated.total_close.le.trans (Fraction.Order.Field.divide_le_self
    value.entry.request.positive.le (by decide))
  have expanded : slope ≤ 2 * (slope + 1) :=
    (le_add_of_nonneg_right (show (0 : Coordinate) ≤ 1 by decide)).trans
      ((le_add_of_nonneg_right (add_nonneg slopeNonnegative (show (0 : Coordinate) ≤ 1 by
        decide))).trans_eq (by ring1))
  refine ⟨value.evaluated.area_close.le, totalBound, sourceBound.trans expanded, ?_⟩
  have estimate := Bounds.normSq_add_le_two value.evaluated.left.total
    (-(value.evaluated.left.total - value.evaluated.right.total))
  rw [show value.evaluated.left.total + -(value.evaluated.left.total - value.evaluated.right.total) =
    value.evaluated.right.total by ring1, Basic.normSq_neg] at estimate
  exact estimate.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (add_le_add sourceBound (totalBound.trans small)) (by decide))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.SampledEntry

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

set_option genInjectivity false in
/-- The complete evaluated exterior occurrence bank retaining its exact original request ordering. -/
structure Samples (entries : List
  (Entry regular domains
  differential localTarget localArea floor))
    (sample : Primitives.Sample cap differential index box) (shared : FacePrimitiveBank differential index
      domains)
    (depth readingIndex : Nat) where
  /-- The cached actual occurrence evaluations on the shared cap and face samples. -/ values : List
    (SampledEntry (regular :=
    regular) sample shared depth readingIndex localTarget localArea floor)
  /-- The evaluated occurrence bank projects to exactly the original request list. -/ entries_eq : values.map
    SampledEntry.entry =
    entries

constructive_injectivity Samples

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Samples

/-- Evaluate every original occurrence request in order on the same retained cap and face samples. -/
@[expose] def build : (entries : List
  (Entry regular domains
  differential localTarget localArea floor)) →
    Entry.maximum entries ≤
      index →
      Entry.readingMaximum
      entries ≤ readingIndex →
      Samples entries sample
      shared depth readingIndex
  | [], _, _ => ⟨[], rfl⟩
  | head :: tail, later, readingLater =>
      let value :=
        SampledEntry.build head
        ((Data.Nat.Order.le_max_left _ _).trans later) ((Data.Nat.Order.le_max_left _ _).trans readingLater)
      let rest :=
        build
        tail ((Data.Nat.Order.le_max_right _ _).trans later) ((Data.Nat.Order.le_max_right _ _).trans readingLater)
      ⟨value :: rest.values, congrArg (List.cons head) rest.entries_eq⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation.Samples

end
