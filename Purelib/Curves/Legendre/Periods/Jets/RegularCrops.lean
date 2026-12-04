module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.ParentOccurrence.RegularCrops
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Crop.Models
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Occurrence
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Regular
public import Purelib.Data.List.DependentProduct
public import Purelib.Riemann.Meshes.LiftedPuncturedGrid.Refinement.CoveredRoutes
import Purelib.Riemann.Readings.PreparedControlledPrimitiveRequests
import Purelib.Riemann.Integration.PreparedDyadicRefinements

/-! # All physical source crops on the retained regular grid fragments

The original comparison producer runs once on the supplied request and
classification spines. Every literal parent and interval occurrence then
retains its actual physical crop and same-face replacement. Parent origins
are supplied as existing ParentOccurrence values; no root thread, source
preparation, midpoint location or classification is reconstructed.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Riemann.Integration.PreparedDyadicRefinements (AllParentsProper)
open Purelib.Riemann.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Riemann.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Riemann.Readings.UniformPreparedRequests (RequestedParents)
open Purelib.Riemann.Readings.PreparedControlledPrimitiveRequests (ControlledParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

namespace ParentOccurrence

variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable (occurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) parent)

include occurrence in
/-- The exact selected physical parent has the strict parameter width of its original paid mesh edge. -/
theorem proper : parent.edge.left.parameter < parent.edge.request.endpoint.parameter := by
  have actual := occurrence.selected.parents.covered.parent_proper
    (List.getElem_mem occurrence.child.isLt)
  exact Eq.mpr (congrArg (fun selected : CenteredEdge (Fibre.frameCurve frame) basis =>
    selected.edge.left.parameter < selected.edge.request.endpoint.parameter) occurrence.parent_eq) actual

end ParentOccurrence

/-- A retained original physical occurrence at each literal parent derives all strict request widths. -/
theorem occurrences_proper : (parents : List (CenteredEdge (Fibre.frameCurve frame) basis)) →
    DependentProduct parents (fun index =>
      ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
        (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt)) → AllParentsProper parents
  | [], _ => trivial
  | _ :: remaining, occurrences =>
      ⟨occurrences.1.proper, occurrences_proper remaining occurrences.2⟩

variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : RootIsolation.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable (located : LocatedPrimitiveSplits axes splits)
variable (classified : LocatedPrimitiveSplits.Classifications faces located)
variable (regular : LocatedPrimitiveSplits.RegularLocations located faces classified)
variable {localCount : Nat} {target : Rational} (requests : RequestedParents localCount target parents)
variable (occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt)))
variable (domains : FaceDomainBank frames faces.regulars)

/-- Restricted source models at every literal parent and partition interval.

The given source product is read at its original bounded parent index. Each
interval receives the six differential restrictions and the independently
restricted primitive row, in the order of the given split.
-/
@[expose] def CropModels
    (covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents count parents)
    (prepared : PreparedParents covered floor targets) (row : Row) : Type _ :=
  DependentProduct parents (fun index =>
    DependentProduct (splits.partitionAt index).intervals (fun position =>
      let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
      PreparedParent.CroppedModels (prepared.entry index) row interval.lower interval.upper))

namespace CropModels

/-- Restrict the actual retained source models once for every ordered crop occurrence. -/
def build
    (covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents count parents)
    (prepared : PreparedParents covered floor targets) (row : Row) :
    CropModels (splits := splits) covered prepared row :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
      PreparedParent.CroppedModels.build (prepared.entry index) row interval.lower interval.upper))

/-- Read the restricted models at the given original parent and interval occurrences. -/
@[expose] def entry
    {covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents count parents}
    {prepared : PreparedParents covered floor targets} {row : Row}
    (models : CropModels (splits := splits) covered prepared row) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
    PreparedParent.CroppedModels (prepared.entry index) row interval.lower interval.upper :=
  DependentProduct.get (splits.partitionAt index).intervals (DependentProduct.get parents models index) position

/-- The original row primitive pays the restricted model error on each actual fragment.

Both endpoint bounds come from that fragment's retained partition. The
estimate uses the source preparation and restriction at the same two
occurrence indices; it does not cancel cross-face primitive jumps.
-/
theorem primitive_error_le
    {covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents count parents}
    {prepared : PreparedParents covered floor targets} {row : Row}
    (located : LocatedPrimitiveSplits axes splits)
    (models : CropModels (splits := splits) covered prepared row) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
    Norm.Basic.normSq
      ((row.spatial (prepared.entry index).preparation.cell.request.models).eval
          ((prepared.entry index).preparation.cell.models.coordinate.point interval.upper) -
        (row.spatial (prepared.entry index).preparation.cell.request.models).eval
          ((prepared.entry index).preparation.cell.models.coordinate.point interval.lower) -
        (models.entry index position).relation.integralSample) ≤
      2 * (prepared.entry index).preparation.cell.primitives.bound * (interval.upper - interval.lower) ^ 2 :=
  (models.entry index position).primitive_error_le
    ((located.fragmentsAt index).fragmentAt position).lower_inside
    ((located.fragmentsAt index).fragmentAt position).upper_inside

end CropModels

/-- The existing nested product retains one physical crop at every actual parent and interval slot.

Each lower request is read from the SAME original comparison cache using
its stored regular-classification equality. The complete Point/entry
values are forwarded unchanged into the physical crop producer.
-/
@[expose] def FragmentCrops
    (compared : LocatedPrimitiveSplits.Comparisons domains located requests classified) : Type _ :=
  DependentProduct parents (fun index =>
    DependentProduct (splits.partitionAt index).intervals (fun position =>
      ParentOccurrence.CroppedLeaf (DependentProduct.get parents occurrences index)
        (PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
          (located.classificationsAt faces classified index)
          (located.comparisonsAt requests classified compared index) position
          (DependentProduct.get (splits.partitionAt index).intervals
            (DependentProduct.get parents regular index) position).val
          (DependentProduct.get (splits.partitionAt index).intervals
            (DependentProduct.get parents regular index) position).property)))

namespace FragmentCrops

/-- Consume the stored comparisons and actual physical origins once in original nested occurrence order. -/
def ofComparisons (compared : LocatedPrimitiveSplits.Comparisons domains located requests classified) :
    FragmentCrops located classified regular requests occurrences domains compared :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      ParentOccurrence.CroppedLeaf.build (DependentProduct.get parents occurrences index)
        (PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
          (located.classificationsAt faces classified index)
          (located.comparisonsAt requests classified compared index) position
          (DependentProduct.get (splits.partitionAt index).intervals
            (DependentProduct.get parents regular index) position).val
          (DependentProduct.get (splits.partitionAt index).intervals
            (DependentProduct.get parents regular index) position).property)))

end FragmentCrops

/-- The one original comparison bank and the actual ordered crop/replacement cache built from it. -/
@[expose] def RegularCrops : Type _ :=
  Σ compared : {value : LocatedPrimitiveSplits.Comparisons domains located requests classified //
    value = LocatedPrimitiveSplits.compare domains located requests classified},
    {crops : FragmentCrops located classified regular requests occurrences domains compared.val //
      crops = FragmentCrops.ofComparisons located classified regular requests occurrences domains compared.val}

namespace RegularCrops

/-- Run the original comparison bank once, then attach the same actual source thread at every retained fragment. -/
def build : RegularCrops located classified regular requests occurrences domains :=
  let compared := LocatedPrimitiveSplits.compare domains located requests classified
  let crops := FragmentCrops.ofComparisons located classified regular requests occurrences domains compared
  ⟨⟨compared, rfl⟩, ⟨crops, rfl⟩⟩

variable {located classified regular requests occurrences domains}
variable (retained : RegularCrops located classified regular requests occurrences domains)

/-- Read the entire original once-built comparison bank on the supplied request and classified-cell spines. -/
@[expose] def compared : LocatedPrimitiveSplits.Comparisons domains located requests classified := retained.1.val

/-- The original comparison bank is retained with its whole actual factory. -/
theorem compared_eq : retained.compared = LocatedPrimitiveSplits.compare domains located requests classified :=
  retained.1.property

/-- Read the complete nested physical crop cache; neither comparison nor physical origin is executed again. -/
@[expose] def crops : FragmentCrops located classified regular requests occurrences domains retained.compared :=
  retained.2.val

/-- The complete nested crop product is the original fold on the SAME retained comparison bank. -/
theorem crops_eq : retained.crops =
    FragmentCrops.ofComparisons located classified regular requests occurrences domains retained.compared :=
  retained.2.property

/-- The exact type of one retained original crop at the same parent and interval indices. -/
abbrev Leaf (index : Fin parents.length) (position : Fin (splits.partitionAt index).intervals.length) : Type _ :=
    ParentOccurrence.CroppedLeaf (DependentProduct.get parents occurrences index)
      (PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
        (located.classificationsAt faces classified index)
        (located.comparisonsAt requests classified retained.compared index) position
        (DependentProduct.get (splits.partitionAt index).intervals
          (DependentProduct.get parents regular index) position).val
        (DependentProduct.get (splits.partitionAt index).intervals
          (DependentProduct.get parents regular index) position).property)

/-- Read the actual crop and replacement at the two literal retained occurrence indices. -/
@[expose] def leaf (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) : retained.Leaf index position :=
  DependentProduct.get (splits.partitionAt index).intervals
    (DependentProduct.get parents retained.crops index) position

/-- Every literal source fragment reaches its upper endpoint on the actual same retained regular-face sheet. -/
theorem sheet_eq (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    (PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
      (located.classificationsAt faces classified index)
      (located.comparisonsAt requests classified retained.compared index) position
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).val
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).property).compared.acquired.entry.sheet =
      (retained.leaf index position).upper.acquired.entry.sheet :=
  (retained.leaf index position).sheet_eq

section Route

variable {routeBase : Riemann.Meshes.FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable (originalRoute : Riemann.Meshes.LiftedPuncturedGrid routeBase)
variable (covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents
  localCount parents)
variable {routePoint : LiftedPoint 2}
variable (routeChain : Riemann.Integration.PreparedDirectDyadicRefinements.CenteredPathChain parents
  (start := routePoint) (finish := routePoint))
variable (inside : ∀ parent ∈ parents,
  (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 0) ∧
    (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 1))
variable (route : Riemann.Meshes.LiftedPuncturedGrid.CoveredRoute originalRoute covered routeChain inside)
variable (occurrences) (routeTarget : Rational) (positive : 0 < routeTarget)

/-- Original requests, shared domains and physical crops on one GIVEN abstract covered route.

The retained route supplies the same fine grid, frames, fragment locations
and classifications. Only the original request/domain/comparison/crop
pipeline runs; no route, physical source or root Owner is reconstructed.
-/
@[expose] def OnRoute : Type _ :=
  let fine := route.2.2.2.2.1
  let located := route.2.2.2.2.2.2.2.1
  let classified := route.2.2.2.2.2.2.2.2.1
  let regular := route.2.2.2.2.2.2.2.2.2.1
  (requests : {value : RequestedParents localCount routeTarget parents //
    value = RequestedParents.acquire covered routeTarget positive
      (occurrences_proper parents occurrences)}) ×
  (domains : {value : FaceDomainBank fine.val.frames fine.val.fineBase.faces.regulars //
    value = FaceDomainBank.build fine.val.frames fine.val.fineBase.faces.regulars}) ×
  RegularCrops (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (parents := parents) (localCount := localCount)
    (bank := fine.val.fineBase.bank.toBranchCellBank) (faces := fine.val.fineBase.faces)
    (frames := fine.val.frames) (axes := route.2.2.2.2.2.1.val) (splits := route.2.2.2.2.2.2.1.val)
    located.val classified.val regular.val requests.val occurrences domains.val

/-- Build the original request/domain/crop payload once on the SAME abstract route and actual physical origins. -/
def onRoute : OnRoute (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (parents := parents) (localCount := localCount)
    (originalRoute := originalRoute) (covered := covered) (routeChain := routeChain) (inside := inside)
    (route := route) (occurrences := occurrences) (routeTarget := routeTarget) (positive := positive) :=
  let fine := route.2.2.2.2.1
  let located := route.2.2.2.2.2.2.2.1
  let classified := route.2.2.2.2.2.2.2.2.1
  let regular := route.2.2.2.2.2.2.2.2.2.1
  let requests : {value : RequestedParents localCount routeTarget parents //
      value = RequestedParents.acquire covered routeTarget positive (occurrences_proper parents occurrences)} :=
    ⟨RequestedParents.acquire covered routeTarget positive (occurrences_proper parents occurrences), rfl⟩
  let domains : {value : FaceDomainBank fine.val.frames fine.val.fineBase.faces.regulars //
      value = FaceDomainBank.build fine.val.frames fine.val.fineBase.faces.regulars} :=
    ⟨FaceDomainBank.build fine.val.frames fine.val.fineBase.faces.regulars, rfl⟩
  let attached := RegularCrops.build (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (parents := parents) (localCount := localCount)
    (target := routeTarget) (bank := fine.val.fineBase.bank.toBranchCellBank) (faces := fine.val.fineBase.faces)
    (frames := fine.val.frames) (axes := route.2.2.2.2.2.1.val) (splits := route.2.2.2.2.2.2.1.val)
    located.val classified.val regular.val requests.val occurrences domains.val
  ⟨requests, domains, attached⟩

/-- Controlled requests and physical crops on the given covered route.

The independent coefficient target and index floor are paid before the
face comparisons and crops are built. Each crop uses the retained controlled
request on its original physical parent.
-/
@[expose] def ControlledOnRoute (coefficientTarget : Rational) (coefficientPositive : 0 < coefficientTarget)
    (minimum : Nat) : Type _ :=
  let fine := route.2.2.2.2.1
  let located := route.2.2.2.2.2.2.2.1
  let classified := route.2.2.2.2.2.2.2.2.1
  let regular := route.2.2.2.2.2.2.2.2.2.1
  (requests : {value : ControlledParents parents localCount routeTarget coefficientTarget minimum //
    value = ControlledParents.acquire covered routeTarget coefficientTarget positive coefficientPositive
      (occurrences_proper parents occurrences) minimum}) ×
  (domains : {value : FaceDomainBank fine.val.frames fine.val.fineBase.faces.regulars //
    value = FaceDomainBank.build fine.val.frames fine.val.fineBase.faces.regulars}) ×
  RegularCrops (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (parents := parents) (localCount := localCount)
    (bank := fine.val.fineBase.bank.toBranchCellBank) (faces := fine.val.fineBase.faces)
    (frames := fine.val.frames) (axes := route.2.2.2.2.2.1.val) (splits := route.2.2.2.2.2.2.1.val)
    located.val classified.val regular.val requests.val.requests occurrences domains.val

/-- Acquire the controlled request bank and its physical crops on the retained route. -/
def controlledOnRoute (coefficientTarget : Rational) (coefficientPositive : 0 < coefficientTarget)
    (minimum : Nat) : ControlledOnRoute (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (parents := parents)
    (localCount := localCount) (originalRoute := originalRoute) (covered := covered) (routeChain := routeChain)
    (inside := inside) (route := route) (occurrences := occurrences) (routeTarget := routeTarget)
    (positive := positive) coefficientTarget coefficientPositive minimum :=
  let fine := route.2.2.2.2.1
  let located := route.2.2.2.2.2.2.2.1
  let classified := route.2.2.2.2.2.2.2.2.1
  let regular := route.2.2.2.2.2.2.2.2.2.1
  let requests : {value : ControlledParents parents localCount routeTarget coefficientTarget minimum //
      value = ControlledParents.acquire covered routeTarget coefficientTarget positive coefficientPositive
        (occurrences_proper parents occurrences) minimum} :=
    ⟨ControlledParents.acquire covered routeTarget coefficientTarget positive coefficientPositive
      (occurrences_proper parents occurrences) minimum, rfl⟩
  let domains : {value : FaceDomainBank fine.val.frames fine.val.fineBase.faces.regulars //
      value = FaceDomainBank.build fine.val.frames fine.val.fineBase.faces.regulars} :=
    ⟨FaceDomainBank.build fine.val.frames fine.val.fineBase.faces.regulars, rfl⟩
  let attached := RegularCrops.build (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (parents := parents) (localCount := localCount)
    (target := routeTarget) (bank := fine.val.fineBase.bank.toBranchCellBank) (faces := fine.val.fineBase.faces)
    (frames := fine.val.frames) (axes := route.2.2.2.2.2.1.val) (splits := route.2.2.2.2.2.2.1.val)
    located.val classified.val regular.val requests.val.requests occurrences domains.val
  ⟨requests, domains, attached⟩

end Route

end RegularCrops

end PreparedParents.Trace.Physical.Spine.Sources

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
