module

import Purelib.Data.Subtype
import Purelib.Data.Sigma.Factories

public import
  Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Parents
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Routes
import Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains.Occurrence
import Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements.CenteredPathChain.Occurrence
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions.Endpoints
import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Roots.Coherent

/-! # Actual cross-parent and literal closing joins of the cached physical crops

The existing original occurrence readers supply every signed parent seam
and physical endpoint incidence. The given ParentBank supplies its SAME
first/last crops. Each actual comparison, Point/Entry/root join and native
anchor bridge is constructed once and retained; original source, query,
fragment and endpoint acquisition caches are forwarded unchanged.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open ParentOccurrence
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedDyadicRefinements (AllParentsProper)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Geometry.Rational (Box)

/-- The starting cell of a saved closed walk is its retained first fragment. -/
private theorem closedFirstCell {genus : Nat} {curve : HyperellipticCurve genus}
    {differential : Differential genus} {ambient : Box} {grid : ClearGrid curve.polynomial ambient}
    {axes : PrimitiveAxes grid} {parents : List (CenteredEdge curve differential)}
    {point : LiftedPoint 2} (chain : CenteredPathChain parents (start := point) (finish := point))
    {splits : PrimitiveSplits axes parents} (located : LocatedPrimitiveSplits axes splits)
    (parentIndex : Fin parents.length) (parentZero : parentIndex.val = 0)
    (position : Fin (splits.partitionAt parentIndex).intervals.length) (atFirst : position.val = 0)
    (actual : (first : {cell : ClearGrid.Cell curve.polynomial ambient //
        cell ∈ grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walk grid first.val.box.anchor first.val.box.anchor)
    (factory : Sum.inr actual = LocatedPrimitiveSplits.closedAnchorWalk chain located) :
    actual.1.val = ((located.fragmentsAt parentIndex).fragmentAt position).cell := by
  cases parents with
  | nil => exact Fin.elim0 parentIndex
  | cons parent remaining =>
      have same : parentIndex = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext parentZero
      subst parentIndex
      exact LocatedPrimitiveSplits.closedAnchorWalk_firstCell chain located position atFirst actual factory

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable (located : LocatedPrimitiveSplits axes splits)
variable (classified : LocatedPrimitiveSplits.Classifications faces located)
variable (regular : LocatedPrimitiveSplits.RegularLocations located faces classified)
variable {localCount : Nat} {target : Rational} (requests : RequestedParents localCount target parents)
variable (occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt)))
variable (domains : FaceDomainBank frames faces.regulars)

open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell (Contacts)
open Purelib.Roots.SquareRoot.Grid

variable {located classified regular requests occurrences domains}
variable (kept : RegularCrops located classified regular requests occurrences domains)

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

namespace Selected

variable {kept} {parentIndex : Fin parents.length}
variable (selected : Selected (kept := kept) (parentIndex := parentIndex))

/-- Read the whole original located fragment at the SAME retained crop occurrence. -/
@[expose] def fragment : PrimitiveFragmentCell axes (parents[parentIndex.val]'parentIndex.isLt)
    (splits.partitionAt parentIndex)
    ((splits.partitionAt parentIndex).intervals[selected.position.val]'selected.position.isLt) :=
  (located.fragmentsAt parentIndex).fragmentAt selected.position

/-- Read the actual regular-location payload already retained at this SAME crop occurrence. -/
@[expose] def location : Curves.Hyperelliptic.Meshes.PuncturedGridFaces.RegularLocation faces.regulars
  selected.fragment.cell :=
  (DependentProduct.get (splits.partitionAt parentIndex).intervals
    (DependentProduct.get parents regular parentIndex) selected.position).val

/-- Read the complete existing lower Point/face request on this exact retained parent and interval. -/
@[expose] def request : PrimitiveFragmentCell.RegularRequest domains (requests.get parentIndex)
    selected.fragment selected.location :=
  PrimitiveFragmentCells.regularAt (requests.get parentIndex) (located.fragmentsAt parentIndex)
    (located.classificationsAt faces classified parentIndex)
    (located.comparisonsAt requests classified kept.compared parentIndex) selected.position selected.location
    (DependentProduct.get (splits.partitionAt parentIndex).intervals
      (DependentProduct.get parents regular parentIndex) selected.position).property

end Selected

namespace First

variable {kept} {parentIndex : Fin parents.length} (retainedFirst : First (kept := kept) (parentIndex :=
  parentIndex))

/-- The actual retained source-endpoint crop has the literal original first interval index. -/
theorem position_zero : retainedFirst.selected.position.val = 0 :=
  (splits.partitionAt parentIndex).first_position retainedFirst.selected.position retainedFirst.lower_eq

/-- The selected first face is the starting cell of the given saved walk. -/
theorem closedWalk_firstCell {point : LiftedPoint 2}
    (chain : CenteredPathChain parents (start := point) (finish := point)) (parentZero : parentIndex.val = 0)
    (actual : (first : {cell : Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell (Fibre.frameCurve frame).polynomial
        (Cuts.Ambient (Fibre.frameCurve frame)) // cell ∈ bank.grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walk bank.grid first.val.box.anchor first.val.box.anchor)
    (factory : Sum.inr actual = LocatedPrimitiveSplits.closedAnchorWalk chain located) :
    retainedFirst.selected.location.face.cell = actual.1.val := by
  have original := closedFirstCell chain located parentIndex parentZero retainedFirst.selected.position
    retainedFirst.position_zero actual factory
  exact retainedFirst.selected.location.cell_eq.trans original.symm

end First

namespace Last

variable {kept} {parentIndex : Fin parents.length} (retainedLast : Last (kept := kept) (parentIndex := parentIndex))

/-- The actual retained finishing crop has the literal original final interval index. -/
theorem position_last : retainedLast.selected.position.val + 1 = (splits.partitionAt parentIndex).intervals.length
  :=
  (splits.partitionAt parentIndex).last_position retainedLast.selected.position retainedLast.upper_eq

end Last

namespace ParentBank

variable {kept} (banked : ParentBank (kept := kept))

/-- Read the complete original first-crop cache at one retained parent, without running its selectors again. -/
@[expose] def first (index : Fin parents.length) : First kept index :=
  (DependentProduct.get parents banked.val index).1

/-- Read the complete original last-crop cache at one retained parent, without running its selectors again. -/
@[expose] def last (index : Fin parents.length) : Last kept index :=
  (DependentProduct.get parents banked.val index).2.1

/-- Read all original internal signed joins and native anchor bridges of that SAME parent. -/
@[expose] def internal (index : Fin parents.length) : Internal kept index :=
  (DependentProduct.get parents banked.val index).2.2

section Adjacent

variable (position : Fin (parents.length - 1))
variable {sourceName finishName : Named} {start finish : LiftedPoint 2}

/-- The original centered-chain occurrence law derives the actual two fragment endpoint coordinates. -/
theorem adjacent_point (geometry : CenteredPathChain parents (start := start) (finish := finish)) :
    ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
      (Nat.sub_le _ _)) : Fin parents.length))).selected.fragment.last = ((banked.first (Fin.mk
      (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt)
        : Fin parents.length))).selected.fragment.first := by
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let rightIndex :=
    (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)
  let leftEnd := banked.last leftIndex
  let rightEnd := banked.first rightIndex
  let current := parents[(leftIndex).val]'(leftIndex).isLt
  let next := parents[(rightIndex).val]'(rightIndex).isLt
  have common := congrArg (fun point : LiftedPoint 2 => point.coordinate)
    (CenteredPathChain.adjacent_eq parents geometry leftIndex (rightIndex).isLt)
  have endpoints : current.edge.point 1 = next.edge.point 0 :=
    current.edge.point_one.trans (common.symm.trans next.edge.point_zero.symm)
  exact (leftEnd).selected.fragment.last_eq.trans ((congrArg current.edge.point (leftEnd).upper_eq).trans
    (endpoints.trans ((congrArg next.edge.point (rightEnd).lower_eq).symm.trans
      (rightEnd).selected.fragment.first_eq.symm)))

/-- Actual cached endpoint comparisons compose with the original adjacent root-chain occurrence witness. -/
def adjacentEquivalent (roots : RootChain parents sourceName finishName) :
    NamedEquivalent ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
      (Nat.sub_le _ _)) : Fin parents.length))).selected.leaf.upper.sample.certificate.value.name
      ((banked.first (Fin.mk (position.val + 1)
        (Nat.add_lt_of_lt_sub position.isLt)
          : Fin parents.length))).selected.request.sample.certificate.value.name :=
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let rightIndex :=
    (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)
  let leftEnd := banked.last leftIndex
  let rightEnd := banked.first rightIndex
  let current := parents[(leftIndex).val]'(leftIndex).isLt
  let next := parents[(rightIndex).val]'(rightIndex).isLt
  let lastNames := current.edge.rootName_eq (firstInside := (leftEnd).selected.fragment.upper_inside)
    (lastInside := of_decide_eq_true rfl) (leftEnd).upper_eq
  let firstNames := next.edge.rootName_eq (firstInside := (rightEnd).selected.fragment.lower_inside)
    (lastInside := next.edge.baseInside) (rightEnd).lower_eq
  let last := NamedEquivalent.transport lastNames rfl (leftEnd).selected.leaf.lastComparison
  let first := NamedEquivalent.transport firstNames rfl (rightEnd).selected.leaf.firstComparison
  last.symm.trans ((RootChain.adjacentEquivalent parents roots leftIndex (rightIndex).isLt).trans first)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- The actual adjacent comparison, whole Point/Entry/root join and retained native anchor bridge. -/
structure Adjacent (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName) where
  /-- The retained adjacent two-Point signed root comparison. -/
  compared : NamedEquivalent
    ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) :
      Fin parents.length))).selected.leaf.upper.sample.certificate.value.name
    ((banked.first (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) :
      Fin parents.length))).selected.request.sample.certificate.value.name
  /-- The retained comparison equals the original adjacent-root equivalence factory. -/
  compared_eq : compared = adjacentEquivalent (banked := banked) (position := position) (roots := roots)
  /-- The retained Point/Entry/root join across the adjacent parent seam. -/
  joined : CroppedLeaf.Joined (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets)
    (rightRetained := ((banked.first (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) :
      Fin parents.length))).selected.request)
    (left := ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) :
      Fin parents.length))).selected.leaf)
    (adjacent_point (banked := banked) (position := position) (geometry := geometry)) compared
  /-- The retained join equals the original `joinGiven` factory on the stored comparison. -/
  joined_eq : joined = CroppedLeaf.joinGiven (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets)
    (rightRetained := ((banked.first (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) :
      Fin parents.length))).selected.request)
    (left := ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) :
      Fin parents.length))).selected.leaf)
    (adjacent_point (banked := banked) (position := position) (geometry := geometry)) compared
  /-- The retained native anchor bridge built from the stored join. -/
  bridge : CroppedLeaf.Joined.AnchorBridge (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := joined)
  /-- The retained anchor bridge equals the original `anchorBridge` factory on the stored join. -/
  bridge_eq : bridge = CroppedLeaf.Joined.anchorBridge (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := joined)

end

/-- Construct one actual adjacent-parent seam and anchor bridge using only the retained original caches. -/
def adjacent (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName) : Adjacent (banked := banked) (position := position) (geometry
      := geometry) (roots := roots) :=
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let rightIndex :=
    (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)
  let leftEnd := banked.last leftIndex
  let rightEnd := banked.first rightIndex
  let compared := adjacentEquivalent (banked := banked) (position := position) (roots := roots)
  let joined := CroppedLeaf.joinGiven (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets)
    (rightRetained := (rightEnd).selected.request) (left := (leftEnd).selected.leaf)
    (adjacent_point (banked := banked) (position := position) (geometry := geometry)) compared
  let bridge := CroppedLeaf.Joined.anchorBridge (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := joined)
  ⟨compared, rfl, joined, rfl, bridge, rfl⟩

/-- The cached physical seam derives the SAME saved adjacent contact's actual lower-sheet transition.

The contact and walk stay given with their original whole producer identity.
Both per-parent lower sheets remain those acquired from the original source
thread; the left leaf's proved upper-sheet agreement is used internally.
-/
theorem adjacent_target_eq (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName) (step : Adjacent (banked := banked) (position := position)
      (geometry := geometry) (roots := roots))
    (edges : RootEdgeBank frames)
    (contact : Contacts ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
      (Nat.sub_le _ _)) : Fin parents.length))).selected.location.face.cell ((banked.first (Fin.mk
      (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length))).selected.location.face.cell
      ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
        (Nat.sub_le _ _)) : Fin parents.length))).selected.fragment.last)
    (walk : Walk bank.grid ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
      (Nat.sub_le _ _)) : Fin parents.length))).selected.location.face.cell.box.anchor
      ((banked.first (Fin.mk (position.val + 1)
        (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length))).selected.location.face.cell.box.anchor)
    (walkEq : walk = contact.anchorWalk ((banked.last (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
      (Nat.sub_le _ _)) : Fin parents.length))).selected.location.face.member
      ((banked.first (Fin.mk (position.val + 1)
        (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length))).selected.location.face.member) :
    EdgeBank.RootEdgeBank.target edges walk ((banked.last (Fin.mk position.val
      (Nat.lt_of_lt_of_le position.isLt
      (Nat.sub_le _ _)) : Fin parents.length))).selected.request.compared.acquired.entry.sheet =
      ((banked.first (Fin.mk (position.val + 1)
        (Nat.add_lt_of_lt_sub position.isLt)
          : Fin parents.length))).selected.request.compared.acquired.entry.sheet :=
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let leftEnd := banked.last leftIndex
  (congrArg (EdgeBank.RootEdgeBank.target edges walk) (leftEnd).selected.leaf.sheet_eq).trans
    (CroppedLeaf.Joined.target_eq (parameter := parameter) (frame := frame) (basis := basis) (count
      := count)
      (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := step.joined)
      (contact := contact) (walk := walk) (walkEq := walkEq) (edges := edges) (cached := step.bridge))

/-- One actual adjacent seam and native anchor bridge for every original consecutive parent occurrence. -/
@[expose] def AdjacentBank (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName) :=
  {value : DependentVector (fun position : Fin (parents.length - 1) => Adjacent (banked := banked) (position :=
    position) (geometry := geometry) (roots := roots)) //
    value = DependentVector.ofFn (fun position => adjacent (banked := banked) (position := position) (geometry :=
      geometry) (roots := roots))}

/-- Materialize all genuine parent seams in original order, retaining every computed relation and bridge once. -/
def adjacentBank (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName) : AdjacentBank (banked := banked) (geometry := geometry)
      (roots := roots) :=
  let value := DependentVector.ofFn (fun position => adjacent (banked := banked) (position := position) (geometry :=
    geometry) (roots := roots))
  ⟨value, rfl⟩

end Adjacent

section Closing

variable (firstIndex lastIndex : Fin parents.length)
variable (atFirst : firstIndex.val = 0) (atLast : lastIndex.val + 1 = parents.length)
variable {root : Named} {point : LiftedPoint 2}

local notation "lastEnd" => banked.last lastIndex
local notation "firstEnd" => banked.first firstIndex

include atFirst atLast in
/-- The original closed geometric chain derives the literal last-to-first fragment endpoint incidence. -/
theorem closing_point (geometry : CenteredPathChain parents (start := point) (finish := point)) :
    (lastEnd).selected.fragment.last = (firstEnd).selected.fragment.first := by
  let lastParent := parents[lastIndex.val]'lastIndex.isLt
  let firstParent := parents[firstIndex.val]'firstIndex.isLt
  have finish := congrArg (fun value : LiftedPoint 2 => value.coordinate)
    (CenteredPathChain.finishAt_eq parents geometry lastIndex atLast)
  have start := congrArg (fun value : LiftedPoint 2 => value.coordinate)
    (CenteredPathChain.startAt_eq parents geometry firstIndex atFirst)
  have endpoints : lastParent.edge.point 1 = firstParent.edge.point 0 :=
    lastParent.edge.point_one.trans (finish.trans (start.symm.trans firstParent.edge.point_zero.symm))
  exact (lastEnd).selected.fragment.last_eq.trans ((congrArg lastParent.edge.point (lastEnd).upper_eq).trans
    (endpoints.trans ((congrArg firstParent.edge.point (firstEnd).lower_eq).symm.trans
      (firstEnd).selected.fragment.first_eq.symm)))

/-- Actual final and first root-chain occurrence readers derive the closing two-Point signed comparison. -/
def closingEquivalent (roots : RootChain parents root root) :
    NamedEquivalent (lastEnd).selected.leaf.upper.sample.certificate.value.name
      (firstEnd).selected.request.sample.certificate.value.name :=
  let lastParent := parents[lastIndex.val]'lastIndex.isLt
  let firstParent := parents[firstIndex.val]'firstIndex.isLt
  let lastNames := lastParent.edge.rootName_eq (firstInside := (lastEnd).selected.fragment.upper_inside)
    (lastInside := of_decide_eq_true rfl) (lastEnd).upper_eq
  let firstNames := firstParent.edge.rootName_eq (firstInside := (firstEnd).selected.fragment.lower_inside)
    (lastInside := firstParent.edge.baseInside) (firstEnd).lower_eq
  let last := NamedEquivalent.transport lastNames rfl (lastEnd).selected.leaf.lastComparison
  let first := NamedEquivalent.transport firstNames rfl (firstEnd).selected.leaf.firstComparison
  last.symm.trans ((RootChain.terminalEquivalent parents roots lastIndex atLast).trans
    ((RootChain.startEquivalent parents roots firstIndex atFirst).trans first))

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- The literal closing comparison, whole Point/Entry/root join and actual native anchor bridge. -/
structure Closing (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) where
  /-- The retained closing two-Point signed root comparison. -/
  compared : NamedEquivalent (lastEnd).selected.leaf.upper.sample.certificate.value.name
    (firstEnd).selected.request.sample.certificate.value.name
  /-- The retained comparison equals the original closing-root equivalence factory. -/
  compared_eq : compared = closingEquivalent (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) (roots := roots)
  /-- The retained Point/Entry/root join across the closing seam. -/
  joined : CroppedLeaf.Joined (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets)
    (rightRetained := (firstEnd).selected.request) (left := (lastEnd).selected.leaf)
    (closing_point (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex) (atFirst := atFirst)
      (atLast := atLast) (geometry := geometry)) compared
  /-- The retained join equals the original `joinGiven` factory on the stored comparison. -/
  joined_eq : joined = CroppedLeaf.joinGiven (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets)
    (rightRetained := (firstEnd).selected.request) (left := (lastEnd).selected.leaf)
    (closing_point (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex) (atFirst := atFirst)
      (atLast := atLast) (geometry := geometry)) compared
  /-- The retained native anchor bridge built from the stored closing join. -/
  bridge : CroppedLeaf.Joined.AnchorBridge (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := joined)
  /-- The retained anchor bridge equals the original `anchorBridge` factory on the stored closing join. -/
  bridge_eq : bridge = CroppedLeaf.Joined.anchorBridge (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := joined)

end

/-- Construct the genuine closing join and bridge once, retaining both distinct endpoint roles even for a singleton.
-/
def close (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) : Closing (banked := banked) (firstIndex := firstIndex) (lastIndex :=
      lastIndex) (atFirst := atFirst) (atLast := atLast) (geometry := geometry) (roots := roots) :=
  let compared := closingEquivalent (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) (roots := roots)
  let joined := CroppedLeaf.joinGiven (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets)
    (rightRetained := (firstEnd).selected.request) (left := (lastEnd).selected.leaf)
    (closing_point (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex) (atFirst := atFirst)
      (atLast := atLast) (geometry := geometry)) compared
  let bridge := CroppedLeaf.Joined.anchorBridge (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := joined)
  ⟨compared, rfl, joined, rfl, bridge, rfl⟩

/-- The actual literal closing bridge derives the SAME saved closing contact's lower-sheet return.

Singleton parents retain their distinct last/first occurrence roles. The
comparison consumes the original terminal and incoming RootChain data;
neither an even-winding premise nor an identity of physical Owners is
supplied by the caller.
-/
theorem closing_target_eq (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root)
    (step : Closing (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex) (atFirst := atFirst)
      (atLast := atLast) (geometry := geometry) (roots := roots))
    (edges : RootEdgeBank frames)
    (contact : Contacts (lastEnd).selected.location.face.cell (firstEnd).selected.location.face.cell
      (lastEnd).selected.fragment.last)
    (walk : Walk bank.grid (lastEnd).selected.location.face.cell.box.anchor
      (firstEnd).selected.location.face.cell.box.anchor)
    (walkEq : walk = contact.anchorWalk (lastEnd).selected.location.face.member
      (firstEnd).selected.location.face.member) :
    EdgeBank.RootEdgeBank.target edges walk (lastEnd).selected.request.compared.acquired.entry.sheet =
      (firstEnd).selected.request.compared.acquired.entry.sheet :=
  (congrArg (EdgeBank.RootEdgeBank.target edges walk) (lastEnd).selected.leaf.sheet_eq).trans
    (CroppedLeaf.Joined.target_eq (parameter := parameter) (frame := frame) (basis := basis) (count
      := count)
      (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := step.joined)
      (contact := contact) (walk := walk) (walkEq := walkEq) (edges := edges) (cached := step.bridge))

end Closing

section Closed

variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain parents (start := point) (finish := point))
variable (roots : RootChain parents root root)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- Identity equalities for the retained crops, parent bank, geometric path chain and root chain. -/
structure ClosedJoinsLaws
    (crops : RegularCrops located classified regular requests occurrences domains)
    (retainedBank : ParentBank (kept := kept))
    (chain : CenteredPathChain parents (start := point) (finish := point))
    (rootChain : RootChain parents root root) : Prop where
  /-- The retained crop cache equals the original given crop bank. -/
  crops_eq : crops = kept
  /-- The retained parent bank equals the original given parent bank. -/
  retainedBank_eq : retainedBank = banked
  /-- The retained geometric chain equals the original given chain. -/
  chain_eq : chain = geometry
  /-- The retained root chain equals the original given root chain. -/
  rootChain_eq : rootChain = roots

/-- All actual original inputs, every adjacent-parent seam and the genuine closing or empty-root outcome.

The empty branch retains the original emptyEquivalent value and no Point.
A nonempty branch uses the literal zero and last parent indices, including
both roles of a singleton. Every source/face crop, internal transition and
closed geometric/root chain stays the same given data.
-/
structure ClosedJoins where
  /-- The retained physical crop cache on the original parent and interval occurrences. -/
  crops : RegularCrops located classified regular requests occurrences domains
  /-- The retained per-parent first, last and internal join bank. -/
  retainedBank : ParentBank (kept := kept)
  /-- The retained closed centered geometric path chain. -/
  chain : CenteredPathChain parents (start := point) (finish := point)
  /-- The retained closed signed root chain. -/
  rootChain : RootChain parents root root
  /-- The ordered bank of adjacent-parent seams and native anchor bridges. -/
  adjacent : AdjacentBank (banked := banked) (geometry := geometry) (roots := roots)
  /-- The literal closing join for a nonempty parent list, or the empty-root comparison when empty. -/
  closing : match same : parents with
    | [] =>
        {value : NamedEquivalent root root //
          value = RootChain.emptyEquivalent
            (Eq.mp (congrArg (fun children : List (CenteredEdge (Fibre.frameCurve frame) basis) =>
              RootChain children root root) same) roots)}
    | _parent :: remaining =>
        let lengths := congrArg List.length same
        Closing (banked := banked)
          (firstIndex := (⟨0, Eq.mpr (congrArg (fun length => 0 < length) lengths)
            (Nat.zero_lt_succ remaining.length)⟩ : Fin parents.length))
          (lastIndex := (⟨remaining.length,
            Eq.mpr (congrArg (fun length => remaining.length < length) lengths)
              (Nat.lt_succ_self remaining.length)⟩ : Fin parents.length))
          (atFirst := rfl) (atLast := lengths.symm) (geometry := geometry) (roots := roots)
  /-- Identity equalities certifying the stored crops, parent bank, geometric chain and root chain. -/
  laws : ClosedJoinsLaws (banked := banked) (geometry := geometry) (roots := roots)
    crops retainedBank chain rootChain

end

namespace ClosedJoins

section LawsProjections

variable {banked geometry roots}

/-- The retained crop cache equals the original given crop bank. -/
theorem crops_eq (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots)) :
    joined.crops = kept :=
  joined.laws.crops_eq

/-- The retained parent bank equals the original given parent bank. -/
theorem retainedBank_eq (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots)) :
    joined.retainedBank = banked :=
  joined.laws.retainedBank_eq

/-- The retained geometric chain equals the original given chain. -/
theorem chain_eq (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots)) :
    joined.chain = geometry :=
  joined.laws.chain_eq

/-- The retained root chain equals the original given root chain. -/
theorem rootChain_eq (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots)) :
    joined.rootChain = roots :=
  joined.laws.rootChain_eq

end LawsProjections

end ClosedJoins

/-- Materialize the ordered actual cross-parent joins and literal closing comparison on the SAME retained caches. -/
def closedJoins : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots) := by
  let adjacent := adjacentBank (banked := banked) (geometry := geometry) (roots := roots)
  cases parents with
  | nil =>
      let empty := RootChain.emptyEquivalent roots
      exact ⟨kept, banked, geometry, roots, adjacent, ⟨empty, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  | cons parent remaining =>
      let closing := close (banked := banked)
        (firstIndex := (⟨0, Nat.zero_lt_succ remaining.length⟩ : Fin (parent :: remaining).length))
        (lastIndex := (⟨remaining.length, Nat.lt_succ_self remaining.length⟩ : Fin (parent :: remaining).length))
        (atFirst := rfl) (atLast := rfl) (geometry := geometry) (roots := roots)
      exact ⟨kept, banked, geometry, roots, adjacent, closing, ⟨rfl, rfl, rfl, rfl⟩⟩

end Closed

end ParentBank

section ClosedForwarding

variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain parents (start := point) (finish := point))
variable (roots : RootChain parents root root)

/-- The exact retained parent-bank and closed-join execution tail on a GIVEN physical crop cache. -/
private def ClosedData : Type _ :=
  (banked : {value : ParentBank (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := kept) //
    value = parentBank (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := kept)}) ×
  {value : ParentBank.ClosedJoins (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (kept := kept) (banked := banked.val) (geometry := geometry) (roots := roots) //
    value = ParentBank.closedJoins (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (kept := kept) (banked := banked.val) (geometry := geometry) (roots := roots)}

/-- Execute the original two cached producers once on abstract given crops, retaining their exact factory tail. -/
private def closedData : ClosedData (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets)
    (kept := kept) (geometry := geometry) (roots := roots) :=
  let banked : {value : ParentBank (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := kept) //
      value = parentBank (parameter := parameter) (frame := frame) (basis := basis)
        (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := kept)} :=
    Data.Subtype.withEq (parentBank (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := kept))
  let joined : {value : ParentBank.ClosedJoins (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (kept := kept) (banked := banked.val) (geometry := geometry) (roots := roots) //
      value = ParentBank.closedJoins (parameter := parameter) (frame := frame) (basis := basis)
        (count := count) (floor := floor) (sheet := sheet) (targets := targets)
        (kept := kept) (banked := banked.val) (geometry := geometry) (roots := roots)} :=
    Data.Subtype.withEq (ParentBank.closedJoins (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (kept := kept) (banked := banked.val) (geometry := geometry) (roots := roots))
  Data.Sigma.pair banked joined

end ClosedForwarding

namespace OnRoute

variable {routeBase : Curves.Hyperelliptic.Meshes.FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable (originalRoute : Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid routeBase)
variable (covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents
  localCount parents)
variable {routePoint : LiftedPoint 2}
variable (routeChain : CenteredPathChain parents (start := routePoint) (finish := routePoint))
variable (inside : ∀ parent ∈ parents,
  (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 0) ∧
    (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 1))
variable (route : Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid.CoveredRoute originalRoute covered routeChain inside)
variable (occurrences) (routeTarget : Rational) (positive : 0 < routeTarget)
variable (routeKept : OnRoute (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (originalRoute := originalRoute) (covered := covered)
      (routeChain := routeChain)
    (inside := inside) (route := route) (occurrences := occurrences) (routeTarget := routeTarget)
    (positive := positive))
variable {root : Named} (roots : RootChain parents root root)

/-- The complete given abstract routed payload and all actual ordered native seam/closing caches on it. -/
@[expose] def ClosedJoins : Type _ :=
  {value : OnRoute (parameter := parameter) (frame := frame) (basis := basis) (count := count)
    (floor := floor) (sheet := sheet) (targets := targets) (originalRoute := originalRoute) (covered := covered)
      (routeChain := routeChain)
    (inside := inside) (route := route) (occurrences := occurrences) (routeTarget := routeTarget)
    (positive := positive) //
    value = routeKept} ×
  (banked : {value : ParentBank (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := routeKept.2.2) //
    value = parentBank (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets) (kept := routeKept.2.2)}) ×
  {value : ParentBank.ClosedJoins (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (kept := routeKept.2.2) (banked := banked.val) (geometry := routeChain) (roots := roots) //
    value = ParentBank.closedJoins (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (kept := routeKept.2.2) (banked := banked.val) (geometry := routeChain) (roots := roots)}

/-- Forward the given routed requests/domains/crops while constructing all original-order seam caches once. -/
def closedJoins : ClosedJoins (parameter := parameter) (frame := frame) (basis := basis)
    (count := count) (floor := floor) (sheet := sheet) (targets := targets)
    (originalRoute := originalRoute) (covered := covered) (routeChain := routeChain)
    (inside := inside) (route := route) (occurrences := occurrences) (routeTarget := routeTarget)
    (positive := positive) (routeKept := routeKept) (roots := roots) :=
  ⟨Data.Subtype.withEq routeKept,
    closedData (parameter := parameter) (frame := frame) (basis := basis)
      (count := count) (floor := floor) (sheet := sheet) (targets := targets)
      (bank := route.retained.value.fineBase.bank.toBranchCellBank)
      (faces := route.retained.value.fineBase.faces) (frames := route.retained.value.frames)
      (axes := route.axes.value) (splits := route.splits.value)
      (located := route.located.value) (classified := route.classified.value)
      (regular := route.regular.value)
      (localCount := localCount) (target := routeTarget) (requests := routeKept.1.val)
      (occurrences := occurrences) (domains := routeKept.2.1.val) (kept := routeKept.2.2)
      (point := routePoint) (geometry := routeChain) (root := root) (roots := roots)⟩

end OnRoute

end PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
