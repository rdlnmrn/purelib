module

public import Purelib.Riemann.Meshes.LiftedPuncturedGrid.Refinement
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Routes.Winding
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Regular
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank.Clearance
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank.Clearance.Refinement
import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Classification
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Data.Gaussian.Basic

/-! # A real same-grid anchor word for one given covered closed source

The original covered neighborhoods select one branch-hole clearance
refinement. Exact source parents are partitioned at that grid's crossings,
each located cell is classified once, and its original covering patch
excludes the hole case. Original cell contacts then produce an actual
closed base-grid walk with the exact raw winding of the retained source.
Signed root transport and curved-arc incidence remain separate from this
computed affine source replacement.
-/

public section

namespace Purelib.Riemann.Meshes.LiftedPuncturedGrid

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation (Data)
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (LocatedPrimitiveSplits)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint)
open Purelib.Riemann.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Riemann.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {base : FramedPuncturedGrid curve branches higher} (original : LiftedPuncturedGrid base)
variable {parents : List (CenteredEdge curve differential)} (covered : CoveredParents count parents)
variable {point : LiftedPoint 2} (chain : CenteredPathChain parents (start := point) (finish := point))
variable (inside : ∀ parent ∈ parents,
  (Cuts.Ambient curve).Contains (parent.edge.point 0) ∧ (Cuts.Ambient curve).Contains (parent.edge.point 1))

/-- The exact original covered-clearance result and its whole producing factory. -/
@[expose] def CoveredClearance :=
  {chosen : (patches : {values : List (ContinuedNeighborhood curve.polynomial count) //
      values = List.ofFn (fun index : Fin parents.length => (covered.entry index).val.neighborhood count)}) ×
      base.bank.toBranchCellBank.ClearancePreparation patches.val //
    chosen = base.bank.toBranchCellBank.prepareCoveredClearance covered}

namespace ClearanceRefinement

variable {original covered}
variable {chosen : CoveredClearance (base := base) covered}
variable (retained : ClearanceRefinement original chosen.val.2)

/-- The whole retained fine-bank factory transports its genuine hole/neighborhood separation. -/
theorem covered_separated (index : Data.Index branches)
    (patch : ContinuedNeighborhood curve.polynomial count) (member : patch ∈ chosen.val.1.val) :
    (retained.fineBase.bank.toBranchCellBank.cell index).box.Separated patch.box := by
  have fineBank : retained.fineBase.bank = retained.1.val.fine :=
    congrArg (fun value : FramedPuncturedGrid curve branches higher => value.bank) retained.2.1.property
  exact Eq.mpr (congrArg (fun bank => (bank.toBranchCellBank.cell index).box.Separated patch.box) fineBank)
    (retained.1.val.separated index member)

end ClearanceRefinement

/-- The retained original grid/source/chain inputs and every actual new finite geometry cache.

All caches are existing mathematical owners with whole original factories.
The resulting same-grid base walk preserves the literal closed geometry
and exact winding of every original parent in order. It does not by itself
assert root-sheet return or canonical cycle identity.
-/
@[expose] def CoveredRoute : Type _ :=
  {stored : LiftedPuncturedGrid base // stored = original} ×
  {stored : CoveredParents count parents // stored = covered} ×
  {stored : CenteredPathChain parents (start := point) (finish := point) // stored = chain} ×
  (chosen : CoveredClearance (base := base) covered) ×
  (retained : {value : ClearanceRefinement original chosen.val.2 //
    value = original.refineClearance chosen.val.2}) ×
  (axes : {value : PrimitiveAxes retained.val.fineBase.bank.grid //
    value = PrimitiveAxes.build retained.val.fineBase.bank.grid}) ×
  (splits : {value : PrimitiveSplits axes.val parents // value = PrimitiveSplits.build axes.val parents}) ×
  (located : {value : LocatedPrimitiveSplits axes.val splits.val //
    value = LocatedPrimitiveSplits.build retained.val.fineBase.bank axes.val splits.val inside}) ×
  (classified : {value : LocatedPrimitiveSplits.Classifications retained.val.fineBase.faces located.val //
    value = located.val.classify retained.val.fineBase.faces}) ×
  (_regular : {value : LocatedPrimitiveSplits.RegularLocations located.val retained.val.fineBase.faces classified.val //
    value = LocatedPrimitiveSplits.regularLocations covered chosen.val.1 located.val
      retained.val.fineBase.faces classified.val (retained.val.covered_separated)}) ×
  {walked : PUnit.{1} ⊕ ((first : {cell : Cell curve.polynomial (Cuts.Ambient curve) //
      cell ∈ retained.val.fineBase.bank.grid.cells ∧ cell.box.Contains point.coordinate}) ×
      Walks.Walk retained.val.fineBase.bank.grid first.val.box.anchor first.val.box.anchor) //
    walked = located.val.closedAnchorWalk chain ∧
      LocatedPrimitiveSplits.closedAnchorWinding walked = LocatedPrimitiveSplits.sourceWinding parents}

/-- Build one related clear grid, one literal source partition and its actual closed anchor word.

The original covered patches and whole chain are forwarded. Every original
source interval keeps its cell and classification; regularity is derived
from actual branch-hole separation. No source preparation, old root Owner,
quarter query or given trace is rebuilt.
-/
def coveredRoute : CoveredRoute original covered chain inside :=
  let chosen := base.bank.toBranchCellBank.prepareCoveredClearance covered
  let certified : CoveredClearance (base := base) covered := ⟨chosen, rfl⟩
  let retained := original.refineClearance chosen.2
  let axes := PrimitiveAxes.build retained.fineBase.bank.grid
  let splits := PrimitiveSplits.build axes parents
  let located := LocatedPrimitiveSplits.build retained.fineBase.bank axes splits inside
  let classified := located.classify retained.fineBase.faces
  let regular := LocatedPrimitiveSplits.regularLocations covered chosen.1 located retained.fineBase.faces classified
    (retained.covered_separated (chosen := certified))
  let walked := located.closedAnchorWalk chain
  have winding := LocatedPrimitiveSplits.closedAnchorWalk_winding chain located
    (located.clearancesOfRegular retained.fineBase.faces classified regular)
  ⟨⟨original, rfl⟩, ⟨covered, rfl⟩, ⟨chain, rfl⟩, certified,
    ⟨retained, rfl⟩, ⟨axes, rfl⟩, ⟨splits, rfl⟩, ⟨located, rfl⟩, ⟨classified, rfl⟩,
    ⟨regular, rfl⟩, ⟨walked, rfl, winding⟩⟩

end Purelib.Riemann.Meshes.LiftedPuncturedGrid
