module

public import Purelib.Riemann.Meshes.LiftedPuncturedGrid.Refinement
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Routes.Winding
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Regular
public import Purelib.Data.Cached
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
open Purelib.Data (Cached)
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
  have fineBank : retained.fineBase.bank = retained.related.fine :=
    congrArg (fun value : FramedPuncturedGrid curve branches higher => value.bank) retained.fineBase_eq
  exact Eq.mpr (congrArg (fun bank => (bank.toBranchCellBank.cell index).box.Separated patch.box) fineBank)
    (retained.related.separated index member)

end ClearanceRefinement

set_option genInjectivity false in
/-- The retained original grid, covered parents, and closed centered chain inputs of a covered route. -/
structure CoveredRouteInputs : Type _ where
  /-- The retained original lifted punctured grid input. -/
  storedOriginal : Cached original
  /-- The retained original covered parent list. -/
  storedCovered : Cached covered
  /-- The retained original closed centered path chain. -/
  storedChain : Cached chain

set_option genInjectivity false in
/-- The primitive-axis partition, located splits, cell classifications, and regularity witnesses of a covered route. -/
structure CoveredRoutePartition (chosen : CoveredClearance (base := base) covered)
    (retained : Cached (original.refineClearance chosen.val.2)) : Type _ where
  /-- The primitive axis grid extracted from the refined framed bank. -/
  axes : Cached (PrimitiveAxes.build retained.value.fineBase.bank.grid)
  /-- The parent splits partitioned along the retained primitive axes. -/
  splits : Cached (PrimitiveSplits.build axes.value parents)
  /-- The located primitive splits in the refined framed bank. -/
  located : Cached (LocatedPrimitiveSplits.build retained.value.fineBase.bank axes.value splits.value inside)
  /-- The cell classifications for every located split fragment. -/
  classified : Cached (located.value.classify retained.value.fineBase.faces)
  /-- The regularity witnesses showing no located split fragment hits a branch hole. -/
  regular : Cached (LocatedPrimitiveSplits.regularLocations covered chosen.val.1 located.value
    retained.value.fineBase.faces classified.value
    (retained.value.covered_separated (chosen := chosen)))

set_option genInjectivity false in
/-- The retained original grid/source/chain inputs and every actual new finite geometry cache.

All caches are existing mathematical owners with whole original factories.
The resulting same-grid base walk preserves the literal closed geometry
and exact winding of every original parent in order. It does not by itself
assert root-sheet return or canonical cycle identity.
-/
structure CoveredRoute : Type _ where
  /-- The retained original grid, covered parent list, and closed centered chain caches. -/
  inputs : CoveredRouteInputs original covered chain
  /-- The selected covered-clearance preparation and its factory certificate. -/
  chosen : CoveredClearance (base := base) covered
  /-- The clearance refinement retaining the original root-frame and edge prefixes. -/
  retained : Cached (original.refineClearance chosen.val.2)
  /-- The primitive-axis partition, located splits, cell classifications, and regularity witnesses. -/
  partition : CoveredRoutePartition original covered inside chosen retained
  /-- The resulting closed anchor walk on the refined base grid, or unit for an empty chain. -/
  walked : Cached (partition.located.value.closedAnchorWalk chain)
  /-- The closed anchor walk preserves the exact raw source winding of the parents. -/
  winding_eq : LocatedPrimitiveSplits.closedAnchorWinding walked.value =
    LocatedPrimitiveSplits.sourceWinding parents

namespace CoveredRoute

variable {original covered chain inside} (route : CoveredRoute original covered chain inside)

/-- The retained original lifted punctured grid input. -/
abbrev storedOriginal : Cached original := route.inputs.storedOriginal

/-- The retained original covered parent list. -/
abbrev storedCovered : Cached covered := route.inputs.storedCovered

/-- The retained original closed centered path chain. -/
abbrev storedChain : Cached chain := route.inputs.storedChain

/-- The primitive axis grid extracted from the refined framed bank. -/
abbrev axes : Cached (PrimitiveAxes.build route.retained.value.fineBase.bank.grid) :=
  route.partition.axes

/-- The parent splits partitioned along the retained primitive axes. -/
abbrev splits : Cached (PrimitiveSplits.build route.axes.value parents) :=
  route.partition.splits

/-- The located primitive splits in the refined framed bank. -/
abbrev located : Cached (LocatedPrimitiveSplits.build route.retained.value.fineBase.bank
    route.axes.value route.splits.value inside) :=
  route.partition.located

/-- The cell classifications for every located split fragment. -/
abbrev classified : Cached (route.located.value.classify route.retained.value.fineBase.faces) :=
  route.partition.classified

/-- The regularity witnesses showing no located split fragment hits a branch hole. -/
abbrev regular : Cached (LocatedPrimitiveSplits.regularLocations covered route.chosen.val.1
    route.located.value route.retained.value.fineBase.faces route.classified.value
    (route.retained.value.covered_separated (chosen := route.chosen))) :=
  route.partition.regular

end CoveredRoute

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
  ⟨⟨⟨original, rfl⟩, ⟨covered, rfl⟩, ⟨chain, rfl⟩⟩, certified,
    ⟨retained, rfl⟩, ⟨⟨axes, rfl⟩, ⟨splits, rfl⟩, ⟨located, rfl⟩, ⟨classified, rfl⟩,
    ⟨regular, rfl⟩⟩, ⟨walked, rfl⟩, winding⟩

end Purelib.Riemann.Meshes.LiftedPuncturedGrid
