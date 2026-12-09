module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity.Matches
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Matches
-- The hole identity proof reads the original branch index at its bounded occurrence.
import Purelib.Curves.Superelliptic.Branches.Punctures.BranchIndices
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity
import Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Connectivity
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.RootIsolation.Grid.Branch.Preparation

/-! # Reachability throughout the finite branch-capped grid -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Grid.Branch.Preparation (FaceKind)
open Purelib.Topology.Mesh.DualWalks
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Reverse a matching of the original coarse sides. -/
private theorem matching_reverse (side : GridSide) {first last : Purelib.Geometry.Rational.Box}
    (matching : side.Matches first last) : side.opposite.Matches last first := by
  cases side <;> exact ⟨matching.1.symm, matching.2.1.symm, matching.2.2.symm⟩

/-- Root paths covering one original cap reach all ordinary cells and cap rows of the same attachment.

The original clear-grid interval banks provide a route across the coarse
rectangular cells. An ordinary-to-ordinary move uses the same saved
exterior candidate. An ordinary-to-hole move uses that cap's actual
boundary and saved face paths.
-/
public theorem reaches_of_cap (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) (internal : coordinates.InternalContacts)
    (locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates)
    (contacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates locations)
    (root : Fin attached.family.attachment.triangles.length) (seed : Fin caps.counts.count)
    (initial : ReachesCap attached root seed) :
    (∀ cell, ReachesCell attached coordinates root cell) ∧ ∀ capFamily, ReachesCap attached root capFamily := by
  let faces := prepared.faces
  let Cell := Geometry.Grid.ClearGrid.Cell curve.polynomial domains.val.bank.ambient
  let grid := domains.val.bank.grid
  let hole (family : Fin caps.counts.count) := Fin.cast caps.counts.count_eq family
  let pack (index : Fin faces.holes.length) := Fin.cast caps.counts.count_eq.symm index
  let holeAt (index : Fin faces.holes.length) := faces.holes[index.val]'index.isLt
  let capCell (family : Fin caps.counts.count) := (holeAt (hole family)).cell
  let regularCell (index : Fin faces.regulars.length) := (faces.regularAt index).cell
  let Reaches (index : Fin attached.assembly.count) :=
    let family := attached.family
    let destination := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family index
    Nonempty (DualWalk family.attachment.indexed.triangulation.faces root destination)
  let GoodCell (cell : Cell) :=
    (∀ index, regularCell index = cell → ReachesCell attached coordinates root index) ∧
      ∀ family, capCell family = cell → ReachesCap attached root family
  have follows {first last : Fin attached.assembly.count}
      (walk : DualWalk attached.assembly.triangulation.faces first last) :
      Reaches first → Reaches last :=
    fun reached => Nonempty.elim reached (fun before => ⟨before.append (sourceDual attached walk)⟩)
  have regularGood (index : Fin faces.regulars.length) (reached : ReachesCell attached coordinates root index) :
      GoodCell (regularCell index) := by
    refine ⟨fun other same => ?_, fun family same => ?_⟩
    · exact (faces.position_eq_of_cell other index same).symm ▸ reached
    · exact ((faces.regularAt index).unassigned (holeAt (hole family)).index
        (same.symm.trans (holeAt (hole family)).cell_eq)).elim
  have capGood (family : Fin caps.counts.count) (reached : ReachesCap attached root family) :
      GoodCell (capCell family) := by
    refine ⟨fun index same => ?_, fun other same => ?_⟩
    · exact ((faces.regularAt index).unassigned (holeAt (hole family)).index
        (same.trans (holeAt (hole family)).cell_eq)).elim
    · have branchRead : faces.branchIndex (hole other) = faces.branchIndex (hole family) :=
        Option.some.inj (FaceKind.branchIndex_eq_of_cell_eq domains.val.bank.placement
          (.branch (holeAt (hole other)).index (holeAt (hole other)).cell_eq) (holeAt (hole family)).index
          (same.trans (holeAt (hole family)).cell_eq))
      have equal := faces.branchIndex_injective branchRead
      have sameFamily : other = family := Fin.ext (congrArg (fun index : Fin faces.holes.length => index.val) equal)
      exact sameFamily.symm ▸ reached
  have packedCell (index : Fin faces.holes.length) : capCell (pack index) = (holeAt index).cell :=
    congrArg (fun native => (holeAt native).cell) (show hole (pack index) = index from Fin.ext rfl)
  have transfer (first : Cell)
      (firstMem : first ∈ grid.cells) (last : Cell)
      (lastMem : last ∈ grid.cells) (side : GridSide) (matching : side.Matches first.box last.box) :
      GoodCell first ↔ GoodCell last := by
    cases faces.locate first firstMem with
    | regular firstIndex firstRead =>
      cases faces.locate last lastMem with
      | regular lastIndex lastRead =>
        have original : side.Matches (regularCell firstIndex).box (regularCell lastIndex).box :=
          Eq.mpr (congrArg₂ (fun (a b : Cell) => side.Matches a.box b.box) firstRead lastRead) matching
        have across := Contacts.cellDual_of_matches contacts attached.assembly internal Reaches (@follows)
          firstIndex lastIndex side original
        exact ⟨fun before => lastRead ▸ regularGood lastIndex (across.mp (before.1 firstIndex firstRead)),
          fun after => firstRead ▸ regularGood firstIndex (across.mpr (after.1 lastIndex lastRead))⟩
      | hole lastIndex lastRead =>
        let family := pack lastIndex
        have capRead : capCell family = last := (packedCell lastIndex).trans lastRead
        have original : side.opposite.Matches (capCell family).box (regularCell firstIndex).box :=
          Eq.mpr (congrArg₂ (fun (a b : Cell) => side.opposite.Matches a.box b.box) capRead firstRead)
            (matching_reverse side matching)
        have across := reaches_cap_iff attached coordinates internal locations root family firstIndex
          side.opposite original
        exact ⟨fun before => capRead ▸ capGood family (across.mpr (before.1 firstIndex firstRead)),
          fun after => firstRead ▸ regularGood firstIndex (across.mp (after.2 family capRead))⟩
    | hole firstIndex firstRead =>
      cases faces.locate last lastMem with
      | regular lastIndex lastRead =>
        let family := pack firstIndex
        have capRead : capCell family = first := (packedCell firstIndex).trans firstRead
        have original : side.Matches (capCell family).box (regularCell lastIndex).box :=
          Eq.mpr (congrArg₂ (fun (a b : Cell) => side.Matches a.box b.box) capRead lastRead) matching
        have across := reaches_cap_iff attached coordinates internal locations root family lastIndex side original
        exact ⟨fun before => lastRead ▸ regularGood lastIndex (across.mp (before.2 family capRead)),
          fun after => capRead ▸ capGood family (across.mpr (after.1 lastIndex lastRead))⟩
      | hole lastIndex lastRead =>
        let leftHole := holeAt firstIndex
        let rightHole := holeAt lastIndex
        have actual : side.Matches leftHole.cell.box rightHole.cell.box :=
          Eq.mpr (congrArg₂ (fun (a b : Cell) => side.Matches a.box b.box) firstRead lastRead) matching
        cases Decidable.em (leftHole.index = rightHole.index) with
        | inl same =>
          have sameCell : leftHole.cell = rightHole.cell :=
            leftHole.cell_eq.trans ((congrArg domains.val.bank.cell same).trans rightHole.cell_eq.symm)
          have self : side.Matches leftHole.cell.box leftHole.cell.box :=
            Eq.mp (congrArg (fun (other : Cell) => side.Matches leftHole.cell.box other.box) sameCell.symm) actual
          exact (side.matches_not_self leftHole.cell.box_proper self).elim
        | inr different =>
          have separated : leftHole.cell.box.Separated rightHole.cell.box :=
            Eq.mpr (congrArg₂ (fun (a b : Cell) => a.box.Separated b.box) leftHole.cell_eq rightHole.cell_eq)
              (domains.val.bank.cells_separated leftHole.index rightHole.index different)
          exact (side.matches_not_separated actual separated).elim
  have every (cell : Cell)
      (member : cell ∈ grid.cells) : GoodCell cell :=
    Geometry.Grid.ClearGrid.Cell.connected grid GoodCell transfer (capCell seed)
      (holeAt (hole seed)).member (capGood seed initial) cell member
  exact ⟨fun index => (every (regularCell index) (faces.regularAt index).member).1 index rfl,
    fun family => (every (capCell family) (holeAt (hole family)).member).2 family rfl⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
