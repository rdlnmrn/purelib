module

import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity.Cell
import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity.Hole
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity
import Purelib.Curves.Superelliptic.Branches.Holes.Neighbors

/-! # Reachability between a branch cap and its matched ordinary cell -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh.DualWalks
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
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

/-- Root walks reaching the actual saved positions of every face of an original ordinary cell. -/
public abbrev ReachesCell (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) (root : Fin attached.family.attachment.triangles.length)
    (cell : Fin prepared.faces.regulars.length) : Prop :=
  let family := attached.family
  let index := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family
  ∀ position : Mesh.Coordinates.FaceIndex (coordinates.get cell),
    let native := Mesh.Coordinates.encode (fine.2.val.mesh cell) (coordinates.get cell) position
    Nonempty (DualWalk family.attachment.indexed.triangulation.faces root
      (index (attached.assembly.encode cell native)))

/-- Root walks reaching the actual attachment positions of every face of one original cap row. -/
public abbrev ReachesCap (attached : AttachmentPreparation fineRealized caps)
    (root : Fin attached.family.attachment.triangles.length) (capFamily : Fin caps.counts.count) : Prop :=
  let family := attached.family
  ∀ native : Fin (rowTriangles fineRealized caps capFamily).length,
    let index := FamilyPreparation.capIndex attached.assembly.count caps.counts.count family capFamily
      (Fin.cast (family.size_eq capFamily).symm native)
    Nonempty (DualWalk family.attachment.indexed.triangulation.faces root index)

/-- Reachability transfers across a genuine coarse side shared by a saved cap and its ordinary neighbor.

The original inward word supplies an exact source occurrence. Its saved
exterior coordinate lookup selects the same leaf location for the wall
move and for every target sheet propagated through the cap.
-/
public theorem reaches_cap_iff (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) (internal : coordinates.InternalContacts)
    (locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates)
    (root : Fin attached.family.attachment.triangles.length)
    (capFamily : Fin caps.counts.count) (cell : Fin prepared.faces.regulars.length) (side : GridSide)
    (matching :
      let hole := Fin.cast caps.counts.count_eq capFamily
      side.Matches (prepared.faces.holes[hole.val]'hole.isLt).cell.box (prepared.faces.regularAt cell).cell.box) :
    ReachesCap attached root capFamily ↔ ReachesCell attached coordinates root cell := by
  let hole := Fin.cast caps.counts.count_eq capFamily
  let boundary := caps.boundaries.get hole
  obtain ⟨position, cellRead⟩ := boundary.occurrence_of_match cell side matching
  let occurrence := boundary.occurrence position
  let original := fineRealized.sewn.2.locateOccurrence occurrence
  let location := (Exteriors.Sewing.Coordinates.atOccurrence locations occurrence
    ⟨Fin.cast locations.count_eq.symm original.val, original.property⟩).1
  let base : Fin sheets := ⟨0, neighborhoods.sheetsPositive⟩
  let selected := Mesh.Coordinates.sidePosition (fine.2.val.moves occurrence.face) (coordinates.get occurrence.face)
    location.1 location.2.val occurrence.entry.1 occurrence.entry.2 base
  obtain ⟨native, ⟨wall⟩⟩ := holeDualStep attached coordinates capFamily position location base
  have sameCell : occurrence.face = cell := cellRead
  have capToCell : ReachesCap attached root capFamily → ReachesCell attached coordinates root occurrence.face := by
    intro reached target
    obtain ⟨before⟩ := reached native
    obtain ⟨after⟩ := holeCellDual attached coordinates internal capFamily position position location location
      base target
    exact ⟨before.append (wall.reverse.append after)⟩
  have cellToCap : ReachesCell attached coordinates root occurrence.face → ReachesCap attached root capFamily := by
    intro reached target
    obtain ⟨before⟩ := reached selected
    obtain ⟨after⟩ := capDual attached capFamily native target
    exact ⟨before.append (wall.append after)⟩
  exact ⟨fun reached => sameCell ▸ capToCell reached, fun reached => cellToCap (sameCell.symm ▸ reached)⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
