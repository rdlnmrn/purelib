module

import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity.Hole
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.CellDual
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.LeafDual
import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity
import Purelib.RootIsolation.Power.MeshCoords.Sides.Incoming

/-! # Sheet coverage through one saved finite cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh.DualWalks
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

/-- Reach every face of an original ordinary cell meeting the same saved finite cap.

The start lies at a supplied original inward occurrence and incoming
sheet. The two native wall moves and the original cap walk reach every
sheet at the second location. The same-cell paths then cover the actual
ordinary target cell.
-/
public theorem holeCellDual (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) (internal : coordinates.InternalContacts)
    (capFamily : Fin caps.counts.count)
    (first last : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)).keys.length)
    (firstLocation :
      let occurrence := (caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)).occurrence first
      Mesh.Coordinates.EntryLocation (coordinates.get occurrence.face) occurrence.entry.1)
    (lastLocation :
      let occurrence := (caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)).occurrence last
      Mesh.Coordinates.EntryLocation (coordinates.get occurrence.face) occurrence.entry.1)
    (firstSheet : Fin sheets) :
    let family := attached.family
    let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)
    let firstOccurrence := boundary.occurrence first
    let lastOccurrence := boundary.occurrence last
    let sourceIndex := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family
    let start := Coordinates.sourceOfSide coordinates attached.assembly firstOccurrence.face firstLocation
      firstOccurrence.entry.2 firstSheet
    ∀ position : Mesh.Coordinates.FaceIndex (coordinates.get lastOccurrence.face),
      let native := Mesh.Coordinates.encode (fine.2.val.mesh lastOccurrence.face)
        (coordinates.get lastOccurrence.face) position
      Nonempty (DualWalk family.attachment.indexed.triangulation.faces (sourceIndex start.source)
        (sourceIndex (attached.assembly.encode lastOccurrence.face native))) := by
  let family := attached.family
  let target := family.attachment.indexed.triangulation
  let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)
  let firstOccurrence := boundary.occurrence first
  let lastOccurrence := boundary.occurrence last
  let sourceIndex := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family
  let firstSource := Coordinates.sourceOfSide coordinates attached.assembly firstOccurrence.face firstLocation
    firstOccurrence.entry.2 firstSheet
  let root := sourceIndex firstSource.source
  let lastCell := lastOccurrence.face
  let lastCoordinates := coordinates.get lastCell
  let lastMoves := fine.2.val.moves lastCell
  let native (position : Mesh.Coordinates.FaceIndex lastCoordinates) :=
    attached.assembly.encode lastCell (Mesh.Coordinates.encode (fine.2.val.mesh lastCell) lastCoordinates position)
  let Reaches (index : Fin attached.assembly.count) := Nonempty (DualWalk target.faces root (sourceIndex index))
  have follow {before after : Fin attached.assembly.count}
      (walk : DualWalk attached.assembly.triangulation.faces before after)
      (reached : Reaches before) : Reaches after :=
    Nonempty.elim reached (fun original => ⟨original.append (sourceDual attached walk)⟩)
  obtain ⟨firstCap, ⟨firstPath⟩⟩ := holeDualStep attached coordinates capFamily first firstLocation firstSheet
  have seed (desired : Fin sheets) : Reaches (native ⟨lastLocation.1, desired, 0⟩) := by
    let incoming := Mesh.Coordinates.sideIncoming lastMoves lastCoordinates lastLocation.1 lastLocation.2.val
      lastOccurrence.entry.1 lastOccurrence.entry.2 desired
    let lastPosition := Mesh.Coordinates.sidePosition lastMoves lastCoordinates lastLocation.1 lastLocation.2.val
      lastOccurrence.entry.1 lastOccurrence.entry.2 incoming
    have read : lastPosition.2.1 = desired :=
      Mesh.Coordinates.sideSheet_sideIncoming lastMoves lastCoordinates lastLocation.1 lastLocation.2.val
        lastOccurrence.entry.1 lastOccurrence.entry.2 desired
    obtain ⟨lastCap, ⟨lastPath⟩⟩ := holeDualStep attached coordinates capFamily last lastLocation incoming
    obtain ⟨across⟩ := capDual attached capFamily firstCap lastCap
    let diagonal := attached.assembly.leafDual coordinates lastCell lastLocation.1 lastPosition.2.1 lastPosition.2.2 0
    have reached : Reaches (native ⟨lastLocation.1, lastPosition.2.1, 0⟩) :=
      ⟨firstPath.append (across.append (lastPath.reverse.append (sourceDual attached diagonal)))⟩
    exact read ▸ reached
  change ∀ position, Reaches (native position)
  exact attached.assembly.cellDual_induction coordinates internal lastCell Reaches (@follow) lastLocation.1 seed

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
