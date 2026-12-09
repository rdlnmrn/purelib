module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Installation.Labels
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Installation.Paid
import Purelib.Topology.Surface.Triangulation.Insertion.Family
import Purelib.Topology.Polygon.Stokes.Map
public import Purelib.Data.Vector.Basic

/-! # A paid cap's inserted origin in the common family label bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface
open Purelib.Geometry.Rational.Polygon.Ear.Filling
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

set_option cleanup.letToHave false in
/-- The placed cap retains one mapped face vector and its exact mapped triangulation.

The ordered exterior, old annular faces, and chosen origin child
all read from that same triangulation.
-/
@[expose] public def PlacedOriginCap
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val)
    (family : Fin familyCount) : Type :=
  let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
  let innerCount := collar.count - 3 + 3
  let labels := fineVertices.count + blockTotal + familyCount
  let count := annularCount + innerCount
  (faces : Data.Vector (Stokes.OrientedTriangle labels) count) ×
  {mesh : Stokes.Triangulation labels count //
    mesh.boundary = cap.indexed.triangulation.boundary.map
      (VertexSewing.OrientedEdge.map (Fin.castAdd familyCount)) ∧
    (∀ (row : Fin collar.count) (face : Fin (cap.interior + 2)),
      mesh.faces (Fin.castAdd innerCount (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, face⟩)) =
        VertexSewing.OrientedTriangle.map (Fin.castAdd familyCount)
          (cap.indexed.triangulation.faces (cap.annularIndex row face))) ∧
    CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces (Fin.natAdd annularCount inserted.val.2))
      (Fin.natAdd (fineVertices.count + blockTotal) family) ∧
    ∀ face, mesh.faces face = faces face}

set_option cleanup.letToHave false in
/-- Put this exact installed cap in the family at its supplied bounded index.

The stored annular face order and exterior are carried through the same
prefix. The selected ear child uses only this family's appended label.
-/
public def placeOriginCap
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (inserted : Certificate.InsertionResult cap.subdivisionTail.fillingTail.inner.2.val.1.val)
    (installed : cap.InstalledOriginCap inserted) (family : Fin familyCount) :
    cap.PlacedOriginCap inserted family := by
  let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
  let innerCount := collar.count - 3 + 3
  let place := Triangulation.Insertion.placeInFamily (vertexCount := fineVertices.count + blockTotal) family
  let read := fun index : Fin (annularCount + innerCount) =>
    VertexSewing.OrientedTriangle.map place (installed.val.faces index)
  let faces := Data.Vector.Basic.vectorOfFn read
  let facesRead := fun index => Data.Vector.Basic.vectorOfFn_apply read index
  let relocated := installed.val.mapWithFaces place faces facesRead
  let faceAt := fun index => Stokes.Triangulation.mapWithFaces_faces installed.val place faces facesRead index
  let originalAt := fun index => (faceAt index).trans (facesRead index)
  have boundary := (Stokes.Triangulation.mapWithFaces_boundary installed.val place faces facesRead).trans
    ((congrArg (List.map (VertexSewing.OrientedEdge.map place)) installed.property.1).trans
      (Triangulation.Insertion.placeInFamily_boundary family cap.indexed.triangulation.boundary))
  refine ⟨faces, ⟨relocated, boundary, ?_, ?_, faceAt⟩⟩
  · intro row face
    let index := Fin.castAdd innerCount (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, face⟩)
    have original := installed.property.2.1 row face
    exact (originalAt index).trans
      ((congrArg (VertexSewing.OrientedTriangle.map place) original).trans
        (Triangulation.Insertion.placeInFamily_triangle family _))
  · let index := Fin.natAdd annularCount inserted.val.2
    let label := Fin.natAdd (fineVertices.count + blockTotal) family
    have originRead : place (Triangulation.Insertion.newVertex (fineVertices.count + blockTotal)) = label :=
      Triangulation.Insertion.placeInFamily_new family
    have contains := originRead ▸ installed.property.2.2.map place
    exact Eq.mpr (congrArg (fun face => CornerWalks.OrientedTriangle.ContainsVertex face label)
      (originalAt index)) contains

set_option cleanup.letToHave false in
/-- The placed mesh retains the original located ear refinement as its index owner. -/
@[expose] public def PlacedOriginInsertion
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (family : Fin familyCount) : Type :=
  (insertion : cap.subdivisionTail.fillingTail.inner.2.val.1.LocatedInsertion (0 : Canonical)) ×
    cap.PlacedOriginCap insertion.2.2.val family

set_option cleanup.letToHave false in
/-- Place an already installed origin together with its exact original location and incidence. -/
public def placeOriginInsertion
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (installed : (insertion : cap.subdivisionTail.fillingTail.inner.2.val.1.LocatedInsertion (0 : Canonical)) ×
      cap.InstalledOriginCap insertion.2.2.val)
    (family : Fin familyCount) : cap.PlacedOriginInsertion family :=
  ⟨installed.1, cap.placeOriginCap installed.1.2.2.val installed.2 family⟩

end PreparedCapAt

set_option cleanup.letToHave false in
/-- Refine the paid cap and place the resulting origin at the given family index.

The supplied cap belongs to this exact balanced collar. The retained
winding and ear query are evaluated once before the single placement.
-/
public def preparePlacedOriginCap (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (atLeastTwo : 2 ≤ sheets) (family : Fin familyCount) : PreparedCapAt.PlacedOriginInsertion cap family :=
  let installed := G.prepareOriginCap cap atLeastTwo
  PreparedCapAt.placeOriginInsertion cap installed family

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
