module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.ProjectedSide
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The original ordinary source at a located native cap side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- The original ordinary source equals the exact fine host of this located cap fan.

The cap decoder records the native face and positive side. Equality
of the original reversed edges then identifies both original ordinary
corners and the same whole-face source through native incidence.
-/
public theorem ordinarySource_eq_fanHost
    (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (ordinary : SourceEdge attached.assembly.count)
    (family : Fin caps.counts.count)
    (capFace : Fin (rowTriangles fineRealized caps family).length) (capSide : Fin 3)
    (index : let hole := Fin.cast caps.counts.count_eq family
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq family)).interior + 1))
    (faceRead : capFace = (caps.get (Fin.cast caps.counts.count_eq family)).annularIndex index fan.castSucc)
    (cornerRead : capSide = 0)
    (ordinaryOrder : ordinary.last = cyclicSuccessor (by decide) ordinary.first)
    (opposite : VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        ((attached.assembly.triangulation.faces ordinary.source).edge ordinary.first).reverse =
      ((rowIndexed fineRealized caps family).triangulation.faces capFace).edge capSide) :
    let hole := Fin.cast caps.counts.count_eq family
    let row := saved.2.2.get hole
    let cap := caps.get hole
    let polygon := row.geometry.polygon
    let collar := row.geometry.collar
    let outer := cap.subdivisionTail
    let entry := BoundaryCurve.OuterSubdivision.fanEntry polygon collar cap.stages.interior outer.indexed index fan
    ordinary = entry.hostSource outer.spatial outer.words attached.assembly := by
  intro hole row cap polygon collar outer entry
  let chosen := entry.hostSource outer.spatial outer.words attached.assembly
  let vertices := fineRealized.vertices.count
  let embed : Fin vertices → Fin (vertices + caps.counts.total) := Fin.castAdd caps.counts.total
  let directed (face : Fin (rowTriangles fineRealized caps family).length) (corner : Fin 3) :=
    ((rowIndexed fineRealized caps family).triangulation.faces face).edge corner
  let selectedFace := cap.annularIndex index fan.castSucc
  let indexed := rowIndexed fineRealized caps family
  have storedFace : indexed.triangulation.faces selectedFace = cap.indexed.faces selectedFace :=
    indexed.triangulation_faces selectedFace
  have storedSide : directed selectedFace 0 = (cap.indexed.faces selectedFace).edge 0 :=
    congrArg (fun triangle : Stokes.OrientedTriangle (vertices + caps.counts.total) => triangle.edge 0) storedFace
  have capRead := congrArg₂ directed faceRead cornerRead
  have hostRead := PreparedCapAt.fan_outer_native_opposite row.geometry cap attached.assembly
    fine.2.property.1 index fan
  let reversed (edge : Stokes.OrientedEdge vertices) := VertexSewing.OrientedEdge.map embed edge.reverse
  have positive := ordinary.project_eq_edge (faces := attached.assembly.triangulation.faces) ordinaryOrder
  have sameLifted : reversed (ordinary.project attached.assembly.triangulation.faces) =
      reversed (chosen.project attached.assembly.triangulation.faces) :=
    (congrArg reversed positive).trans (opposite.trans (capRead.trans (storedSide.trans hostRead)))
  have inclusion : Function.Injective embed := by
    intro first last equal
    exact Fin.ext (congrArg (fun index : Fin (vertices + caps.counts.total) => index.val) equal)
  have reverseRead := VertexSewing.OrientedEdge.map_injective embed inclusion sameLifted
  have nativeRead :=
    (Stokes.OrientedEdge.reverse_reverse (ordinary.project attached.assembly.triangulation.faces)).symm.trans
    ((congrArg Stokes.OrientedEdge.reverse reverseRead).trans
      (Stokes.OrientedEdge.reverse_reverse (chosen.project attached.assembly.triangulation.faces)))
  have chosenOrder := entry.hostSource_cyclic outer.spatial outer.words attached.assembly
  exact SourceEdge.eq_of_native_project ordinary chosen ordinaryOrder chosenOrder
    (attached.assembly.face_edge_injective coordinates ordinary.source chosen.source ordinary.first chosen.first)
    nativeRead

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
