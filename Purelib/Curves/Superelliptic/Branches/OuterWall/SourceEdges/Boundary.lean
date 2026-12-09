module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location
import Purelib.Curves.Superelliptic.Branches.Attachment.RightCap
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # Original outer cap sides at retained signed hole occurrences -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.List
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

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
/-- The opposite cap side of a retained signed hole occurrence at its supplied local label.

The cap family and bounded original boundary position fix the native
ordinary edge. The opposite edge belongs to that same cap, whose
outer face and ordered corners identify its retained row and fan.
-/
@[expose] public def BoundaryOuterSide (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (position : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq family)).keys.length)
    (label : Fin sheets) : Type :=
  let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq family)
  let native := fineRealized.identified.occurrenceEdge (boundary.occurrence position) label
  let edge := (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total) native).reverse
  let triangles := rowTriangles fineRealized caps family
  (host : {owner : TriangleEdgeOwner triangles edge //
    (triangles[owner.position.val]'owner.position.isLt).edge owner.first = edge}) ×
    caps.OuterSideLocation family host.val.position host.val.first

set_option cleanup.letToHave false in
/-- Read the actual outer cap host at the given signed ordinary hole occurrence. -/
public def prepareBoundaryOuterSide (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (position : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq family)).keys.length)
    (label : Fin sheets) : BoundaryOuterSide caps family position label := by
  let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq family)
  let original := fineRealized.identified.occurrenceEdge (boundary.occurrence position) label
  let edge := (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total) original).reverse
  let triangles := rowTriangles fineRealized caps family
  let member := boundaryCapEdge_mem fineRealized caps family position label
  let owner := TriangleEdgeOwner.find edge triangles member
  have owned := TriangleEdgeOwner.find_edge edge triangles member
  let indexed := rowIndexed fineRealized caps family
  let face := owner.position
  have bound := Nat.lt_of_lt_of_eq face.isLt (congrArg List.length indexed.faces_eq).symm
  have rowRead := (indexed.triangulation_faces face).trans
    ((OfFn.Basic.getElem_ofFn indexed.faces face bound).symm.trans (getElem_congr indexed.faces_eq rfl bound))
  have edgeRead := (congrArg (fun triangle => triangle.edge owner.first) rowRead).trans owned
  have startShared : edge.start.val < fineRealized.vertices.count := original.finish.isLt
  have finishShared : edge.finish.val < fineRealized.vertices.count := original.start.isLt
  let located := locateSharedOuterSide caps family face owner.first
    ((congrArg (fun value : Stokes.OrientedEdge _ => value.start.val) edgeRead).symm ▸ startShared)
    ((congrArg (fun value : Stokes.OrientedEdge _ => value.finish.val) edgeRead).symm ▸ finishShared)
  exact ⟨⟨owner, owned⟩, located⟩

/-- The first bounded occurrence in the retained finer hole word. -/
@[expose] public def firstWallPosition (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) :
    Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq family)).keys.length :=
  let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq family)
  ⟨0, (Nat.mul_pos (by decide) (Nat.two_pow_pos _)).trans_eq boundary.keys_length.symm⟩

/-- Every lift of the first actual fine occurrence starts over the original branch anchor.

The ordered fine hole word reads the lower-left corner of its branch
cell before any local label is chosen. Reversing this signed edge makes
that same vertex the finish of its native cap coface.
-/
public theorem anchorOccurrence_coordinate (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count) (label : Fin sheets) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let first := firstWallPosition caps family
    fineRealized.vertices.coordinate
      (fineRealized.identified.occurrenceEdge (boundary.occurrence first) label).start =
        (domains.val.bank.cell (prepared.faces.holes[hole.val]'hole.isLt).index).box.anchor := by
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let first := firstWallPosition caps family
  let occurrence := boundary.occurrence first
  let original := prepared.faces.holes[hole.val]'hole.isLt
  have retained := fineRealized.identified.occurrenceEdge_coordinates occurrence label
  have atStart := (congrArg Prod.fst (boundary.key_eq first)).trans (boundary.keys_closed.get_first first rfl)
  have anchor := congrArg (fun cell => cell.box.anchor) original.cell_eq
  exact (congrArg Prod.fst retained).trans (atStart.trans anchor)

set_option cleanup.letToHave false in
/-- The annular face's positive finish is the start of this retained signed ordinary occurrence.

The saved host supplies the same opposite side and the annular decoder
identifies its actual row, fan and side zero.
-/
public theorem boundaryOuterSide_finish (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (position : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq family)).keys.length)
    (label : Fin sheets) (located : BoundaryOuterSide caps family position label) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let cap := caps.get hole
    let index := located.2.val.1
    let fan := located.2.val.2
    ((cap.indexed.faces (cap.annularIndex index fan.castSucc)).edge 0).finish =
      Fin.castAdd caps.counts.total
        (fineRealized.identified.occurrenceEdge (boundary.occurrence position) label).start := by
  intro hole boundary cap index fan
  let indexed := rowIndexed fineRealized caps family
  let host := located.1.val
  let face := host.position
  let side := host.first
  have triangleBound := Nat.lt_of_lt_of_eq face.isLt (congrArg List.length indexed.faces_eq).symm
  have triangleRead := (OfFn.Basic.getElem_ofFn indexed.faces face triangleBound).symm.trans
    (getElem_congr indexed.faces_eq rfl triangleBound)
  have hostRead := (congrArg (fun triangle => (triangle.edge side).finish) triangleRead).trans
    (congrArg Stokes.OrientedEdge.finish located.1.property)
  have locatedFace : face = cap.annularIndex index fan.castSucc := located.2.property.1
  have locatedSide : side = 0 := located.2.property.2
  have sideRead := congrArg₂ (fun face side => ((indexed.faces face).edge side).finish) locatedFace locatedSide
  exact sideRead.symm.trans hostRead

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
