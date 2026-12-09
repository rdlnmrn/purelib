module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts.EdgeFibres
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Complete planar readback of the original compact edge fibres -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon.Stokes
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes

/-- Equal cell and side positions preserve the readback from the same dependent row. -/
private theorem indexedSide_eq {Cell : Type} {Value : Type} {width : Cell → Nat}
    (read : (cell : Cell) → Fin (width cell) → Fin 2 → Fin 3 → Value)
    {first last : Cell} {left : Fin (width first)} {right : Fin (width last)}
    {firstHalf lastHalf : Fin 2} {firstSide lastSide : Fin 3}
    (cell : first = last) (leaf : left.val = right.val)
    (half : firstHalf = lastHalf) (side : firstSide = lastSide) :
    read first left firstHalf firstSide = read last right lastHalf lastSide := by
  cases cell
  cases (Fin.ext leaf)
  cases half
  cases side
  rfl

/-- Transfer a fact checked at each original finite slot to the resulting ordered list. -/
private theorem side_mem_ofFn {Edge : Type} {count : Nat} (read : Fin count → Edge)
    (property : Edge → Prop) (each : ∀ index, property (read index)) (edge : Edge)
    (present : edge ∈ List.ofFn read) : property edge := by
  obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp present
  exact same ▸ each index

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- Read the exact ordered base endpoints of an original ordinary directed side. -/
public def ordinarySideCoordinates (attached : FrameAttachment fineRealized caps)
    (face : Fin attached.1.val.assembly.count) (side : Fin 3) : Canonical × Canonical :=
  let edge := (attached.1.val.assembly.triangulation.faces face).edge side
  (fineRealized.vertices.coordinate edge.start, fineRealized.vertices.coordinate edge.finish)

set_option cleanup.letToHave false in
/-- The ordered fibre includes exactly the compact sides of ordinary faces with the given base endpoints.

Every included side has its actual original face and side index. Conversely
the ordinary-face decoder recovers its original regular cell, leaf, half
and sheet. Planar side injectivity identifies its original base slot,
leaving precisely its retained sheet in the displayed enumeration.
-/
public theorem compactOrdinaryEdgeFibre_mem_iff (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (side : Fin 3)
    (edge : OrientedEdge closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length) :
    let mesh := fine.2.val.mesh cell
    let box := (Mesh.Coordinates.leaf mesh (coordinates.get cell) leaf).1.val
    edge ∈ compactOrdinaryEdgeFibre closed coordinates cell leaf half side ↔
      ∃ (face : Fin attached.1.val.assembly.count) (slot : Fin 3),
        ((compactClosure closed).faces (compactOrdinaryFace closed face)).edge slot = edge ∧
        ordinarySideCoordinates attached face slot = PreparedBoxTriangulation.directedSide box half side := by
  intro mesh box
  let assembly := attached.1.val.assembly
  constructor
  · let lifts := compactLiftedEdge closed coordinates cell leaf half side
    let property (candidate : OrientedEdge
        closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length) :=
      ∃ (face : Fin assembly.count) (slot : Fin 3),
        ((compactClosure closed).faces (compactOrdinaryFace closed face)).edge slot = candidate ∧
        ordinarySideCoordinates attached face slot = PreparedBoxTriangulation.directedSide box half side
    have each (sheet : Fin sheets) : property (lifts sheet) := by
      let face := assembly.encode cell (Mesh.Coordinates.encode mesh (coordinates.get cell) ⟨leaf, sheet, half⟩)
      exact ⟨face, side, rfl, assembly.leaf_edge_coordinates coordinates cell leaf sheet half side⟩
    exact side_mem_ofFn lifts property each edge
  · rintro ⟨face, slot, occurrence, key⟩
    let signed : SourceEdge assembly.count := ⟨face, slot, cyclicSuccessor (by decide) slot⟩
    let source := Coordinates.sourcePosition fine.2.val coordinates assembly signed
    let sourceLeaf := source.2.1
    let sheet := source.2.2.1
    let sourceHalf := source.2.2.2
    have sameFace := Coordinates.sourcePosition_index fine.2.val coordinates assembly signed
    have sourceKey := assembly.leaf_edge_coordinates coordinates source.1 sourceLeaf sheet sourceHalf slot
    have sameKey := sourceKey.symm.trans
      ((congrArg (fun index => ordinarySideCoordinates attached index slot) sameFace).trans key)
    have position := Incidence.leaf_side_coordinates_injective coordinates source.1 cell sourceLeaf leaf
      sourceHalf half slot side sameKey
    let read (cell : Fin prepared.faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
        (half : Fin 2) (side : Fin 3) := compactLiftedEdge closed coordinates cell leaf half side sheet
    have edgeRead := indexedSide_eq read position.1 position.2.1 position.2.2.1 position.2.2.2
    let compactRead (index : Fin assembly.count) :=
      ((compactClosure closed).faces (compactOrdinaryFace closed index)).edge slot
    have projected := (congrArg compactRead sameFace).trans occurrence
    change edge ∈ List.ofFn (compactLiftedEdge closed coordinates cell leaf half side)
    exact OfFn.Basic.mem_ofFn.mpr ⟨sheet, edgeRead.symm.trans projected⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
