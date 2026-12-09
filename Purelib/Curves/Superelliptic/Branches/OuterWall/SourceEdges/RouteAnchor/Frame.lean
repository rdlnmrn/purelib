module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Route.Anchor
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.Words
import Purelib.Data.List.Append
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # The retained grid frame at the first paid inward occurrence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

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
/-- The first stored inward occurrence is the original upward fine subedge of the hole's left side. -/
private theorem firstWall_left (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let box := (prepared.faces.holes[hole.val]'hole.isLt).cell.box
    (boundary.occurrence (firstWallPosition caps family)).key ∈
      PreparedBoxBoundary.reverseEdges (GridSide.left.edges (prepared.cells.depth + fine.1) box) := by
  intro hole boundary box
  let depth := prepared.cells.depth + fine.1
  let first := firstWallPosition caps family
  let left := PreparedBoxBoundary.reverseEdges (GridSide.left.edges depth box)
  let remaining := PreparedBoxBoundary.reverseEdges (GridSide.top.edges depth box) ++
    (PreparedBoxBoundary.reverseEdges (GridSide.right.edges depth box) ++
      PreparedBoxBoundary.reverseEdges (GridSide.bottom.edges depth box))
  have word : boundary.keys = left ++ remaining := by
    have ordered := boundary.keys_eq
    unfold PreparedBoxBoundary.boundaryEdges at ordered
    rw [PreparedBoxBoundary.reverseEdges_append, PreparedBoxBoundary.reverseEdges_append,
      PreparedBoxBoundary.reverseEdges_append, Append.append_assoc, Append.append_assoc] at ordered
    exact ordered
  have positive : 0 < left.length :=
    ((PreparedBoxBoundary.reverseEdges_length _).trans (GridSide.left.edges_length depth box)).symm ▸
      Nat.two_pow_pos depth
  have read := (boundary.key_eq first).trans
    ((getElem_congr word (rfl : first.val = 0) first.isLt).trans
      (Append.getElem_append_left left remaining 0 positive _))
  exact read.symm ▸ List.getElem_mem positive

set_option cleanup.letToHave false in
/-- The same first inward occurrence starts at the actual ordinary neighbor's oriented start corner. -/
private theorem firstWall_corner (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let occurrence := boundary.occurrence (firstWallPosition caps family)
    (Side.startCorner fine.2.val occurrence.face (GridSide.edgeSide occurrence.key)).point =
      (domains.val.bank.cell (prepared.faces.holes[hole.val]'hole.isLt).index).box.anchor := by
  intro hole boundary occurrence
  let original := prepared.faces.holes[hole.val]'hole.isLt
  let box := original.cell.box
  let depth := prepared.cells.depth + fine.1
  let first := firstWallPosition caps family
  let neighbor := (saved.1.get hole).get GridSide.left
  let ordinaryBox := (prepared.faces.regularAt occurrence.face).cell.box
  have inward := firstWall_left caps family
  have outward : occurrence.key.swap ∈ GridSide.left.edges depth box :=
    (PreparedBoxBoundary.mem_reverseEdges _ occurrence.key.swap).mp inward
  have outwardSide := GridSide.left.edgeSide_eq depth box original.cell.box_proper outward
  have retainedSide :=
    (congrArg (fun key => GridSide.edgeSide key.swap) (boundary.key_eq first)).symm.trans outwardSide
  have faceRead : occurrence.face = neighbor.val :=
    (boundary.face_eq first).trans
      (congrArg (fun side => ((saved.1.get hole).get side).val) retainedSide)
  have boxRead : ordinaryBox = (prepared.faces.regularAt neighbor.val).cell.box :=
    congrArg (fun face => (prepared.faces.regularAt face).cell.box) faceRead
  have matching : GridSide.left.Matches box ordinaryBox := boxRead.symm ▸ neighbor.property
  have ordinaryWord : GridSide.right.edges depth ordinaryBox =
      PreparedBoxBoundary.reverseEdges (GridSide.left.edges depth box) :=
    GridSide.left.edges_opposite depth matching
  have ordinaryMember : occurrence.key ∈ GridSide.right.edges depth ordinaryBox :=
    ordinaryWord.symm ▸ inward
  have side := GridSide.right.edgeSide_eq depth ordinaryBox
    (prepared.faces.regularAt occurrence.face).cell.box_proper ordinaryMember
  have cornerRead : GridSide.right.start ordinaryBox = box.anchor :=
    congrArg₂ point matching.2.2.symm matching.1.symm
  exact (Side.startCorner_point fine.2.val occurrence.face (GridSide.edgeSide occurrence.key)).trans
    ((congrArg (fun direction => direction.start ordinaryBox) side).trans
      (cornerRead.trans (congrArg (fun cell => cell.box.anchor) original.cell_eq)))

set_option cleanup.letToHave false in
/-- Compare the retained finer start of the paid wall to its original grid frame.

Both channels use the original frame path's transported sheet. Its
actual left-wall occurrence and original corner comparison identify the
same common-bank vertex with the branch anchor and its grid-root name.
-/
public def anchorOccurrence_images (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (path :
      let hole := Fin.cast caps.counts.count_eq family
      domains.val.BranchFramePath (prepared.faces.holes[hole.val]'hole.isLt).index)
    (frameSheet : Fin sheets) :
    let hole := Fin.cast caps.counts.count_eq family
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let cell := domains.val.bank.cell branch
    let anchor := cell.box.anchor
    let member := cell.anchor_mem (domains.val.bank.cell_mem branch)
    let paid := (Framed.BranchFramePath.matching (framed := domains.val) (frames := prepared.frames)
      prepared.edges path).forward frameSheet
    let root := ((prepared.frames.rootFrame anchor member).owners paid).value
      (prepared.frames.nonzero anchor member)
    let boundary := caps.boundaries.get hole
    let first := firstWallPosition caps family
    let vertex := (fineRealized.identified.occurrenceEdge (boundary.occurrence first)
      (anchorLocalLabel caps family path frameSheet)).start
    NamedEquivalent (Named.exact (fineRealized.vertices.coordinate vertex)) (Named.exact anchor) ×
      NamedEquivalent (fineRealized.vertices.value vertex).name root.name := by
  intro hole branch cell anchor member paid root boundary first vertex
  let occurrence := boundary.occurrence first
  let corner := Side.startCorner fine.2.val occurrence.face (GridSide.edgeSide occurrence.key)
  let localSheet := anchorLocalLabel caps family path frameSheet
  let mesh := fine.2.val.mesh occurrence.face
  have atCorner : corner.point = anchor := firstWall_corner caps family
  have baseKey : occurrence.key.1 = anchor :=
    ((congrArg Prod.fst (boundary.key_eq first)).trans (boundary.keys_closed.get_first first rfl)).trans
      (congrArg (fun entry => entry.box.anchor) (prepared.faces.holes[hole.val]'hole.isLt).cell_eq)
  have rawRead := (occurrence.entry.1.indexedEdge_endpoints occurrence.entry.2 localSheet).1
  have indexRead {first last : Canonical} (eq : first = last)
      (firstMember : first ∈ mesh.vertices.coordinates) (lastMember : last ∈ mesh.vertices.coordinates) :
      mesh.vertices.index first firstMember localSheet = mesh.vertices.index last lastMember localSheet := by
    cases eq
    rfl
  have rawVertex : (occurrence.entry.1.indexedEdge occurrence.entry.2 localSheet).start = corner.index paid :=
    rawRead.trans ((indexRead (baseKey.trans atCorner.symm)
      (occurrence.entry.1.signedFirstMember occurrence.entry.2) corner.member).trans
      (congrArg (mesh.vertices.index corner.point corner.member) (anchorLocalLabel_eq caps family path frameSheet)))
  have mapped : vertex = fineRealized.identified.cellMap occurrence.face (corner.index paid) :=
    congrArg (fineRealized.identified.cellMap occurrence.face) rawVertex
  let common := fineRealized.identified.cellMap_value occurrence.face (corner.index paid)
  let indexed := (corner.index_equivalent paid).symm
  have rootRead : (corner.gridValue paid).name = root.name :=
    prepared.frames.rootFrame_name_congr atCorner corner.grid_member member paid
  have vertexRead := congrArg (fun atVertex => (fineRealized.vertices.value atVertex).name) mapped.symm
  have baseRead := anchorOccurrence_coordinate caps family localSheet
  exact ⟨(NamedEquivalent.refl _).transport rfl (congrArg Named.exact baseRead),
    (common.symm.transport vertexRead rfl).trans (indexed.transport rfl rootRead)⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
