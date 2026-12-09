module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.CellVertex
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.ExteriorVertex
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Fibres.Contacts
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Topology.Mesh.CornerWalks.Blocks

/-! # The original fixed-vertex walks of the entire retained ordinary fine mesh -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {coordinates : Refinement.Coordinates refined}
  {retained : Sewing.Coordinates sewing coordinates}

/-- An original assembled corner has an actual local coordinate and full stored fibre in its retained cell. -/
private theorem corner_fibre (assembly : Incidence meshes) (vertex : Fin vertices.count) (face : Fin assembly.count)
    (inside : CornerWalks.OrientedTriangle.ContainsVertex (assembly.triangulation.faces face) vertex) :
    let cell := (assembly.decode face).1
    let point := vertices.coordinate vertex
    ∃ member : point ∈ (refined.mesh cell).vertices.coordinates,
      (faces.regularAt cell).cell.box.Contains point ∧ vertex ∈ identified.pointFibre cell point member := by
  let cell := (assembly.decode face).1
  let native := assembly.localIndex face
  let mesh := refined.mesh cell
  let original := mesh.vertices
  let inclusion := identified.cellMap cell
  have mapped : assembly.triangulation.faces face =
      VertexSewing.OrientedTriangle.map inclusion (mesh.triangulation.faces native) :=
    (assembly.faces_eq face).trans
      ((congrArg (fun mesh' : Triangulation vertices.count mesh.triangles.length =>
        mesh'.faces native) (meshes.get_eq cell)).trans (mesh.triangulation.map_faces inclusion native))
  have found := Eq.mp (congrArg (fun triangle => CornerWalks.OrientedTriangle.ContainsVertex triangle vertex)
    mapped) inside
  let localCorner := CornerWalks.OrientedTriangle.ContainsVertex.preimage inclusion
    (mesh.triangulation.faces native) vertex found
  have reading : original.coordinate localCorner.1 = vertices.coordinate vertex :=
    (identified.cellMap_coordinate cell localCorner.1).trans (congrArg vertices.coordinate localCorner.2.val)
  have member : vertices.coordinate vertex ∈ original.coordinates := reading ▸ original.coordinate_mem localCorner.1
  exact ⟨member, (original.cachedAt _ member).1,
    (identified.mem_pointFibre_iff_cellMap cell _ member vertex).mpr ⟨rfl, ⟨localCorner.1, localCorner.2.val⟩⟩⟩

/-- An exact decoded cell and its local leaf position re-embed the original global face. -/
private theorem recover_position (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (index : Fin assembly.count) (reading : (assembly.decode index).1 = cell) :
    ∃ native : FaceIndex (coordinates.get cell),
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) native) = index := by
  cases reading
  let cell := (assembly.decode index).1
  let mesh := refined.mesh cell
  let saved := coordinates.get cell
  let localIndex := assembly.localIndex index
  exact ⟨Mesh.Coordinates.decode mesh saved localIndex,
    (congrArg (assembly.encode cell) (Mesh.Coordinates.encode_decode mesh saved localIndex)).trans
      (Refinement.Coordinates.recover_source refined assembly index)⟩

/-- Every pair of original fine ordinary faces incident to one vertex connects at that same labelled corner.

The exact face decoder retains the original coarse cells. Their Cartesian
contact supplies up to two regular-cell side moves around the coordinate.
Each move uses its original paid bounded exterior seam. Within a cell the
walk uses its original paid interior sides and quadrilateral diagonals.
-/
public theorem vertex_connection (assembly : Incidence meshes) (internal : coordinates.InternalContacts)
    (contacts : Sewing.Contacts sewing coordinates retained) :
    Nonempty (CornerWalks.VertexConnection assembly.triangulation.faces) := by
  let table := assembly.triangulation.faces
  apply CornerWalks.connection_exists table
  intro vertex first last firstAt lastAt
  let point := vertices.coordinate vertex
  let firstCell := (assembly.decode first).1
  let lastCell := (assembly.decode last).1
  let Present (index : Fin assembly.count) := CornerWalks.OrientedTriangle.ContainsVertex (table index) vertex
  let Walk (start finish : Fin assembly.count) :=
    {walk : DualWalk table start finish // DualWalk.AtVertex vertex walk}
  obtain ⟨_, firstInside, _⟩ := assembly.corner_fibre vertex first firstAt
  obtain ⟨_, lastInside, _⟩ := assembly.corner_fibre vertex last lastAt
  obtain ⟨middle, firstStep, lastStep⟩ := faces.regular_vertex_steps point firstCell lastCell firstInside lastInside
  have within (cell : Fin faces.regulars.length) (start finish : Fin assembly.count)
      (startCell : (assembly.decode start).1 = cell) (finishCell : (assembly.decode finish).1 = cell)
      (startAt : Present start) (finishAt : Present finish) : Nonempty (Walk start finish) := by
    obtain ⟨startPosition, startRead⟩ := assembly.recover_position coordinates cell start startCell
    obtain ⟨finishPosition, finishRead⟩ := assembly.recover_position coordinates cell finish finishCell
    have found := assembly.cell_vertex_path coordinates internal cell startPosition finishPosition vertex
      (Eq.mpr (congrArg Present startRead) startAt) (Eq.mpr (congrArg Present finishRead) finishAt)
    exact Eq.mp (congrArg₂ (fun a b => Nonempty (Walk a b)) startRead finishRead) found
  let Reached (cell : Fin faces.regulars.length) :=
    ∃ index : Fin assembly.count, (assembly.decode index).1 = cell ∧ Present index ∧ Nonempty (Walk first index)
  have advance (sourceCell targetCell : Fin faces.regulars.length)
      (step : faces.GridVertexStep point sourceCell targetCell)
      (reached : Reached sourceCell) : Reached targetCell := by
    rcases step with same | ⟨side, onSide, endpoints⟩
    · exact same ▸ reached
    · obtain ⟨index, original, atIndex, ⟨walk⟩⟩ := reached
      obtain ⟨member, _, inFibre⟩ := assembly.corner_fibre vertex index atIndex
      let At (cell : Fin faces.regulars.length) :=
        ∃ member : point ∈ (refined.mesh cell).vertices.coordinates,
          vertex ∈ identified.pointFibre cell point member
      obtain ⟨selected, fixed⟩ := Eq.mp (congrArg At original)
        (show At (assembly.decode index).1 from ⟨member, inFibre⟩)
      have matching := Sewing.Vertices.matches_of_endpoints side
        (faces.regularAt sourceCell).cell.box (faces.regularAt targetCell).cell.box endpoints
      obtain ⟨before, after, beforeCell, afterCell, beforeAt, afterAt, ⟨seam⟩⟩ :=
        assembly.exterior_vertex_crossing contacts sourceCell targetCell side vertex onSide matching selected fixed
      obtain ⟨localWalk⟩ := within sourceCell index before original beforeCell atIndex beforeAt
      exact ⟨after, afterCell, afterAt,
        ⟨⟨walk.val.append (localWalk.val.append seam.val),
          walk.property.append (localWalk.property.append seam.property)⟩⟩⟩
  have initial : Reached firstCell := ⟨first, rfl, firstAt, ⟨⟨.nil first, trivial⟩⟩⟩
  obtain ⟨index, cellRead, atIndex, ⟨walk⟩⟩ :=
    advance middle lastCell lastStep (advance firstCell middle firstStep initial)
  obtain ⟨tail⟩ := within lastCell index last cellRead rfl atIndex lastAt
  exact ⟨⟨walk.val.append tail.val, walk.property.append tail.property⟩⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
