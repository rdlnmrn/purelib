module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafDual
import Purelib.Data.List.Map
import Purelib.Data.List.Prefix.Take
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The original exterior, dyadic and diagonal contact occurrences of the ordinary atlas -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)
open SewnPrimitiveFaces (corner)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Refinement.Coordinates refined} {retained : Coordinates sewing coordinates}

/-- The original two signed diagonal sides of one retained lifted quadrilateral. -/
public def diagonalContact (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (row : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    SourceContact assembly.triangulation.faces := by
  let mesh := refined.mesh cell
  let coords := coordinates.get cell
  let quad := (coords.leaf mesh row).2.quadrilateralAt sheet
  let localIndex (half : Fin 2) := Mesh.Coordinates.encode mesh coords ⟨row, sheet, half⟩
  let map := identified.cellMap cell
  let first : SourceEdge assembly.count := ⟨assembly.encode cell (localIndex 0), 2, 0⟩
  let last : SourceEdge assembly.count := ⟨assembly.encode cell (localIndex 1), 0, 1⟩
  have original (half : Fin 2) :
      assembly.triangulation.faces (assembly.encode cell (localIndex half)) =
        VertexSewing.OrientedTriangle.map map (quad.face half) :=
    (assembly.faces_encode cell (localIndex half)).trans
      ((congrArg (fun value : Triangulation vertices.count mesh.triangles.length =>
        value.faces (localIndex half)) (meshes.get_eq cell)).trans
          ((mesh.triangulation.map_faces map (localIndex half)).trans
            (congrArg (VertexSewing.OrientedTriangle.map map)
              (Mesh.Coordinates.face_encode mesh coords ⟨row, sheet, half⟩))))
  have initial : first.project assembly.triangulation.faces = (⟨map quad.third, map quad.first⟩ :
      OrientedEdge vertices.count) :=
    congrArg (fun triangle => (⟨corner triangle 2, corner triangle 0⟩ : OrientedEdge vertices.count)) (original 0)
  have final : last.project assembly.triangulation.faces = (⟨map quad.first, map quad.third⟩ :
      OrientedEdge vertices.count) :=
    congrArg (fun triangle => (⟨corner triangle 0, corner triangle 1⟩ : OrientedEdge vertices.count)) (original 1)
  exact ⟨first, last, final.trans (congrArg OrientedEdge.reverse initial).symm⟩

/-- A key of the original ordinary atlas, retaining the selected contact and its incoming sheet.

An exterior key indexes the saved canonical exterior bank. A local key
keeps its cell and indexes either its own dyadic contact or its own
retained leaf diagonal. The sheet is read separately in each case.
-/
public abbrev NativeKey (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) :=
  (Fin contacts.count × Fin degree.value) ⊕
    ((cell : Fin faces.regulars.length) ×
      (Fin (internal.get cell).geometry.pairs.length ⊕ Fin (coordinates.get cell).count) × Fin degree.value)

/-- Read one identified contact directly from its original indexed owner. -/
public def nativeContact (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) (assembly : Incidence meshes)
    (key : NativeKey contacts internal) : SourceContact assembly.triangulation.faces :=
  match key with
  | .inl (slot, sheet) => (contacts.get slot).sourceContact assembly sheet
  | .inr ⟨cell, .inl slot, sheet⟩ =>
      assembly.internalLeafSourceContact coordinates cell ((internal.get cell).get slot).2 sheet
  | .inr ⟨cell, .inr leaf, sheet⟩ => diagonalContact assembly coordinates cell leaf sheet

/-- A cached contact retains both its original key and the exact signed occurrence read by that key. -/
public abbrev NativeEntry (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) (assembly : Incidence meshes) :=
  (key : NativeKey contacts internal) ×
    {source : SourceContact assembly.triangulation.faces // source = contacts.nativeContact internal assembly key}

/-- Materialize a bounded prefix of the original ordinary contacts for finite path lookup.

The exterior contacts retain their original row order. Each local cell
then contributes its saved dyadic contacts and diagonals in that order.
Every row retains its own increasing bounded sheet enumeration.
-/
public def nativeEntries (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) (assembly : Incidence meshes) (budget : Nat) :
    {entries : List (NativeEntry contacts internal assembly) // entries.length ≤ budget} :=
  let keys : List (NativeKey contacts internal) :=
    (List.ofFn fun slot : Fin contacts.count =>
      List.ofFn fun sheet : Fin degree.value => Sum.inl (slot, sheet)).flatten ++
    (List.ofFn fun cell : Fin faces.regulars.length =>
      (List.ofFn fun slot : Fin (internal.get cell).geometry.pairs.length =>
        List.ofFn fun sheet : Fin degree.value => Sum.inr ⟨cell, .inl slot, sheet⟩).flatten ++
      (List.ofFn fun leaf : Fin (coordinates.get cell).count =>
        List.ofFn fun sheet : Fin degree.value => Sum.inr ⟨cell, .inr leaf, sheet⟩).flatten).flatten
  let checked := keys.take budget
  let read (key : NativeKey contacts internal) : NativeEntry contacts internal assembly :=
    let source := contacts.nativeContact internal assembly key
    ⟨key, source, rfl⟩
  ⟨checked.map read, (Map.length_map read checked).trans_le (Prefix.Take.length_take_le keys budget)⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
