module

public import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank.Clearance.Refinement
public import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Data.List.Append
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Normalization.ContinuedInverseRoot
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.Riemann.Meshes.GridLiftedMesh

/-! # Related lifted grids retaining the old root-frame and connection prefix

The original lifted grid and cut remain separate inputs. The related framed
bank comes from the supplied whole-clearance preparation. New frames extend
the old complete frame bank, and new edges extend its actual connection
prefix. Only absent entries execute new original root-frame/edge work.
-/

public section

namespace Purelib.Riemann.Meshes.LiftedPuncturedGrid

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation (Data)
open Purelib.Curves.Hyperelliptic.Branches.BranchCellBank (ClearancePreparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Polynomial.Geometry.Grid
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.RootIsolation.SquareRoot.Grid
open Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices (VertexBank)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {branches : Data curve}
    {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
    (original : LiftedPuncturedGrid base)
    {patches : List (ContinuedNeighborhood curve.polynomial count)}
    (prepared : ClearancePreparation base.bank.toBranchCellBank patches)
    {additional : List (FromStates.BranchState curve.polynomial (Cuts.Ambient curve))}

/-- Transport the original coordinate inclusion to a GIVEN once-built related framed grid. -/
theorem related_included
    (related : prepared.FramedRefinement base.bank.frame additional)
    (fineBase : FramedPuncturedGrid curve branches higher)
    (factory : fineBase = FramedPuncturedGrid.ofBank related.fine) :
    Extension.CoordinateInclusion base.bank.grid fineBase.bank.grid :=
  Eq.mpr (congrArg (fun grid => Extension.CoordinateInclusion base.bank.grid grid)
    (congrArg (fun value : FramedPuncturedGrid curve branches higher => value.bank.grid) factory))
    related.included

set_option genInjectivity false in
/-- Exact factory identities tying every retained cache of a clearance refinement to its canonical builder. -/
structure ClearanceRefinementLaws
    (additional : List (FromStates.BranchState curve.polynomial (Cuts.Ambient curve)))
    (related : prepared.FramedRefinement base.bank.frame additional)
    (fineBase : FramedPuncturedGrid curve branches higher)
    (vertices : VertexBank fineBase.bank.grid)
    (frames : RootFrames fineBase.bank.grid)
    (edges : RootEdgeBank frames)
    (fine : LiftedPuncturedGrid fineBase) : Prop where
  /-- The related refinement is the exact clearance-preparation factory result. -/
  related_eq : related = prepared.refineFramed base.bank.frame additional
  /-- The related framed grid is built directly from the refined bank. -/
  fineBase_eq : fineBase = FramedPuncturedGrid.ofBank related.fine
  /-- The vertex bank is the exact grid-vertex factory on the related grid. -/
  vertices_eq : vertices = VertexBank.build fineBase.bank.grid
  /-- The frame bank extends the original frames with an empty appended list. -/
  frames_eq : frames = (original.frames.appendEntries []).extend fineBase.bank.grid
  /-- The edge bank extends the original edge bank across the retained frame extension. -/
  edges_eq : edges = original.edges.extend frames [] frames_eq
    (fun _ member => (related_included prepared related fineBase fineBase_eq).vertex member)
  /-- The whole actual lifted grid retains exactly its original supplied component caches. -/
  fine_eq : fine = {
    vertices := vertices
    frames := frames
    edges := edges
    mesh := GridLiftedMesh.LiftedMesh.build vertices edges fineBase.faces }

set_option genInjectivity false in
/-- Related bank/base and original extended root caches with their complete actual factories.

The appended frame list is literally empty. Old frames and connection rows
stay first, and every new vertex/edge is constructed only by the existing
missing-entry extension operations. The final mesh uses those exact caches.
-/
structure ClearanceRefinement
    (additional : List (FromStates.BranchState curve.polynomial (Cuts.Ambient curve)) := []) : Type _ where
  /-- The related framed-bank refinement produced by the clearance preparation. -/
  related : prepared.FramedRefinement base.bank.frame additional
  /-- The actual related framed punctured grid cache. -/
  fineBase : FramedPuncturedGrid curve branches higher
  /-- The lifted vertex bank on the related framed grid. -/
  vertices : VertexBank fineBase.bank.grid
  /-- The exact original-prefix frame extension retained by this construction. -/
  frames : RootFrames fineBase.bank.grid
  /-- The extended root-edge bank on the retained frame extension. -/
  edges : RootEdgeBank frames
  /-- The actual once-built related lifted punctured grid. -/
  fine : LiftedPuncturedGrid fineBase
  /-- The exact factory equations relating all retained refinement caches. -/
  laws : ClearanceRefinementLaws original prepared additional related fineBase vertices frames edges fine

/-- Construct one related lifted grid while retaining the SAME old square-root frames and connections.

The clearance preparation and original lifted bank are given caches. One
related framed-bank run and face classification precede one frame extension,
one edge extension and one lifted mesh. No original bank, isolation result,
Point or source query is reconstructed. Missing new frames and edges remain
real finite operations of the original extension algorithms.
-/
def refineClearance
    (additional : List (FromStates.BranchState curve.polynomial (Cuts.Ambient curve)) := []) :
    ClearanceRefinement original prepared additional :=
  let related := prepared.refineFramed base.bank.frame additional
  let fineBase := FramedPuncturedGrid.ofBank related.fine
  let vertices := VertexBank.build fineBase.bank.grid
  let frames := (original.frames.appendEntries []).extend fineBase.bank.grid
  let included := related_included prepared related fineBase rfl
  let edges := original.edges.extend frames [] rfl (fun _ member => included.vertex member)
  let mesh := GridLiftedMesh.LiftedMesh.build vertices edges fineBase.faces
  let fine : LiftedPuncturedGrid fineBase := ⟨vertices, frames, edges, mesh⟩
  ⟨related, fineBase, vertices, frames, edges, fine, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

namespace ClearanceRefinement

variable {original prepared} (retained : ClearanceRefinement original prepared additional)

/-- The related refinement is the exact clearance-preparation factory result. -/
theorem related_eq : retained.related = prepared.refineFramed base.bank.frame additional :=
  retained.laws.related_eq

/-- The related framed grid is built directly from the refined bank. -/
theorem fineBase_eq : retained.fineBase = FramedPuncturedGrid.ofBank retained.related.fine :=
  retained.laws.fineBase_eq

/-- The vertex bank is the exact grid-vertex factory on the related grid. -/
theorem vertices_eq : retained.vertices = VertexBank.build retained.fineBase.bank.grid :=
  retained.laws.vertices_eq

/-- The frame bank extends the original frames with an empty appended list. -/
theorem frames_eq : retained.frames = (original.frames.appendEntries []).extend retained.fineBase.bank.grid :=
  retained.laws.frames_eq

/-- The edge bank extends the original edge bank across the retained frame extension. -/
theorem edges_eq : retained.edges = original.edges.extend retained.frames [] retained.frames_eq
    (fun _ member =>
      (related_included prepared retained.related retained.fineBase retained.fineBase_eq).vertex member) :=
  retained.laws.edges_eq

/-- The whole actual lifted grid retains exactly its original supplied component caches. -/
theorem fine_eq : retained.fine = {
    vertices := retained.vertices
    frames := retained.frames
    edges := retained.edges
    mesh := GridLiftedMesh.LiftedMesh.build retained.vertices retained.edges retained.fineBase.faces } :=
  retained.laws.fine_eq

/-- The actual lifted grid reads the SAME complete retained frame-extension cache. -/
theorem fine_frames : retained.fine.frames = retained.frames :=
  congrArg (fun value : LiftedPuncturedGrid retained.fineBase => value.frames) retained.fine_eq

/-- The original bank-grid coordinates include in this SAME actual related grid. -/
theorem included : Extension.CoordinateInclusion base.bank.grid retained.fineBase.bank.grid :=
  related_included prepared retained.related retained.fineBase retained.fineBase_eq

/-- The supplied additional state axes belong to this same original frame-and-edge extension. -/
theorem added_included : Extension.CoordinateInclusion (FromStates.ofStates additional) retained.fineBase.bank.grid :=
  Eq.mpr (congrArg (fun value : FramedPuncturedGrid curve branches higher =>
    Extension.CoordinateInclusion (FromStates.ofStates additional) value.bank.grid) retained.fineBase_eq)
    retained.related.added_included

/-- Every old grid vertex reads its whole SAME original square-root frame after extension. -/
theorem frameAt (point : Canonical)
    (member : FromStates.ContainsVertex base.bank.grid point) :
    retained.frames.frameAt point (retained.included.vertex member) = original.frames.frameAt point member :=
  (congrArg (fun frames : RootFrames retained.fineBase.bank.grid =>
    frames.frameAt point (retained.included.vertex member)) retained.frames_eq).trans
    (((original.frames.appendEntries []).extend_frameAt retained.fineBase.bank.grid
      point (retained.included.vertex member) member).trans
      (original.frames.appendEntries_frameAt [] point member))

/-- The complete retained old frame-entry list is the actual ordered prefix of the new frame bank. -/
theorem frame_entries : retained.frames.entries.take original.frames.entries.length = original.frames.entries := by
  have oldEntries := (original.frames.appendEntries_entries []).trans
    (Append.append_nil original.frames.entries)
  have result := (original.frames.appendEntries []).extend_take_entries retained.fineBase.bank.grid
  have transported := congrArg₂ (fun entries size => entries.take size)
    (congrArg (fun frames : RootFrames retained.fineBase.bank.grid => frames.entries)
      retained.frames_eq) (congrArg List.length oldEntries.symm)
  exact transported.trans (result.trans oldEntries)

/-- The actual extended edge list retains the COMPLETE reframed original prefix before new edge operations. -/
theorem edge_entries : retained.edges.entries =
    original.edges.reframeEntries retained.frames [] retained.frames_eq
      (fun _ member => retained.included.vertex member) ++
    RootEdgeBank.missingEntries retained.frames
      ((original.edges.reframeEntries retained.frames [] retained.frames_eq
        (fun _ member => retained.included.vertex member)).map RootEdgeBank.RootEdgeEntry.key) :=
  (congrArg (fun edges : RootEdgeBank retained.frames => edges.entries) retained.edges_eq).trans
    (original.edges.extend_entries retained.frames [] retained.frames_eq
      (fun _ member => retained.included.vertex member))

/-- The whole original entry prefix is the SAME retained original map at the derived frame equalities. -/
theorem original_entries :
    original.edges.reframeEntries retained.frames [] retained.frames_eq
      (fun _ member => retained.included.vertex member) =
    original.edges.entries.map (RootEdgeBank.RootEdgeEntry.reframe retained.frames
      (fun _ member => retained.included.vertex member) (fun point member => retained.frameAt point member)) :=
  original.edges.reframeEntries_eq retained.frames [] retained.frames_eq
    (fun _ member => retained.included.vertex member) (fun point member => retained.frameAt point member)

/-- Transporting an original cached connection retains both directions, original traces, selections and row data. -/
theorem original_connection (entry : RootEdgeBank.RootEdgeEntry original.frames) :
    HEq (RootEdgeBank.RootEdgeEntry.reframe retained.frames
      (fun _ member => retained.included.vertex member) (fun point member => retained.frameAt point member)
      entry).connection entry.connection :=
  RootEdgeBank.RootEdgeEntry.reframe_connection_heq retained.frames
    (fun _ member => retained.included.vertex member) (fun point member => retained.frameAt point member) entry

/-- Every original ordered edge key survives whole-connection transport unchanged. -/
theorem original_edge_keys :
    (original.edges.reframeEntries retained.frames [] retained.frames_eq
      (fun _ member => retained.included.vertex member)).map RootEdgeBank.RootEdgeEntry.key =
      original.edges.entries.map RootEdgeBank.RootEdgeEntry.key :=
  original.edges.reframeEntries_keys retained.frames [] retained.frames_eq
    (fun _ member => retained.included.vertex member)

end ClearanceRefinement

end Purelib.Riemann.Meshes.LiftedPuncturedGrid

end
