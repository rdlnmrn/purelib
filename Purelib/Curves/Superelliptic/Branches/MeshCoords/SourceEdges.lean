module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.RootIsolation.Power.MeshCoords.Sides
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Fin.Family
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic

/-! Original signed edges on the assembled ordinary triangle table. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open SewnPrimitiveFaces (corner corner_map)
open PrimitiveSewing (PrimitiveValues)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

namespace Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence sizeAt)

variable (refined : Refinement cells chosenDepth) {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Decode the exact original cell, leaf, sheet and half of a retained ordinary source edge.

Both decoders read the existing bounded face indices. The edge's ordered
corners stay in the original `SourceEdge` used by the source query.
-/
@[expose] def sourcePosition (retained : Coordinates refined)
    (assembly : Incidence meshes) (source : SourceEdge assembly.count) :
    (cell : Fin faces.regulars.length) × Mesh.Coordinates.FaceIndex (retained.get cell) :=
  let cell := (assembly.decode source.source).1
  ⟨cell, Mesh.Coordinates.decode (refined.mesh cell) (retained.get cell) (assembly.localIndex source.source)⟩

/-- Re-embedding a decoded local occurrence recovers the identical assembled face index. -/
public theorem recover_source (assembly : Incidence meshes)
    (index : Fin assembly.count) : assembly.encode (assembly.decode index).1 (assembly.localIndex index) = index := by
  let position := assembly.decode index
  let sizes := sizeAt assembly.sizes
  have localRead : Fin.cast (assembly.sizes_eq position.1).symm (assembly.localIndex index) = position.2 :=
    Fin.ext rfl
  change Fin.cast assembly.count_eq.symm
    (Fin.Family.encode faces.regulars.length sizes
      ⟨position.1, Fin.cast (assembly.sizes_eq position.1).symm (assembly.localIndex index)⟩) = index
  rewrite [localRead]
  exact (congrArg (Fin.cast assembly.count_eq.symm)
    (Fin.Family.encode_decode faces.regulars.length sizes (Fin.cast assembly.count_eq index))).trans (Fin.ext rfl)

/-- The decoded cell and native leaf position re-encode to the source's original bounded triangle. -/
theorem sourcePosition_index (retained : Coordinates refined)
    (assembly : Incidence meshes) (source : SourceEdge assembly.count) :
    let selected := sourcePosition refined retained assembly source
    assembly.encode selected.1 (Mesh.Coordinates.encode (refined.mesh selected.1) (retained.get selected.1)
      selected.2) = source.source :=
  let cell := (assembly.decode source.source).1
  (congrArg (assembly.encode cell) (Mesh.Coordinates.encode_decode (refined.mesh cell) (retained.get cell)
    (assembly.localIndex source.source))).trans (recover_source refined assembly source.source)

/-- The original whole-face query at the retained source's signed triangle clocks.

The source index determines the original cell, lifted leaf, sheet and
half. The two clocks use the same ordered corner pair as the input edge.
-/
@[expose] def SourceQuery (retained : Coordinates refined)
    (assembly : Incidence meshes) (source : SourceEdge assembly.count)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  FaceQuery refined retained assembly source.source (source.clocks time).1 (source.clocks time).2
    (source.clocks_unit unit).1 (source.clocks_unit unit).2

/-- Prepare the same original face query at the retained ordered source clocks. -/
def prepareSource (retained : Coordinates refined)
    (assembly : Incidence meshes) (source : SourceEdge assembly.count)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : SourceQuery refined retained assembly source time unit :=
  let clock := source.clocks time
  let inside := source.clocks_unit unit
  prepareFace refined retained assembly source.source clock.1 clock.2 inside.1 inside.2

/-- The actual stored leaf position in a source query reads the identical original bounded triangle. -/
theorem sourceQuery_position_index {retained : Coordinates refined}
    {assembly : Incidence meshes} {source : SourceEdge assembly.count}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (query : SourceQuery refined retained assembly source time unit) :
    let cell := (assembly.decode source.source).1
    assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (retained.get cell) query.position) =
      source.source :=
  (congrArg (assembly.encode (assembly.decode source.source).1) query.position_eq).trans
    (recover_source refined assembly source.source)

/-- Each sample of the original source query reads the directed affine span of the projected original corners.

The same original lifted triangle supplies its three exact coordinates.
The stored cell map transports those coordinates to the common vertex
bank, while the two ordered corners determine the signed clock.
-/
theorem source_input_sample {retained : Coordinates refined}
    {assembly : Incidence meshes} {source : SourceEdge assembly.count}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (query : SourceQuery refined retained assembly source time unit) (stage : Nat) :
    let projected := source.project assembly.triangulation.faces
    query.get.input.sample stage = Affine.line (vertices.coordinate projected.start)
      (vertices.coordinate projected.finish - vertices.coordinate projected.start) time := by
  let cell := (assembly.decode source.source).1
  let mesh := refined.mesh cell
  let position := query.position
  let localTriangle := (((retained.get cell).leaf mesh position.1).2.quadrilateralAt position.2.1).face position.2.2
  let original := assembly.triangulation.faces source.source
  let selected := source.project assembly.triangulation.faces
  let cornerValue (index : Fin 3) := vertices.coordinate (corner original index)
  let values : PrimitiveValues 3 := vectorOfFn cornerValue
  have parent : original = VertexSewing.OrientedTriangle.map (identified.cellMap cell) localTriangle :=
    triangle_eq refined retained assembly source.source (source.clocks time).1 (source.clocks time).2
      (source.clocks_unit unit).1 (source.clocks_unit unit).2 query
  have cornerRead (index : Fin 3) : mesh.vertices.coordinate (corner localTriangle index) = values index :=
    let mapped := (congrArg (fun triangle : Stokes.OrientedTriangle vertices.count => corner triangle index)
      parent).trans (corner_map (identified.cellMap cell) localTriangle index)
    (identified.cellMap_coordinate cell (corner localTriangle index)).trans
      ((congrArg vertices.coordinate mapped).symm.trans (vectorOfFn_apply cornerValue index).symm)
  have firstRead : mesh.vertices.coordinate localTriangle.first = values 0 := cornerRead 0
  have secondRead : mesh.vertices.coordinate localTriangle.second = values 1 := cornerRead 1
  have thirdRead : mesh.vertices.coordinate localTriangle.third = values 2 := cornerRead 2
  let outer := (source.clocks time).1
  let inner := (source.clocks time).2
  have point := query.get.input_sample stage
  change query.get.input.sample stage = Affine.Triangle.point (mesh.vertices.coordinate localTriangle.first)
    (mesh.vertices.coordinate localTriangle.second) (mesh.vertices.coordinate localTriangle.third) outer inner at point
  have read : Affine.Triangle.point (mesh.vertices.coordinate localTriangle.first)
      (mesh.vertices.coordinate localTriangle.second) (mesh.vertices.coordinate localTriangle.third) outer inner =
        Affine.Triangle.point (values 0) (values 1) (values 2) outer inner :=
    (congrArg (fun first : Canonical => Affine.Triangle.point first (mesh.vertices.coordinate localTriangle.second)
      (mesh.vertices.coordinate localTriangle.third) outer inner) firstRead).trans
      ((congrArg (fun second : Canonical => Affine.Triangle.point (values 0) second
        (mesh.vertices.coordinate localTriangle.third) outer inner) secondRead).trans
        (congrArg (fun third : Canonical => Affine.Triangle.point (values 0) (values 1) third outer inner) thirdRead))
  have startRead : values source.first = vertices.coordinate selected.start := vectorOfFn_apply _ source.first
  have finishRead : values source.last = vertices.coordinate selected.finish := vectorOfFn_apply _ source.last
  exact (point.trans (read.trans (source.clocks_span values time))).trans
    (congrArg₂ (fun start finish : Canonical => Affine.line start (finish - start) time) startRead finishRead)

set_option cleanup.letToHave false in
/-- Read the original ordinary source point inside the retained grid ambient, at every stage.

The supplied original query selects its own native leaf at its actual
directed face clocks. The leaf and grid cell retain both box inclusions.
-/
public theorem source_input_inside_ambient {retained : Coordinates refined}
    {assembly : Incidence meshes} {source : SourceEdge assembly.count}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (query : SourceQuery refined retained assembly source time unit) (stage : Nat) :
    bank.ambient.Contains (query.get.input.sample stage) := by
  let cell := (assembly.decode source.source).1
  let mesh := refined.mesh cell
  let coordinates := retained.get cell
  let leaf := coordinates.leaf mesh query.position.1
  let gridCell := (faces.regularAt cell).cell
  have included := Geometry.Rectangle.Partition.PreparedBoxPartitions.cells_refine _
    gridCell.box leaf.1.property
  exact gridCell.box_refines.contains (included.contains (query.get.input_inside stage))

/-- The original ordered contact queries read the same base point at their two opposite clocks.

The contact's certified projected reversal determines the clock relation.
Each query retains its own original lifted triangle and root program.
-/
theorem contact_input_eq {retained : Coordinates refined}
    {assembly : Incidence meshes}
    (contact : SourceContact assembly.triangulation.faces)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1} {reverseUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1}
    (first : SourceQuery refined retained assembly contact.left time unit)
    (last : SourceQuery refined retained assembly contact.right (1 - time) reverseUnit)
    (firstStage lastStage : Nat) : first.get.input.sample firstStage = last.get.input.sample lastStage := by
  let left := contact.left.project assembly.triangulation.faces
  have reverseRead := congrArg (fun edge : Stokes.OrientedEdge vertices.count =>
    Affine.line (vertices.coordinate edge.start) (vertices.coordinate edge.finish - vertices.coordinate edge.start)
      (1 - time)) contact.opposite
  have lastRead := (source_input_sample refined last lastStage).trans
    (reverseRead.trans (Affine.Segment.line_reverse (vertices.coordinate left.start)
      (vertices.coordinate left.finish) time))
  exact (source_input_sample refined first firstStage).trans lastRead.symm

/-- The native ordered side corners give the existing signed whole-face clocks.

The closing side's reversed outer clock uses the same rational identity
as reversing the original parameter twice.
-/
theorem sideCorners_clocks (side : Fin 4) (reversed : Bool) (time : Fraction.Rational) :
    let corners := Mesh.Coordinates.sideCorners side reversed
    SourceEdge.cornerClocks corners.1 corners.2 time =
      (Mesh.Coordinates.sideOuter side reversed time, Mesh.Coordinates.sideInner side reversed time) := by
  match side with
  | ⟨0, _⟩ => cases reversed <;> rfl
  | ⟨1, _⟩ => cases reversed <;> rfl
  | ⟨2, _⟩ => cases reversed <;> rfl
  | ⟨3, _⟩ =>
    cases reversed with
    | false => rfl
    | true =>
      exact congrArg (fun outer : Fraction.Rational => (outer, 1))
        (show time = 1 - (1 - time) by ring1)
  | ⟨value + 4, bound⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 value) bound)

/-- Embed a saved ordinary host with its original triangle occurrence and ordered corners.

The assembly embeds the host's stored local position. Its corner pair comes
from the same retained owner, so signed point requests need no new face search.
-/
@[expose] def sourceOfHost (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) : SourceEdge assembly.count :=
  ⟨assembly.encode cell host.owner.position, host.owner.first, host.owner.last⟩

/-- The embedded source projects to the original signed host under the common vertex map. -/
theorem sourceOfHost_project (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    (sourceOfHost refined assembly cell host).project assembly.triangulation.faces =
      VertexSewing.OrientedEdge.map (identified.cellMap cell) host.edge := by
  let mesh := refined.mesh cell
  let labels := identified.cellMap cell
  let owner := host.owner
  let triangle := mesh.triangles[owner.position.val]'owner.position.isLt
  have mapped : assembly.triangulation.faces (assembly.encode cell owner.position) =
      VertexSewing.OrientedTriangle.map labels triangle :=
    (assembly.faces_encode cell owner.position).trans
      ((congrArg (fun value => value.faces owner.position) (meshes.get_eq cell)).trans
        ((mesh.triangulation.map_faces labels owner.position).trans
          (congrArg (VertexSewing.OrientedTriangle.map labels) (mesh.faces_eq owner.position))))
  have read (index : Fin 3) :=
    (congrArg (fun value => corner value index) mapped).trans (corner_map labels triangle index)
  exact congrArg₂ Stokes.OrientedEdge.mk
    ((read owner.first).trans (congrArg labels owner.start_eq))
    ((read owner.last).trans (congrArg labels owner.finish_eq))

/-- The actual source query reads the original host span at its signed clock in every sample.

The ordinary face query retains its own lifted inverse samples. Its base
reading uses the same two local mesh vertices as the cap-side host path.
-/
theorem sourceOfHost_input_sample {retained : Coordinates refined}
    {assembly : Incidence meshes} {cell : Fin faces.regulars.length}
    {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    {host : LiftedWord.HostEntry (refined.mesh cell) edge}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (query : SourceQuery refined retained assembly (sourceOfHost refined assembly cell host) time unit)
    (stage : Nat) :
    let coordinates := (refined.mesh cell).vertices.coordinate
    query.get.input.sample stage =
      Affine.line (coordinates host.edge.start) (coordinates host.edge.finish - coordinates host.edge.start) time :=
  let line := fun start finish : Canonical => Affine.line start (finish - start) time
  let read := fun edge : Stokes.OrientedEdge vertices.count =>
    line (vertices.coordinate edge.start) (vertices.coordinate edge.finish)
  (source_input_sample refined query stage).trans
    ((congrArg read (sourceOfHost_project refined assembly cell host)).trans
      (congrArg₂ line (identified.cellMap_coordinate cell host.edge.start).symm
        (identified.cellMap_coordinate cell host.edge.finish).symm))

end Coordinates

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
