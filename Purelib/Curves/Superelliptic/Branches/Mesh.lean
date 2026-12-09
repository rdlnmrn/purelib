module

public import Purelib.Geometry.Rectangle.Partition.Mesh
public import Purelib.Curves.Superelliptic.Branches.Punctures.Boundary
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
public import Purelib.Data.Vector.Dependent
public import Purelib.RootIsolation.Power.Mesh.Sewing
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.LiftedVertices
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Mesh.Refinement
import Purelib.Data.Nat.Subtraction
import Purelib.Data.List.Pairwise
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk

/-!
# Coordinate meshes and power-sheet preparations of ordinary affine cells

The shared rectangular mesh retains the same original punctured-face owner,
ordinary parent cells and dyadic leaves. Their original polynomial margins
restrict to each retained leaf. Incidence cancellation reads the original
enclosing walk and every inward branch-hole loop with their actual signs.
The materialized cell bank retains every original numerical preparation,
grid comparison and uniform-depth lifted refinement with its cached moves.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Geometry
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Data.Vector (DependentVector)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace RegularFace

/-- One original regular face's retained budget, input mesh and constructed grid-to-cell comparison.

The original face and grid edge bank remain parameters. The exact dependent
view keeps the original numerical budget and mesh, together with the actual
cache-preserving refinement and all four constructed side comparisons.
-/
@[expose] def PreparedMesh (face : RegularFace bank) {degree : Nat.Positive.RootDegree}
    {frames : Power.Grid.FrameBank bank.grid degree} (edges : Power.Grid.EdgeBank frames) : Type 1 :=
  Sigma.{0, 1} fun budget : Region.Budget face.cell face.clearance degree =>
  Sigma.{1, 1} fun original : budget.Mesh => Power.Grid.EdgeBank.CellComparison edges face.member budget original

/-- Construct the original regular face's lifted cell refinement and all four cached grid-edge comparisons.

The retained face supplies its original cell, grid membership and positive
closed-box clearance. The same original grid frame and edge banks supply
all sheet labels and traces; depth, support and side agreement are built
internally from those retained owners. The supplied ambient value retains
its actual grid identity without repeating its construction.
-/
def compareGrid (face : RegularFace bank) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient)
    {degree : Nat.Positive.RootDegree} (_sameDegree : degree.value = sheets)
    (atLeastTwo : 2 ≤ degree.value) (frames : Power.Grid.FrameBank bank.grid degree)
    (edges : Power.Grid.EdgeBank frames) (same : edges = Power.Grid.EdgeBank.ofFrames frames atLeastTwo) :
    face.PreparedMesh edges :=
  let prepare := Eq.ndrec
    (motive := fun ambient => ∀ {grid : ClearGrid curve.polynomial ambient} {degree : Nat.Positive.RootDegree}
      (frames : Power.Grid.FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
      (edges : Power.Grid.EdgeBank frames) (_same : edges = Power.Grid.EdgeBank.ofFrames frames atLeastTwo)
      (cell : ClearGrid.Cell curve.polynomial ambient) (member : cell ∈ grid.cells)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box),
      Sigma.{0, 1} fun budget : Power.Frame.Preparation.Region.Budget cell clearance degree =>
      Sigma.{1, 1} fun original : budget.Mesh => Power.Grid.EdgeBank.CellComparison edges member budget original)
    (@Power.Grid.EdgeBank.CellComparison.ofCell curve.polynomial ambient) ambient_eq
  prepare frames atLeastTwo edges same face.cell face.member face.clearance

namespace PreparedMesh

variable {face : RegularFace bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}

/-- Read the same original numerical budget retained by a prepared regular face. -/
@[expose] def budget (prepared : face.PreparedMesh edges) : Region.Budget face.cell face.clearance degree := prepared.1

/-- Read the original input mesh retained alongside its constructed comparison. -/
@[expose] def original (prepared : face.PreparedMesh edges) : prepared.budget.Mesh := prepared.2.1

/-- Read the same materialized grid-to-cell comparison without preparing another cell. -/
@[expose] def comparison (prepared : face.PreparedMesh edges) :
    Power.Grid.EdgeBank.CellComparison edges face.member prepared.budget prepared.original := prepared.2.2

/-- Read the actual refined lifted mesh retained by the original comparison. -/
@[expose] def mesh (prepared : face.PreparedMesh edges) :
    Region.Budget.Mesh (prepared.budget.withDepthFloor prepared.comparison.floor) := prepared.comparison.mesh

/-- Read the numerical depth of that same actual refined cell mesh. -/
@[expose] def depth (prepared : face.PreparedMesh edges) : Nat :=
  (prepared.budget.withDepthFloor prepared.comparison.floor).depth

/-- The prepared cell keeps its original input mesh's exact cache-preserving refinement. -/
theorem mesh_eq (prepared : face.PreparedMesh edges) :
    prepared.mesh = prepared.original.withDepthFloor prepared.comparison.floor := prepared.comparison.mesh_eq

/-- Every original cached input coordinate remains present in the prepared cell's actual refined mesh. -/
theorem original_member (prepared : face.PreparedMesh edges) {point : Gaussian.Basic.Canonical}
    (member : point ∈ prepared.original.vertices.coordinates) : point ∈ prepared.mesh.vertices.coordinates :=
  prepared.mesh_eq.symm ▸ prepared.original.withDepthFloor_member prepared.comparison.floor member

/-- The prepared cell reads the complete original input fibre at every retained original coordinate. -/
theorem original_cachedAt (prepared : face.PreparedMesh edges) (point : Gaussian.Basic.Canonical)
    (member : point ∈ prepared.original.vertices.coordinates) :
    prepared.mesh.vertices.cachedAt point (prepared.original_member member) =
      prepared.original.vertices.cachedAt point member :=
  (Region.Budget.Vertices.cachedAt_congr (congrArg Region.Budget.Mesh.vertices prepared.mesh_eq) point
    (prepared.original_member member) (prepared.original.withDepthFloor_member prepared.comparison.floor member)).trans
      (prepared.original.withDepthFloor_cachedAt prepared.comparison.floor point member)

end PreparedMesh

/-- The original regular face's indexed grid boundary closes on every original sheet through its actual comparison. -/
theorem indexedBoundary_closed (face : RegularFace bank) {degree : Nat.Positive.RootDegree}
    (sameDegree : degree.value = sheets) (frames : Power.Grid.FrameBank bank.grid degree)
    {edges : Power.Grid.EdgeBank frames}
    {budget : Power.Frame.Preparation.Region.Budget face.cell face.clearance degree}
    {original : budget.Mesh} (comparison : Power.Grid.EdgeBank.CellComparison edges face.member budget original)
    (vertices : Power.Grid.VertexBank bank.grid) (sheet : Fin sheets) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (edges.indexedEdges vertices face.boundary (Fin.cast sameDegree.symm sheet))
      (vertices.liftedIndex degree face.cell.box.anchor (face.cell.anchor_mem face.member)
        (Fin.cast sameDegree.symm sheet))
      (vertices.liftedIndex degree face.cell.box.anchor (face.cell.anchor_mem face.member)
        (Fin.cast sameDegree.symm sheet)) :=
  comparison.indexedBoundary_closed vertices (Fin.cast sameDegree.symm sheet)

end RegularFace

namespace PuncturedFaces

/-- Read the exact original regular face at its retained bounded occurrence. -/
@[expose] def regularAt (faces : PuncturedFaces bank) (index : Fin faces.regulars.length) : RegularFace bank :=
  faces.regulars[index.val]'index.isLt

/-- Distinct original bounded regular-face occurrences retain interior-separated cell boxes. -/
theorem regularAt_separated (faces : PuncturedFaces bank) (first last : Fin faces.regulars.length)
    (different : first ≠ last) :
    (faces.regularAt first).cell.box.InteriorSeparated (faces.regularAt last).cell.box := by
  rcases Nat.lt_trichotomy first.val last.val with before | same | after
  · exact List.Pairwise.pairwise_getElem faces.regulars_pairwise _ _ first.isLt last.isLt before
  · exact (different (Fin.ext same)).elim
  · exact Geometry.Rational.Box.interiorSeparated_symm
      (List.Pairwise.pairwise_getElem faces.regulars_pairwise _ _ last.isLt first.isLt after)

/-- All original regular faces' materialized prepared meshes and their cached common depth ceiling.

The dependent vector retains one prepared mesh at every original bounded
face occurrence. Its stored ceiling is the maximum depth of those same
actual cell meshes, computed after preparation and without rebuilding them.
-/
@[expose] def CellMeshes (faces : PuncturedFaces bank) {degree : Nat.Positive.RootDegree}
    {frames : Power.Grid.FrameBank bank.grid degree} (edges : Power.Grid.EdgeBank frames) : Type 2 :=
  (entries : DependentVector fun index => (faces.regularAt index).PreparedMesh edges) ×
    {depth : Nat // depth = entries.maximum (fun _ prepared => prepared.depth)}

namespace CellMeshes

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}

/-- Read the original materialized dependent cell spine. -/
@[expose] def entries (cells : faces.CellMeshes edges) :
    DependentVector fun index => (faces.regularAt index).PreparedMesh edges := cells.1

/-- Read one original prepared cell from the stored spine without invoking its producer. -/
@[expose] def get (cells : faces.CellMeshes edges) (index : Fin faces.regulars.length) :
    (faces.regularAt index).PreparedMesh edges := cells.entries.get index

/-- Read the already computed depth ceiling of the same retained cell bank. -/
@[expose] def depth (cells : faces.CellMeshes edges) : Nat := cells.2.val

/-- The stored ceiling is exactly the maximum of the original prepared cell depths. -/
theorem depth_eq (cells : faces.CellMeshes edges) :
    cells.depth = cells.entries.maximum (fun _ prepared => prepared.depth) := cells.2.property

/-- Every original prepared cell's actual depth is bounded by the same stored ceiling. -/
theorem get_depth_le (cells : faces.CellMeshes edges) (index : Fin faces.regulars.length) :
    (cells.get index).depth ≤ cells.depth :=
  (DependentVector.get_le_maximum (fun _ prepared => prepared.depth) cells.entries index).trans_eq cells.depth_eq.symm

/-- Prepare every original regular cell once and cache the maximum of the resulting actual mesh depths.

The retained original face bank supplies every clearance and cell witness.
One materialized dependent spine stores all numerical budgets, input meshes
and four-side comparisons. The original ambient and edge bank are passed
through unchanged, and depth folding reads only the completed stored entries.
-/
def ofFaces (faces : PuncturedFaces bank) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient)
    (sameDegree : degree.value = sheets) (atLeastTwo : 2 ≤ degree.value)
    (frames : Power.Grid.FrameBank bank.grid degree) (edges : Power.Grid.EdgeBank frames)
    (same : edges = Power.Grid.EdgeBank.ofFrames frames atLeastTwo) : faces.CellMeshes edges :=
  let entries := DependentVector.ofFn fun index =>
    (faces.regularAt index).compareGrid ambient ambient_eq sameDegree atLeastTwo frames edges same
  let depth := entries.maximum (fun _ prepared => prepared.depth)
  ⟨entries, depth, rfl⟩

/-- Reading an automatically prepared bank returns the same original face's actual constructor result. -/
theorem ofFaces_get (faces : PuncturedFaces bank) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient)
    (sameDegree : degree.value = sheets) (atLeastTwo : 2 ≤ degree.value)
    (frames : Power.Grid.FrameBank bank.grid degree) (edges : Power.Grid.EdgeBank frames)
    (same : edges = Power.Grid.EdgeBank.ofFrames frames atLeastTwo) (index : Fin faces.regulars.length) :
    (ofFaces faces ambient ambient_eq sameDegree atLeastTwo frames edges same).get index =
      (faces.regularAt index).compareGrid ambient ambient_eq sameDegree atLeastTwo frames edges same :=
  DependentVector.ofFn_get _ index

/-- A materialized uniform-depth refinement of every same original prepared cell and its cached move bank.

The input cell bank and its retained depth ceiling remain parameters. Each
stored row contains the actual refined mesh and its original-entry move bank;
the readback certificate identifies every mesh with its input's refinement.
-/
private def CanonicalRows (cells : faces.CellMeshes edges) (chosenDepth : Nat) : Type 2 :=
  Subtype.{3} fun refined : DependentVector fun index =>
    (mesh : Region.Budget.Mesh ((cells.get index).budget.withDepthFloor (cells.get index).comparison.floor
      |>.withDepthFloor chosenDepth)) × Region.Budget.Mesh.EdgeBank mesh =>
      cells.depth ≤ chosenDepth ∧
      ∀ index, (refined.get index).1 = (cells.get index).mesh.withDepthFloor chosenDepth

namespace CanonicalRows

variable {cells : faces.CellMeshes edges} {chosenDepth : Nat}

/-- Read the same retained refined mesh and move bank at an original bounded face occurrence. -/
private def get (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length) := refined.val.get index

/-- Read the actual uniformly refined mesh of the selected original prepared cell. -/
private def mesh (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length) :=
  (refined.get index).1

/-- Read the cached move bank of that same actual uniformly refined mesh. -/
private def moves (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length) :=
  (refined.get index).2

/-- The selected uniformly refined mesh is the actual refinement of its same original prepared input. -/
private theorem mesh_eq (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length) :
    refined.mesh index = (cells.get index).mesh.withDepthFloor chosenDepth := refined.property.2 index

/-- Every cached coordinate of an original prepared mesh survives in its selected uniform refinement. -/
private theorem original_member (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length)
    {point : Gaussian.Basic.Canonical} (member : point ∈ (cells.get index).mesh.vertices.coordinates) :
    point ∈ (refined.mesh index).vertices.coordinates :=
  (refined.mesh_eq index).symm ▸ (cells.get index).mesh.withDepthFloor_member chosenDepth member

/-- Uniform refinement reads the same complete original prepared fibre at every retained old coordinate. -/
private theorem original_cachedAt (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (cells.get index).mesh.vertices.coordinates) :
    (refined.mesh index).vertices.cachedAt point (refined.original_member index member) =
      (cells.get index).mesh.vertices.cachedAt point member :=
  (Region.Budget.Vertices.cachedAt_congr (congrArg Region.Budget.Mesh.vertices (refined.mesh_eq index)) point
    (refined.original_member index member) ((cells.get index).mesh.withDepthFloor_member chosenDepth member)).trans
      ((cells.get index).mesh.withDepthFloor_cachedAt chosenDepth point member)

/-- The actual uniformly refined horizontal side preserves its original prepared cell's ordered transport.

The retained common ceiling determines the additional depth. Transporting
the original exterior-refinement law to that same floor and stored mesh
keeps its actual cached moves and original endpoint labels.
-/
private theorem horizontal_refinement (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length)
    (top : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.horizontalSubdivision (refined.moves index).horizontal chosenDepth
      box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward sheet =
      (Transport.horizontalSubdivision (cells.get index).comparison.moves.horizontal (cells.get index).depth
        box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward sheet := by
  let prepared := cells.get index
  let box := (faces.regularAt index).cell.box
  let extra := chosenDepth - prepared.depth
  have depthSum : prepared.depth + extra = chosenDepth :=
    Nat.Subtraction.add_sub_of_le ((cells.get_depth_le index).trans refined.property.1)
  have atFloor := Eq.ndrec
    (motive := fun floor => ∀ fine : Region.Budget.Mesh.EdgeBank (prepared.mesh.withDepthFloor floor),
      (Transport.horizontalSubdivision fine.horizontal floor box.xLower box.xUpper
        (if top then box.yUpper else box.yLower)).forward sheet =
        (Transport.horizontalSubdivision prepared.comparison.moves.horizontal prepared.depth box.xLower box.xUpper
          (if top then box.yUpper else box.yLower)).forward sheet)
    (fun fine => prepared.comparison.moves.horizontal_exterior_refinement extra fine top sheet) depthSum
  have atMesh := Eq.ndrec
    (motive := fun mesh : Region.Budget.Mesh
        (prepared.budget.withDepthFloor prepared.comparison.floor |>.withDepthFloor chosenDepth) =>
      ∀ fine : Region.Budget.Mesh.EdgeBank mesh,
        (Transport.horizontalSubdivision fine.horizontal chosenDepth box.xLower box.xUpper
          (if top then box.yUpper else box.yLower)).forward sheet =
          (Transport.horizontalSubdivision prepared.comparison.moves.horizontal prepared.depth box.xLower box.xUpper
            (if top then box.yUpper else box.yLower)).forward sheet)
    atFloor (refined.mesh_eq index).symm
  exact atMesh (refined.moves index)

/-- The actual uniformly refined vertical side preserves its original prepared cell's ordered transport.

The same retained mesh and depth ceiling carry the bottom-to-top word
comparison. Its endpoint fibres and complete move bank remain the original
caches rather than newly prepared comparisons.
-/
private theorem vertical_refinement (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length)
    (right : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.verticalSubdivision (refined.moves index).vertical chosenDepth
      (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet =
      (Transport.verticalSubdivision (cells.get index).comparison.moves.vertical (cells.get index).depth
        (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet := by
  let prepared := cells.get index
  let box := (faces.regularAt index).cell.box
  let extra := chosenDepth - prepared.depth
  have depthSum : prepared.depth + extra = chosenDepth :=
    Nat.Subtraction.add_sub_of_le ((cells.get_depth_le index).trans refined.property.1)
  have atFloor := Eq.ndrec
    (motive := fun floor => ∀ fine : Region.Budget.Mesh.EdgeBank (prepared.mesh.withDepthFloor floor),
      (Transport.verticalSubdivision fine.vertical floor (if right then box.xUpper else box.xLower)
        box.yLower box.yUpper).forward sheet =
        (Transport.verticalSubdivision prepared.comparison.moves.vertical prepared.depth
          (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet)
    (fun fine => prepared.comparison.moves.vertical_exterior_refinement extra fine right sheet) depthSum
  have atMesh := Eq.ndrec
    (motive := fun mesh : Region.Budget.Mesh
        (prepared.budget.withDepthFloor prepared.comparison.floor |>.withDepthFloor chosenDepth) =>
      ∀ fine : Region.Budget.Mesh.EdgeBank mesh,
        (Transport.verticalSubdivision fine.vertical chosenDepth (if right then box.xUpper else box.xLower)
          box.yLower box.yUpper).forward sheet =
          (Transport.verticalSubdivision prepared.comparison.moves.vertical prepared.depth
            (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet)
    atFloor (refined.mesh_eq index).symm
  exact atMesh (refined.moves index)

/-- The actual uniformly refined exterior preserves its original prepared cell's complete boundary action.

The cached ceiling determines the additional depth. The original refinement
comparison is transported to that same floor and retained mesh, then applied
to its actual cached move bank; no replacement bank or closing proof is used.
-/
private theorem boundary_refinement (refined : CanonicalRows cells chosenDepth) (index : Fin faces.regulars.length)
    (sheet : Fin degree.value) :
    (refined.moves index).boundary.forward sheet = (cells.get index).comparison.moves.boundary.forward sheet := by
  let prepared := cells.get index
  let extra := chosenDepth - prepared.depth
  have depthSum : prepared.depth + extra = chosenDepth :=
    Nat.Subtraction.add_sub_of_le ((cells.get_depth_le index).trans refined.property.1)
  have atFloor := Eq.ndrec
    (motive := fun floor => ∀ fine : Region.Budget.Mesh.EdgeBank (prepared.mesh.withDepthFloor floor),
      fine.boundary.forward sheet = prepared.comparison.moves.boundary.forward sheet)
    (fun fine => prepared.comparison.moves.boundary_refinement extra fine sheet) depthSum
  have atMesh := Eq.ndrec
    (motive := fun mesh : Region.Budget.Mesh
        (prepared.budget.withDepthFloor prepared.comparison.floor |>.withDepthFloor chosenDepth) =>
      ∀ fine : Region.Budget.Mesh.EdgeBank mesh,
        fine.boundary.forward sheet = prepared.comparison.moves.boundary.forward sheet)
    atFloor (refined.mesh_eq index).symm
  exact atMesh (refined.moves index)

end CanonicalRows

namespace Refinement

/-- One original cell's actual retained mesh and move bank at a supplied common depth. -/
@[expose] def Row (cells : faces.CellMeshes edges) (chosenDepth : Nat)
    (index : Fin faces.regulars.length) : Type 1 :=
  (mesh : Region.Budget.Mesh ((cells.get index).budget.withDepthFloor (cells.get index).comparison.floor
    |>.withDepthFloor chosenDepth)) × Region.Budget.Mesh.EdgeBank mesh

/-- The actual retained mesh and move-bank rows at one supplied common depth. -/
@[expose] def Rows (cells : faces.CellMeshes edges) (chosenDepth : Nat) : Type 2 :=
  DependentVector (Row cells chosenDepth)

/-- Actual cached-fibre retention and ordered transport of the same original prepared cell bank.

The meshes may result from further refinement of already retained rows.
The invariant preserves original payloads and actions without requiring
that those rows equal a fresh reconstruction from the base cell meshes.
-/
@[expose] def Properties (cells : faces.CellMeshes edges) (chosenDepth : Nat)
    (rows : Rows cells chosenDepth) : Prop :=
  cells.depth ≤ chosenDepth ∧
  (∀ index point (member : point ∈ (cells.get index).mesh.vertices.coordinates),
    ∃ retained : point ∈ (rows.get index).1.vertices.coordinates,
      (rows.get index).1.vertices.cachedAt point retained =
        (cells.get index).mesh.vertices.cachedAt point member) ∧
  (∀ index (top : Bool) sheet,
    let box := (faces.regularAt index).cell.box
    (Transport.horizontalSubdivision (rows.get index).2.horizontal chosenDepth box.xLower box.xUpper
      (if top then box.yUpper else box.yLower)).forward sheet =
      (Transport.horizontalSubdivision (cells.get index).comparison.moves.horizontal (cells.get index).depth
        box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward sheet) ∧
  (∀ index (right : Bool) sheet,
    let box := (faces.regularAt index).cell.box
    (Transport.verticalSubdivision (rows.get index).2.vertical chosenDepth
      (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet =
      (Transport.verticalSubdivision (cells.get index).comparison.moves.vertical (cells.get index).depth
        (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet) ∧
  (∀ index sheet,
    (rows.get index).2.boundary.forward sheet = (cells.get index).comparison.moves.boundary.forward sheet)

end Refinement

/-- Actual uniformly refined rows retaining the same original cells, cached fibres and ordered transports.

The common depth is an explicit scalar with the original retained maximum
as its default. The certificate permits cache-preserving further refinement
of saved rows, while retaining the same original cell bank as its parent.
-/
@[expose] def Refinement (cells : faces.CellMeshes edges) (chosenDepth : Nat := cells.depth) : Type 2 :=
  {rows : Refinement.Rows cells chosenDepth // Refinement.Properties cells chosenDepth rows}

/-- A canonical first refinement has the same cache and ordered transport guarantees. -/
private theorem CanonicalRows.properties {cells : faces.CellMeshes edges} {chosenDepth : Nat}
    (refined : CanonicalRows cells chosenDepth) :
    Refinement.Properties cells chosenDepth refined.val := by
  refine ⟨refined.property.1, ?_, ?_, ?_, ?_⟩
  · intro index point member
    exact ⟨refined.original_member index member, refined.original_cachedAt index point member⟩
  · exact refined.horizontal_refinement
  · exact refined.vertical_refinement
  · exact refined.boundary_refinement

namespace Refinement

variable {cells : faces.CellMeshes edges} {chosenDepth : Nat}

/-- Read the supplied common depth of the same actual retained row bank. -/
@[expose] def depth (_refined : Refinement cells chosenDepth) : Nat := chosenDepth

/-- The original stored maximum of the prepared cell depths lies below the supplied common depth. -/
theorem depth_ge (refined : Refinement cells chosenDepth) : cells.depth ≤ refined.depth := refined.property.1

/-- Read the same retained refined mesh and move bank at an original bounded face occurrence. -/
@[expose] def get (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length) :
    Row cells chosenDepth index :=
  refined.val.get index

/-- Read the actual uniformly refined mesh of the selected original prepared cell. -/
@[expose] def mesh (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length) :
    Region.Budget.Mesh ((cells.get index).budget.withDepthFloor (cells.get index).comparison.floor
      |>.withDepthFloor chosenDepth) :=
  (refined.get index).1

/-- Read the cached move bank of that same actual uniformly refined mesh. -/
@[expose] def moves (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length) :
    Region.Budget.Mesh.EdgeBank (refined.mesh index) :=
  (refined.get index).2

/-- Every uniformly refined cell has exactly the supplied retained common depth. -/
theorem depth_eq (_refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length) :
    ((cells.get index).budget.withDepthFloor (cells.get index).comparison.floor
      |>.withDepthFloor chosenDepth).depth = _refined.depth :=
  Region.Budget.withDepthFloor_depth_of_le _ _ ((cells.get_depth_le index).trans _refined.depth_ge)

/-- Every cached coordinate of an original prepared mesh survives in the same retained row. -/
theorem original_member (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    {point : Gaussian.Basic.Canonical} (member : point ∈ (cells.get index).mesh.vertices.coordinates) :
    point ∈ (refined.mesh index).vertices.coordinates :=
  Exists.elim (refined.property.2.1 index point member) (fun retained _ => retained)

/-- Reading an original coordinate returns the same complete saved original prepared fibre. -/
theorem original_cachedAt (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (cells.get index).mesh.vertices.coordinates) :
    (refined.mesh index).vertices.cachedAt point (refined.original_member index member) =
      (cells.get index).mesh.vertices.cachedAt point member :=
  Exists.elim (refined.property.2.1 index point member) (fun _ same => same)

/-- The same retained row reads the exact original root program at every original coordinate and sheet label. -/
theorem original_valueAt (refined : Refinement cells chosenDepth) (face : Fin faces.regulars.length)
    (point : Gaussian.Basic.Canonical) (member : point ∈ (cells.get face).mesh.vertices.coordinates)
    (sheet : Fin degree.value) :
    (refined.mesh face).vertices.valueAt point (refined.original_member face member) sheet =
      (cells.get face).mesh.vertices.valueAt point member sheet := by
  unfold Region.Budget.Vertices.valueAt
  rewrite [refined.original_cachedAt face point member]
  rfl

/-- The same retained horizontal exterior has its original prepared cell's ordered transport. -/
theorem horizontal_refinement (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (top : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.horizontalSubdivision (refined.moves index).horizontal refined.depth
      box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward sheet =
      (Transport.horizontalSubdivision (cells.get index).comparison.moves.horizontal (cells.get index).depth
        box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward sheet :=
  refined.property.2.2.1 index top sheet

/-- The same retained vertical exterior has its original prepared cell's ordered transport. -/
theorem vertical_refinement (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (right : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.verticalSubdivision (refined.moves index).vertical refined.depth
      (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet =
      (Transport.verticalSubdivision (cells.get index).comparison.moves.vertical (cells.get index).depth
        (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet :=
  refined.property.2.2.2.1 index right sheet

/-- The same retained complete exterior has its original prepared cell's ordered boundary action. -/
theorem boundary_refinement (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (sheet : Fin degree.value) :
    (refined.moves index).boundary.forward sheet = (cells.get index).comparison.moves.boundary.forward sheet :=
  refined.property.2.2.2.2 index sheet

/-- Every uniformly refined positive horizontal side agrees with its original grid edge through the stored corners. -/
theorem horizontal_comparison (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (top : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.horizontalSubdivision (refined.moves index).horizontal refined.depth
      box.xLower box.xUpper (if top then box.yUpper else box.yLower)).forward
        (((cells.get index).comparison.corners false top).target sheet) =
      ((cells.get index).comparison.corners true top).target
        ((edges.horizontal (faces.regularAt index).cell (faces.regularAt index).member top).matching.forward sheet) :=
  (refined.horizontal_refinement index top _).trans ((cells.get index).comparison.horizontal top sheet)

/-- Every uniformly refined positive vertical side agrees with its original grid edge through the stored corners. -/
theorem vertical_comparison (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (right : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.verticalSubdivision (refined.moves index).vertical refined.depth
      (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward
        (((cells.get index).comparison.corners right false).target sheet) =
      ((cells.get index).comparison.corners right true).target
        ((edges.vertical (faces.regularAt index).cell (faces.regularAt index).member right).matching.forward sheet) :=
  (refined.vertical_refinement index right _).trans ((cells.get index).comparison.vertical right sheet)

/-- Reverse traversal of a refined horizontal side retains the original grid inverse and the same corner labels. -/
theorem horizontal_inverse_comparison (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (top : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.horizontalSubdivision (refined.moves index).horizontal refined.depth
      box.xLower box.xUpper (if top then box.yUpper else box.yLower)).backward
        (((cells.get index).comparison.corners true top).target sheet) =
      ((cells.get index).comparison.corners false top).target
        ((edges.horizontal (faces.regularAt index).cell (faces.regularAt index).member top).matching.backward
          sheet) := by
  let box := (faces.regularAt index).cell.box
  let fine := Transport.horizontalSubdivision (refined.moves index).horizontal refined.depth
    box.xLower box.xUpper (if top then box.yUpper else box.yLower)
  let original := (edges.horizontal (faces.regularAt index).cell (faces.regularAt index).member top).matching
  have step := refined.horizontal_comparison index top (original.backward sheet)
  change fine.forward (((cells.get index).comparison.corners false top).target (original.backward sheet)) =
    ((cells.get index).comparison.corners true top).target (original.forward (original.backward sheet)) at step
  rewrite [original.forward_backward] at step
  have pulled := congrArg fine.backward step
  rewrite [fine.backward_forward] at pulled
  exact pulled.symm

/-- Reverse traversal of a refined vertical side retains the original grid inverse and the same corner labels. -/
theorem vertical_inverse_comparison (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (right : Bool) (sheet : Fin degree.value) :
    let box := (faces.regularAt index).cell.box
    (Transport.verticalSubdivision (refined.moves index).vertical refined.depth
      (if right then box.xUpper else box.xLower) box.yLower box.yUpper).backward
        (((cells.get index).comparison.corners right true).target sheet) =
      ((cells.get index).comparison.corners right false).target
        ((edges.vertical (faces.regularAt index).cell (faces.regularAt index).member right).matching.backward
          sheet) := by
  let box := (faces.regularAt index).cell.box
  let fine := Transport.verticalSubdivision (refined.moves index).vertical refined.depth
    (if right then box.xUpper else box.xLower) box.yLower box.yUpper
  let original := (edges.vertical (faces.regularAt index).cell (faces.regularAt index).member right).matching
  have step := refined.vertical_comparison index right (original.backward sheet)
  change fine.forward (((cells.get index).comparison.corners right false).target (original.backward sheet)) =
    ((cells.get index).comparison.corners right true).target (original.forward (original.backward sheet)) at step
  rewrite [original.forward_backward] at step
  have pulled := congrArg fine.backward step
  rewrite [fine.backward_forward] at pulled
  exact pulled.symm

/-- The uniformly refined exterior agrees with the original grid boundary at its same retained anchor classification.

The actual finer move bank preserves its original prepared boundary action.
That same prepared cell's constructed grid comparison then identifies the
complete counterclockwise transport at the original global sheet label.
-/
theorem boundary_comparison (refined : Refinement cells chosenDepth) (index : Fin faces.regulars.length)
    (sheet : Fin degree.value) :
    (refined.moves index).boundary.forward (((cells.get index).comparison.corners false false).target sheet) =
      ((cells.get index).comparison.corners false false).target
        ((edges.boundary (faces.regularAt index).cell (faces.regularAt index).member).forward sheet) :=
  (refined.boundary_refinement index _).trans ((cells.get index).comparison.boundary_comparison sheet)

/-- Construct a shared exterior seam from two original uniformly refined cell occurrences.

Both geometric memberships use the bank's retained common depth. The
actual cached move banks supply their original entries and construct every
endpoint classification and sheet agreement internally.
-/
def sew (refined : Refinement cells chosenDepth) (first last : Fin faces.regulars.length)
    (edge : PreparedBoxBoundary.Edge)
    (firstMember : edge ∈ PreparedBoxBoundary.boundaryEdges refined.depth (faces.regularAt first).cell.box)
    (lastMember : edge.swap ∈ PreparedBoxBoundary.boundaryEdges refined.depth (faces.regularAt last).cell.box) :
    Region.Budget.Mesh.EdgeBank.Seam (refined.moves first) (refined.moves last) edge :=
  (refined.moves first).sew (refined.moves last) edge
    (Eq.ndrec (motive := fun depth =>
      edge ∈ PreparedBoxBoundary.boundaryEdges depth (faces.regularAt first).cell.box)
      firstMember (refined.depth_eq first).symm)
    (Eq.ndrec (motive := fun depth =>
      edge.swap ∈ PreparedBoxBoundary.boundaryEdges depth (faces.regularAt last).cell.box)
      lastMember (refined.depth_eq last).symm)

/-- Transport only the budget index of one actual retained mesh and its same move bank. -/
private def normalizeRow {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh) :
    (mesh : Region.Budget.Mesh last) × Region.Budget.Mesh.EdgeBank mesh :=
  Eq.ndrec (motive := fun budget => (mesh : Region.Budget.Mesh budget) × Region.Budget.Mesh.EdgeBank mesh) row same

/-- Budget-index normalization retains each complete actual cached payload. -/
private theorem normalizeRow_cache {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh)
    (point : Gaussian.Basic.Canonical) (member : point ∈ row.1.vertices.coordinates) :
    ∃ retained : point ∈ (normalizeRow same row).1.vertices.coordinates,
      HEq ((normalizeRow same row).1.vertices.cachedAt point retained) (row.1.vertices.cachedAt point member) := by
  cases same
  exact ⟨member, HEq.rfl⟩

/-- Budget-index normalization retains the exact horizontal action of the saved move bank. -/
private theorem normalizeRow_horizontal
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh)
    (depth : Nat) (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision (normalizeRow same row).2.horizontal depth
      cell.box.xLower cell.box.xUpper (if top then cell.box.yUpper else cell.box.yLower)).forward sheet =
    (Transport.horizontalSubdivision row.2.horizontal depth cell.box.xLower cell.box.xUpper
      (if top then cell.box.yUpper else cell.box.yLower)).forward sheet := by
  cases same
  rfl

/-- Budget-index normalization retains the exact vertical action of the saved move bank. -/
private theorem normalizeRow_vertical
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh)
    (depth : Nat) (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision (normalizeRow same row).2.vertical depth
      (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet =
    (Transport.verticalSubdivision row.2.vertical depth
      (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet := by
  cases same
  rfl

/-- Budget-index normalization retains the complete action of the same saved boundary bank. -/
private theorem normalizeRow_boundary
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh)
    (sheet : Fin degree.value) :
    (normalizeRow same row).2.boundary.forward sheet = row.2.boundary.forward sheet := by
  cases same
  rfl

/-- Budget-index normalization retains a horizontal lookup composition at any supplied coordinates. -/
private theorem normalizeRow_horizontal_coordinates
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh)
    (depth : Nat) (lower upper height : Rat.Fraction.Rational) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision (normalizeRow same row).2.horizontal depth lower upper height).forward sheet =
      (Transport.horizontalSubdivision row.2.horizontal depth lower upper height).forward sheet := by
  cases same
  rfl

/-- Budget-index normalization retains a vertical lookup composition at any supplied coordinates. -/
private theorem normalizeRow_vertical_coordinates
    {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} {first last : Region.Budget cell clearance degree}
    (same : first = last) (row : (mesh : Region.Budget.Mesh first) × Region.Budget.Mesh.EdgeBank mesh)
    (depth : Nat) (horizontal lower upper : Rat.Fraction.Rational) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision (normalizeRow same row).2.vertical depth horizontal lower upper).forward sheet =
      (Transport.verticalSubdivision row.2.vertical depth horizontal lower upper).forward sheet := by
  cases same
  rfl

/-- One further-refined actual row with its complete source-cache and transport readbacks. -/
private def ExtendedRow {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} (budget : Region.Budget cell clearance degree)
    (oldDepth newDepth : Nat) (source : Region.Budget.Mesh (budget.withDepthFloor oldDepth))
    (moves : Region.Budget.Mesh.EdgeBank source) : Type 1 :=
  {row : (mesh : Region.Budget.Mesh (budget.withDepthFloor newDepth)) × Region.Budget.Mesh.EdgeBank mesh //
    (∀ point (member : point ∈ source.vertices.coordinates),
      ∃ retained : point ∈ row.1.vertices.coordinates,
        row.1.vertices.cachedAt point retained = source.vertices.cachedAt point member) ∧
    (∀ (top : Bool) sheet,
      (Transport.horizontalSubdivision row.2.horizontal newDepth cell.box.xLower cell.box.xUpper
        (if top then cell.box.yUpper else cell.box.yLower)).forward sheet =
      (Transport.horizontalSubdivision moves.horizontal oldDepth cell.box.xLower cell.box.xUpper
        (if top then cell.box.yUpper else cell.box.yLower)).forward sheet) ∧
    (∀ (right : Bool) sheet,
      (Transport.verticalSubdivision row.2.vertical newDepth
        (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet =
      (Transport.verticalSubdivision moves.vertical oldDepth
        (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet) ∧
    (∀ sheet, row.2.boundary.forward sheet = moves.boundary.forward sheet) ∧
    (∀ (leaf : Rational.Box) (_member : leaf ∈ PreparedBoxPartitions.cells oldDepth cell.box) (top : Bool) sheet,
      (Transport.horizontalSubdivision row.2.horizontal (newDepth - oldDepth) leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).forward sheet =
        (moves.horizontal leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet) ∧
    (∀ (leaf : Rational.Box) (_member : leaf ∈ PreparedBoxPartitions.cells oldDepth cell.box) (right : Bool) sheet,
      (Transport.verticalSubdivision row.2.vertical (newDepth - oldDepth)
        (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet =
        (moves.vertical (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet)}

/-- Refine the actual saved row and normalize its budget without reconstructing its source cache. -/
private def extendRow {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Rational.Box}
    {cell : ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
    {degree : Nat.Positive.RootDegree} (budget : Region.Budget cell clearance degree)
    (oldDepth newDepth : Nat) (ordered : oldDepth ≤ newDepth)
    (source : Region.Budget.Mesh (budget.withDepthFloor oldDepth))
    (sourceDepth : (budget.withDepthFloor oldDepth).depth = oldDepth)
    (moves : Region.Budget.Mesh.EdgeBank source) : ExtendedRow budget oldDepth newDepth source moves := by
  let actual := source.withDepthFloor newDepth
  let actualMoves := Region.Budget.Mesh.EdgeBank.ofMesh actual
  let actualRow := (⟨actual, actualMoves⟩ :
    (mesh : Region.Budget.Mesh ((budget.withDepthFloor oldDepth).withDepthFloor newDepth)) ×
      Region.Budget.Mesh.EdgeBank mesh)
  have same := budget.withDepthFloor_comp oldDepth newDepth ordered
  let normalized := normalizeRow same actualRow
  have sourcePaid : (budget.withDepthFloor oldDepth).depth ≤ newDepth := sourceDepth.le.trans ordered
  refine ⟨normalized, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro point member
    refine Exists.elim (normalizeRow_cache same actualRow point (source.withDepthFloor_member newDepth member)) ?_
    intro retained identical
    exact ⟨retained, eq_of_heq (identical.trans
      (heq_of_eq (source.withDepthFloor_cachedAt newDepth point member)))⟩
  · intro top sheet
    exact (normalizeRow_horizontal same actualRow newDepth top sheet).trans
      ((moves.horizontal_exterior_at_floor newDepth sourcePaid actualMoves top sheet).trans
        (congrArg (fun depth =>
          (Transport.horizontalSubdivision moves.horizontal depth cell.box.xLower cell.box.xUpper
            (if top then cell.box.yUpper else cell.box.yLower)).forward sheet) sourceDepth))
  · intro right sheet
    exact (normalizeRow_vertical same actualRow newDepth right sheet).trans
      ((moves.vertical_exterior_at_floor newDepth sourcePaid actualMoves right sheet).trans
        (congrArg (fun depth =>
          (Transport.verticalSubdivision moves.vertical depth
            (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet)
          sourceDepth))
  · intro sheet
    exact (normalizeRow_boundary same actualRow sheet).trans
      (moves.boundary_at_floor newDepth sourcePaid actualMoves sheet)
  · intro leaf member top sheet
    exact (normalizeRow_horizontal_coordinates same actualRow (newDepth - oldDepth)
      leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower) sheet).trans
        (moves.horizontal_at_depth oldDepth newDepth sourceDepth ordered actualMoves member top sheet)
  · intro leaf member right sheet
    exact (normalizeRow_vertical_coordinates same actualRow (newDepth - oldDepth)
      (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper sheet).trans
        (moves.vertical_at_depth oldDepth newDepth sourceDepth ordered actualMoves member right sheet)

/-- Complete old-row payloads retained by an actual further refinement at its supplied common depth. -/
@[expose] def Retains {oldDepth newDepth : Nat} (source : Refinement cells oldDepth)
    (fine : Refinement cells newDepth) : Prop :=
  ∀ index point (member : point ∈ (source.mesh index).vertices.coordinates),
    ∃ retained : point ∈ (fine.mesh index).vertices.coordinates,
      (fine.mesh index).vertices.cachedAt point retained = (source.mesh index).vertices.cachedAt point member

/-- Every original leaf side propagates its same source sheet through the actual finer ordered moves.

The original leaf memberships and both retained row banks remain parameters.
Positive sides follow their original increasing coordinate order; inverse
readbacks traverse that same complete word backwards. The constructor of
the finer refinement supplies this invariant internally.
-/
@[expose] def RefinesSides {oldDepth newDepth : Nat} (source : Refinement cells oldDepth)
    (fine : Refinement cells newDepth) : Prop :=
  oldDepth ≤ newDepth ∧
  (∀ index {leaf : Rational.Box}
    (_member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box) (top : Bool) sheet,
    (Transport.horizontalSubdivision (fine.moves index).horizontal (newDepth - oldDepth)
      leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet =
      ((source.moves index).horizontal leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).forward sheet) ∧
  (∀ index {leaf : Rational.Box}
    (_member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box) (right : Bool) sheet,
    (Transport.verticalSubdivision (fine.moves index).vertical (newDepth - oldDepth)
      (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet =
      ((source.moves index).vertical (if right then leaf.xUpper else leaf.xLower)
        leaf.yLower leaf.yUpper).forward sheet)

namespace RefinesSides

variable {oldDepth newDepth : Nat} {source : Refinement cells oldDepth} {fine : Refinement cells newDepth}

/-- Read the finer increasing horizontal transport at one original retained leaf side. -/
theorem horizontal (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Rational.Box}
    (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    (top : Bool) (sheet : Fin degree.value) :
    (Transport.horizontalSubdivision (fine.moves index).horizontal (newDepth - oldDepth)
      leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet =
      ((source.moves index).horizontal leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).forward sheet :=
  refines.2.1 index member top sheet

/-- Read the finer increasing vertical transport at one original retained leaf side. -/
theorem vertical (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Rational.Box}
    (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    (right : Bool) (sheet : Fin degree.value) :
    (Transport.verticalSubdivision (fine.moves index).vertical (newDepth - oldDepth)
      (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet =
      ((source.moves index).vertical (if right then leaf.xUpper else leaf.xLower)
        leaf.yLower leaf.yUpper).forward sheet :=
  refines.2.2 index member right sheet

/-- The complete actual left-to-right fine lookup word retains its original coarse side's source label. -/
theorem horizontal_word (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Rational.Box}
    (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    (top : Bool) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries)
      (PreparedBoxBoundary.horizontalEdges (newDepth - oldDepth) leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower))).forward sheet =
      ((source.moves index).horizontal leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).forward sheet :=
  ((fine.moves index).along_horizontal (newDepth - oldDepth) leaf.xLower leaf.xUpper
    (if top then leaf.yUpper else leaf.yLower) sheet).trans (refines.horizontal index member top sheet)

/-- The complete actual bottom-to-top fine lookup word retains its original coarse side's source label. -/
theorem vertical_word (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Rational.Box}
    (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    (right : Bool) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries)
      (PreparedBoxBoundary.verticalEdges (newDepth - oldDepth)
        (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper)).forward sheet =
      ((source.moves index).vertical (if right then leaf.xUpper else leaf.xLower)
        leaf.yLower leaf.yUpper).forward sheet :=
  ((fine.moves index).along_vertical (newDepth - oldDepth)
    (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper sheet).trans
      (refines.vertical index member right sheet)

/-- Reversing the full fine horizontal word retains the same original coarse inverse label.

Both the occurrence order and every directed edge are reversed. The proof
uses the original saved fine lookup table and its owned opposite-query law,
so intermediate labels follow the actual cached finer moves.
-/
theorem horizontal_reverse_word (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Rational.Box}
    (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    (top : Bool) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries)
      (PreparedBoxBoundary.reverseEdges
        (PreparedBoxBoundary.horizontalEdges (newDepth - oldDepth) leaf.xLower leaf.xUpper
          (if top then leaf.yUpper else leaf.yLower)))).forward sheet =
      ((source.moves index).horizontal leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).backward sheet := by
  let step := fun edge : PreparedBoxBoundary.Edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries
  let word := PreparedBoxBoundary.horizontalEdges (newDepth - oldDepth) leaf.xLower leaf.xUpper
    (if top then leaf.yUpper else leaf.yLower)
  have reversed := Fin.Bijection.along_reverse_map step Prod.swap word
    (fun edge _included label => EdgeBank.lookup_opposite edge.1 edge.2 (fine.moves index).entries label) sheet
  have same : Fin.Bijection.Same (Fin.Bijection.along step word)
      ((source.moves index).horizontal leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)) :=
    fun label => refines.horizontal_word index member top label
  exact reversed.trans (Fin.Bijection.Basic.reverse_same same sheet)

/-- Reversing the full fine vertical word retains the same original coarse inverse label.

The descending traversal is the reverse of the original bottom-to-top
word with each directed coordinate pair swapped. It uses the same cached
fine move bank and the same original coarse endpoint classification.
-/
theorem vertical_reverse_word (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Rational.Box}
    (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    (right : Bool) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries)
      (PreparedBoxBoundary.reverseEdges
        (PreparedBoxBoundary.verticalEdges (newDepth - oldDepth)
          (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper))).forward sheet =
      ((source.moves index).vertical (if right then leaf.xUpper else leaf.xLower)
        leaf.yLower leaf.yUpper).backward sheet := by
  let step := fun edge : PreparedBoxBoundary.Edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries
  let word := PreparedBoxBoundary.verticalEdges (newDepth - oldDepth)
    (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper
  have reversed := Fin.Bijection.along_reverse_map step Prod.swap word
    (fun edge _included label => EdgeBank.lookup_opposite edge.1 edge.2 (fine.moves index).entries label) sheet
  have same : Fin.Bijection.Same (Fin.Bijection.along step word)
      ((source.moves index).vertical (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper) :=
    fun label => refines.vertical_word index member right label
  exact reversed.trans (Fin.Bijection.Basic.reverse_same same sheet)

end RefinesSides

/-- Raise the same saved refinement to a paid common depth and retain every actual old-row fibre.

The constructor reads each original saved row once and passes its actual
mesh into the existing geometric refinement. The finer budget is transported
to the same original cell's normalized depth index. Missing points alone
prepare fibres; all points introduced before the extension, including those
used by an existing cap preparation, retain their complete cached payloads.
The supplied ambient reuses the original enclosing polynomial box.
Every original leaf side also retains its complete ordered forward and
reverse source-sheet propagation through those same actual finer moves.
-/
def withDepthFloor (source : Refinement cells chosenDepth) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient)
    (newDepth : Nat)
    (ordered : chosenDepth ≤ newDepth) :
    {fine : Refinement cells newDepth // Retains source fine ∧ RefinesSides source fine} := by
  let prepare := Eq.ndrec
    (motive := fun ambient => ∀ (cell : ClearGrid.Cell curve.polynomial ambient)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
      (degree : Nat.Positive.RootDegree) (budget : Region.Budget cell clearance degree)
      (oldDepth newDepth : Nat) (_ordered : oldDepth ≤ newDepth)
      (original : Region.Budget.Mesh (budget.withDepthFloor oldDepth))
      (_sourceDepth : (budget.withDepthFloor oldDepth).depth = oldDepth)
      (moves : Region.Budget.Mesh.EdgeBank original), ExtendedRow budget oldDepth newDepth original moves)
    (fun cell clearance degree => @extendRow curve.polynomial ambient cell clearance degree) ambient_eq
  let make := fun index : Fin faces.regulars.length =>
    let original := cells.get index
    prepare (faces.regularAt index).cell (faces.regularAt index).clearance degree
      (original.budget.withDepthFloor original.comparison.floor) chosenDepth newDepth ordered
      (source.mesh index) (source.depth_eq index) (source.moves index)
  let build := fun index : Fin faces.regulars.length => (make index).val
  let rows : Rows cells newDepth := DependentVector.ofFn build
  have horizontal : ∀ index (top : Bool) sheet,
      let box := (faces.regularAt index).cell.box
      (Transport.horizontalSubdivision (rows.get index).2.horizontal newDepth box.xLower box.xUpper
        (if top then box.yUpper else box.yLower)).forward sheet =
      (Transport.horizontalSubdivision (source.moves index).horizontal chosenDepth box.xLower box.xUpper
        (if top then box.yUpper else box.yLower)).forward sheet := by
    intro index top sheet
    exact (congrArg (fun row : Row cells newDepth index =>
      (Transport.horizontalSubdivision row.2.horizontal newDepth
        (faces.regularAt index).cell.box.xLower (faces.regularAt index).cell.box.xUpper
        (if top then (faces.regularAt index).cell.box.yUpper else (faces.regularAt index).cell.box.yLower)).forward
          sheet) (DependentVector.ofFn_get build index)).trans ((make index).property.2.1 top sheet)
  have vertical : ∀ index (right : Bool) sheet,
      let box := (faces.regularAt index).cell.box
      (Transport.verticalSubdivision (rows.get index).2.vertical newDepth
        (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet =
      (Transport.verticalSubdivision (source.moves index).vertical chosenDepth
        (if right then box.xUpper else box.xLower) box.yLower box.yUpper).forward sheet := by
    intro index right sheet
    exact (congrArg (fun row : Row cells newDepth index =>
      (Transport.verticalSubdivision row.2.vertical newDepth
        (if right then (faces.regularAt index).cell.box.xUpper else (faces.regularAt index).cell.box.xLower)
        (faces.regularAt index).cell.box.yLower (faces.regularAt index).cell.box.yUpper).forward sheet)
      (DependentVector.ofFn_get build index)).trans ((make index).property.2.2.1 right sheet)
  have boundary : ∀ index sheet,
      (rows.get index).2.boundary.forward sheet = (source.moves index).boundary.forward sheet := by
    intro index sheet
    exact (congrArg (fun row : Row cells newDepth index => row.2.boundary.forward sheet)
      (DependentVector.ofFn_get build index)).trans ((make index).property.2.2.2.1 sheet)
  have retains : ∀ index point (member : point ∈ (source.mesh index).vertices.coordinates),
      ∃ retained : point ∈ (rows.get index).1.vertices.coordinates,
        (rows.get index).1.vertices.cachedAt point retained =
          (source.mesh index).vertices.cachedAt point member := by
    intro index point member
    refine Exists.elim ((make index).property.1 point member) ?_
    intro original identical
    have meshSame := congrArg (fun row : Row cells newDepth index => row.1) (DependentVector.ofFn_get build index)
    have retained : point ∈ (rows.get index).1.vertices.coordinates :=
      Eq.mpr (congrArg (fun mesh => point ∈ mesh.vertices.coordinates) meshSame) original
    exact ⟨retained,
      (Region.Budget.Vertices.cachedAt_congr (congrArg Region.Budget.Mesh.vertices meshSame)
        point retained original).trans identical⟩
  have baseRetains : ∀ index point (member : point ∈ (cells.get index).mesh.vertices.coordinates),
      ∃ retained : point ∈ (rows.get index).1.vertices.coordinates,
        (rows.get index).1.vertices.cachedAt point retained =
          (cells.get index).mesh.vertices.cachedAt point member := by
    intro index point member
    refine Exists.elim (retains index point (source.original_member index member)) ?_
    intro retained identical
    exact ⟨retained, identical.trans (source.original_cachedAt index point member)⟩
  let fine : Refinement cells newDepth :=
    ⟨rows, source.depth_ge.trans ordered, baseRetains,
      (fun index top sheet => (horizontal index top sheet).trans (source.horizontal_refinement index top sheet)),
      (fun index right sheet => (vertical index right sheet).trans (source.vertical_refinement index right sheet)),
      (fun index sheet => (boundary index sheet).trans (source.boundary_refinement index sheet))⟩
  have horizontalSides : ∀ index {leaf : Rational.Box}
      (_member : leaf ∈ PreparedBoxPartitions.cells chosenDepth (faces.regularAt index).cell.box) (top : Bool) sheet,
      (Transport.horizontalSubdivision (fine.moves index).horizontal (newDepth - chosenDepth)
        leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet =
        ((source.moves index).horizontal leaf.xLower leaf.xUpper
          (if top then leaf.yUpper else leaf.yLower)).forward sheet := by
    intro index leaf member top sheet
    exact (congrArg (fun row : Row cells newDepth index =>
      (Transport.horizontalSubdivision row.2.horizontal (newDepth - chosenDepth) leaf.xLower leaf.xUpper
        (if top then leaf.yUpper else leaf.yLower)).forward sheet) (DependentVector.ofFn_get build index)).trans
          ((make index).property.2.2.2.2.1 leaf member top sheet)
  have verticalSides : ∀ index {leaf : Rational.Box}
      (_member : leaf ∈ PreparedBoxPartitions.cells chosenDepth (faces.regularAt index).cell.box) (right : Bool) sheet,
      (Transport.verticalSubdivision (fine.moves index).vertical (newDepth - chosenDepth)
        (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet =
        ((source.moves index).vertical (if right then leaf.xUpper else leaf.xLower)
          leaf.yLower leaf.yUpper).forward sheet := by
    intro index leaf member right sheet
    exact (congrArg (fun row : Row cells newDepth index =>
      (Transport.verticalSubdivision row.2.vertical (newDepth - chosenDepth)
        (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet)
      (DependentVector.ofFn_get build index)).trans ((make index).property.2.2.2.2.2 leaf member right sheet)
  exact ⟨fine, retains, ordered, horizontalSides, verticalSides⟩

/-- Refine the same saved rows once at a common ceiling of actual retained subdivision depths.

The existing dependent payload bank is read directly. One maximum fold
retains the required additional depth, and one further row refinement
consumes the original meshes and all of their already prepared fibres.
The operation constructs no payload, parameter path or cap preparation.
Its supplied ambient retains the original enclosing polynomial box.
The same result retains the old leaf-side propagation laws as well as
all original cached fibres and each supplied subdivision-depth bound.
-/
def forSubdivisions {count : Nat} {family : Fin count → Type u}
    (source : Refinement cells chosenDepth) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient)
    (saved : DependentVector family)
    (subdivisionDepth : (index : Fin count) → family index → Nat) :
    (extra : Nat) × {fine : Refinement cells (chosenDepth + extra) //
      Retains source fine ∧ RefinesSides source fine ∧
        ∀ index, subdivisionDepth index (saved.get index) ≤ extra} :=
  let extra := saved.maximum subdivisionDepth
  let fine := source.withDepthFloor ambient ambient_eq (chosenDepth + extra) (Nat.le_add_right _ _)
  ⟨extra, fine.val, fine.property.1, fine.property.2,
    fun index => DependentVector.get_le_maximum subdivisionDepth saved index⟩

end Refinement

/-- Refine every stored original prepared cell to its cached common depth and retain each actual move bank.

The constructor reads each original prepared mesh once. Its existing vertex
cache supplies every old fibre, missing coordinates alone construct new
fibres, and the resulting mesh's stored leaf entries supply its same move bank.
The supplied ambient value and its identity retain the caller's cached
coefficient box throughout the complete refinement procedure.
-/
def refine (cells : faces.CellMeshes edges) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient) : Refinement cells :=
  let refineAt := fun (cell : ClearGrid.Cell curve.polynomial ambient)
    (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
    (degree : Nat.Positive.RootDegree) (budget : Region.Budget cell clearance degree)
    (original : Region.Budget.Mesh budget) (floor : Nat) =>
      let mesh := original.withDepthFloor floor
      (⟨⟨mesh, Region.Budget.Mesh.EdgeBank.ofMesh mesh⟩, rfl⟩ :
        {row : (mesh : Region.Budget.Mesh (budget.withDepthFloor floor)) × Region.Budget.Mesh.EdgeBank mesh //
          row.1 = original.withDepthFloor floor})
  let prepare := Eq.ndrec
    (motive := fun ambient => ∀ (cell : ClearGrid.Cell curve.polynomial ambient)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)
      (degree : Nat.Positive.RootDegree) (budget : Region.Budget cell clearance degree)
      (original : Region.Budget.Mesh budget) (floor : Nat),
      {row : (mesh : Region.Budget.Mesh (budget.withDepthFloor floor)) × Region.Budget.Mesh.EdgeBank mesh //
        row.1 = original.withDepthFloor floor})
    refineAt ambient_eq
  let make : (index : Fin faces.regulars.length) →
      {row : (mesh : Region.Budget.Mesh ((cells.get index).budget.withDepthFloor (cells.get index).comparison.floor
        |>.withDepthFloor cells.depth)) × Region.Budget.Mesh.EdgeBank mesh //
          row.1 = (cells.get index).mesh.withDepthFloor cells.depth} := fun index =>
    let prepared := cells.get index
    prepare (faces.regularAt index).cell (faces.regularAt index).clearance degree
      (prepared.budget.withDepthFloor prepared.comparison.floor) prepared.mesh cells.depth
  let build := fun index => (make index).val
  let refined := DependentVector.ofFn build
  let canonical : CanonicalRows cells cells.depth :=
    ⟨refined, Nat.le_refl _, fun index => congrArg (fun row : (mesh : Region.Budget.Mesh
      ((cells.get index).budget.withDepthFloor (cells.get index).comparison.floor |>.withDepthFloor cells.depth)) ×
        Region.Budget.Mesh.EdgeBank mesh => row.1) (DependentVector.ofFn_get build index)
          |>.trans (make index).property⟩
  ⟨refined, canonical.properties⟩

end CellMeshes

end PuncturedFaces

set_option genInjectivity false in
/-- The original punctured-face bank, shared grid transports and all retained uniformly refined cell meshes.

The exact dependent view retains the original face, frame and edge owners.
Every ordinary cell keeps its input preparation and four-side comparison,
together with its actual uniform-depth mesh and stored move bank. The
supplied ambient box remains cached with its original bound identity.
-/
structure LiftedMeshes (bank : BranchGrid neighborhoods higher) (degree : Nat.Positive.RootDegree) : Type 2 where
  /-- The retained original ordinary-face and branch-hole partition. -/
  faces : PuncturedFaces bank
  /-- The retained shared grid frame bank. -/
  frames : Power.Grid.FrameBank bank.grid degree
  /-- The retained shared cached grid-edge transport bank. -/
  edges : Power.Grid.EdgeBank frames
  /-- The retained cell budgets, meshes and grid comparisons. -/
  cells : faces.CellMeshes edges
  /-- The retained uniformly refined cell meshes and move banks. -/
  refined : PuncturedFaces.CellMeshes.Refinement cells
  /-- The retained grid ambient box with its identity to the branch grid ambient. -/
  ambientData : {ambient : Rational.Box // ambient = bank.ambient}

namespace LiftedMeshes

variable {degree : Nat.Positive.RootDegree}

/-- Read the same supplied actual ambient box retained by the original whole-bank preparation. -/
@[expose] def ambient (prepared : LiftedMeshes bank degree) : Rational.Box := prepared.ambientData.val

/-- The retained ambient box is the same actual grid ambient. -/
theorem ambient_eq (prepared : LiftedMeshes bank degree) :
    prepared.ambient = bank.ambient :=
  prepared.ambientData.property

/-- Construct every original grid owner and ordinary lifted cell mesh from the retained branch grid.

The constructor prepares the original face partition, complete grid frame
bank and edge transports once. It stores one preparation per ordinary face,
computes their common depth and retains every actual refined mesh and move
bank. No numerical budget, successful comparison or closing certificate is
supplied by the caller; the ambient value retains its actual grid identity.
-/
def ofBank (bank : BranchGrid neighborhoods higher) (ambient : Rational.Box)
    (ambient_eq : ambient = bank.ambient)
    (degree : Nat.Positive.RootDegree) (sameDegree : degree.value = sheets) (atLeastTwo : 2 ≤ degree.value) :
    LiftedMeshes bank degree :=
  let faces := PuncturedFaces.ofBank bank
  let ownersAt := fun (grid : ClearGrid curve.polynomial ambient) =>
    let frames := Power.Grid.FrameBank.ofGrid grid degree atLeastTwo
    let edges := Power.Grid.EdgeBank.ofFrames frames atLeastTwo
    (⟨⟨frames, edges⟩, rfl⟩ : {owners : (frames : Power.Grid.FrameBank grid degree) × Power.Grid.EdgeBank frames //
      owners.2 = Power.Grid.EdgeBank.ofFrames owners.1 atLeastTwo})
  let prepareOwners := Eq.ndrec
    (motive := fun ambient => ∀ grid : ClearGrid curve.polynomial ambient,
      {owners : (frames : Power.Grid.FrameBank grid degree) × Power.Grid.EdgeBank frames //
        owners.2 = Power.Grid.EdgeBank.ofFrames owners.1 atLeastTwo}) ownersAt ambient_eq
  let owners := prepareOwners bank.grid
  let frames := owners.val.1
  let edges := owners.val.2
  let cells := PuncturedFaces.CellMeshes.ofFaces faces ambient ambient_eq sameDegree atLeastTwo frames edges
    owners.property
  let refined := cells.refine ambient ambient_eq
  ⟨faces, frames, edges, cells, refined, ⟨ambient, ambient_eq⟩⟩

end LiftedMeshes

/-- A shared proper dyadic leaf retaining its exact original ordinary affine cell. -/
abbrev RegularLeaf (bank : BranchGrid neighborhoods higher) :=
  Mesh.Leaf (fun face : RegularFace bank => face.cell.box)

namespace RegularLeaf

/-- Restrict the original parent's cached positive polynomial margin to the same retained leaf. -/
@[expose] def clearance (leaf : RegularLeaf bank) : Clearance.Box.Region.RegionClearance curve.polynomial leaf.box :=
  leaf.parent.clearance.restrict leaf.refines

/-- The retained leaf keeps the exact original parent's positive margin value. -/
theorem clearance_bound (leaf : RegularLeaf bank) : leaf.clearance.bound = leaf.parent.clearance.bound := rfl

end RegularLeaf

/-- The common coordinate mesh indexed by the same original punctured-face owner and ordinary affine cell spine. -/
abbrev PuncturedMesh (faces : PuncturedFaces bank) (depth : Nat) :=
  Mesh faces faces.regulars (fun face => face.cell.box) depth

namespace PuncturedMesh

variable {faces : PuncturedFaces bank} {depth : Nat}

/-- Materialize the shared coordinate triangulation on the same retained ordinary affine cells. -/
@[expose] def ofFaces (faces : PuncturedFaces bank) (depth : Nat) : PuncturedMesh faces depth :=
  Mesh.build faces faces.regulars (fun face => face.cell.box) (fun face => face.cell.box_proper) depth

/-- The actual retained mesh boundary equals the original ordinary-cell boundary sum. -/
theorem boundary_eq_regular (surface : PuncturedMesh faces depth)
    (primitive : Gaussian.Basic.Canonical → PrimitivePoint) :
    edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      CellBoundary.sumValues (fun face => (Mesh.primitiveEdges primitive depth).cellBoundary face.cell)
        faces.regulars := surface.boundary_eq_parents primitive

/-- The retained ordinary-cell mesh boundary equals its actual exterior and inward original branch-hole walks. -/
theorem boundary_eq_exterior_sub_holes (surface : PuncturedMesh faces depth)
    (primitive : Gaussian.Basic.Canonical → PrimitivePoint) :
    edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      (Mesh.primitiveEdges primitive depth).perimeter bank.grid +
        CellBoundary.sumValues (fun hole => (Mesh.primitiveEdges primitive depth).walk hole.inwardBoundary)
          faces.holes := by
  rw [boundary_eq_regular surface primitive]
  have regular := CellBoundary.sumValues_congr
    (fun face : RegularFace bank => (Mesh.primitiveEdges primitive depth).walk face.boundary)
    (fun face => (Mesh.primitiveEdges primitive depth).cellBoundary face.cell) faces.regulars
    (fun face _ => CellBoundary.Cell.boundaryWalk_value face.cell face.member _)
  rw [← regular]
  exact faces.boundary_eq_exterior_sub_holes _

end PuncturedMesh

namespace Framed

variable {original : BranchGrid neighborhoods higher} {framed : Framed original}

/-- The actual retained mesh boundary reads the enclosing original frame and all inward original branch-hole loops. -/
theorem mesh_boundary_eq_exterior_and_holes {faces : PuncturedFaces framed.bank} {depth : Nat}
    (surface : PuncturedMesh faces depth) (primitive : Gaussian.Basic.Canonical → PrimitivePoint) :
    edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      (Mesh.primitiveEdges primitive depth).walk framed.exterior +
        CellBoundary.sumValues (fun hole => (Mesh.primitiveEdges primitive depth).walk hole.inwardBoundary)
          faces.holes := by
  rw [PuncturedMesh.boundary_eq_exterior_sub_holes surface primitive]
  exact congrArg (fun exterior => exterior + _)
    (FramedClearGrid.AmbientFrame.boundary_value framed.frame _).symm

end Framed

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
