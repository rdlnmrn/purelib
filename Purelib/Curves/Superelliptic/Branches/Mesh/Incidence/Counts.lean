module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Fibres
import Purelib.Curves.Superelliptic.Branches.Mesh.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.RootIsolation.Power.Mesh
import Purelib.Data.Fin.Family.Sums
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Triangulation.Euler.Cells
import Purelib.Tactic.QuotientFreeOmega

/-!
# Ordinary fine faces and boundary sources by their original sheet counts

Each retained leaf contributes its two original base faces. Every
uncancelled signed boundary source contributes its complete original sheet
block, with the zero-sheet occurrence identifying that same source once.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Int
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

/-- The base face size of the same original bounded regular cell, with zero beyond the original face table. -/
private def baseFaceSize (refined : Refinement cells chosenDepth) (index : Nat) : Nat :=
  if bound : index < faces.regulars.length then (refined.mesh ⟨index, bound⟩).leaves.length * 2 else 0

/-- Count the two original base triangle halves of every retained fine regular leaf. -/
def baseFaceCount (refined : Refinement cells chosenDepth) : Nat :=
  Fin.Family.total faces.regulars.length (baseFaceSize refined)

/-- The actual fine base face count has two halves per uniformly refined leaf of each original regular cell. -/
theorem baseFaceCount_eq (refined : Refinement cells chosenDepth) :
    refined.baseFaceCount = faces.regulars.length * (4 ^ chosenDepth * 2) := by
  refine (Fin.Family.total_congr faces.regulars.length (baseFaceSize refined) (fun _ => 4 ^ chosenDepth * 2)
    ?_).trans (Fin.Family.total_const _ _)
  intro index bound
  let face : Fin faces.regulars.length := ⟨index, bound⟩
  have leaves := (refined.mesh face).leafCount.trans (congrArg (4 ^ ·) (refined.depth_eq face))
  exact (dite_eq_left bound).trans (congrArg (· * 2) leaves)

namespace Exteriors.Sewing.Vertices.Meshes.Incidence

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Each actual assembled triangle is included in the original degree-fold refinement of its base face count.

The same assembly size table reads each original retained cell's triangle
bound. The two halves and complete sheet family are those of that cell's
actual saved leaf triangulation.
-/
theorem faceCount_eq (assembly : Incidence meshes) :
    assembly.count = degree.value * refined.baseFaceCount := by
  let rows := faces.regulars.length
  let width := 4 ^ chosenDepth
  let count := degree.value
  have total := Fin.Family.total_congr rows (sizeAt assembly.sizes) (fun _ => width * (2 * count)) (by
    intro index bound
    let face : Fin faces.regulars.length := ⟨index, bound⟩
    exact (assembly.sizes_eq face).trans ((refined.mesh face).triangleCount.trans
      (congrArg (fun depth => 4 ^ depth * (2 * count)) (refined.depth_eq face))))
  have actual : assembly.count = rows * (width * (2 * count)) :=
    assembly.count_eq.trans (total.trans (Fin.Family.total_const _ _))
  calc
    assembly.count = rows * (width * (2 * count)) := actual
    _ = rows * ((width * 2) * count) := congrArg (rows * ·) (Nat.mul_assoc _ _ _).symm
    _ = (rows * (width * 2)) * count := (Nat.mul_assoc _ _ _).symm
    _ = count * (rows * (width * 2)) := Nat.mul_comm _ _
    _ = degree.value * refined.baseFaceCount := congrArg (degree.value * ·) (refined.baseFaceCount_eq).symm

namespace BoundaryPreparation

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}

/-- Enumerate the actual surviving signed boundary sources at their retained zero source sheets.

Each position in the exact remaining incidence word keeps its actual
cached origin. This list keeps the residual order and uses no geometric
edge or root lookup.
-/
def baseBoundarySources (prepared : assembly.BoundaryPreparation sides) :
    List (Fin assembly.triangulation.boundary.length) :=
  (List.ofFn fun position : Fin assembly.triangulation.boundary.length => position).filter
    fun position => decide ((prepared.origins.get position).sheet.val = 0)

/-- A selected boundary source has the original zero source sheet in its cached origin. -/
theorem mem_baseBoundarySources (prepared : assembly.BoundaryPreparation sides)
    (position : Fin assembly.triangulation.boundary.length) :
    position ∈ prepared.baseBoundarySources ↔ (prepared.origins.get position).sheet = ⟨0, degree.positive⟩ := by
  constructor
  · intro member
    exact Fin.ext (of_decide_eq_true (Filter.mem_filter.mp member).2)
  · intro zero
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩, decide_eq_true (congrArg Fin.val zero)⟩

/-- The selected original residual positions have no duplicate occurrences. -/
theorem baseBoundarySources_nodup (prepared : assembly.BoundaryPreparation sides) :
    prepared.baseBoundarySources.Nodup :=
  Filter.pairwise_filter _ (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ same => same)

/-- Every original lift of a surviving boundary source occurs in the same retained residual word. -/
private theorem all_source_sheets_mem (prepared : assembly.BoundaryPreparation sides)
    (position : Fin assembly.triangulation.boundary.length) (sheet : Fin degree.value) :
    identified.occurrenceEdge (prepared.origins.get position).occurrence sheet ∈ assembly.triangulation.boundary :=
  let origin := prepared.origins.get position
  (assembly.occurrence_boundary_iff (sides.get origin.occurrenceIndex) sheet).mpr
    (origin.not_regular sides prepared.connections (List.getElem_mem position.isLt))

/-- Equal original directed sources at the retained zero sheet identify the identical residual position. -/
private theorem baseBoundarySource_injective (prepared : assembly.BoundaryPreparation sides)
    {first last : Fin assembly.triangulation.boundary.length}
    (firstMember : first ∈ prepared.baseBoundarySources) (lastMember : last ∈ prepared.baseBoundarySources)
    (same : (prepared.origins.get first).occurrence = (prepared.origins.get last).occurrence) :
    first = last := by
  let firstOrigin := prepared.origins.get first
  let lastOrigin := prepared.origins.get last
  have sheets := ((prepared.mem_baseBoundarySources first).mp firstMember).trans
    (((prepared.mem_baseBoundarySources last).mp lastMember).symm)
  have equal := firstOrigin.edge_eq.symm.trans
    ((congrArg₂ identified.occurrenceEdge same sheets).trans lastOrigin.edge_eq)
  exact Fin.ext (Nodup.getElem_index_injective assembly.boundary_nodup first.isLt last.isLt equal)

/-- Equal directed base-coordinate keys identify the same selected original signed boundary source. -/
theorem baseBoundarySource_key_injective (prepared : assembly.BoundaryPreparation sides)
    {first last : Fin assembly.triangulation.boundary.length}
    (firstMember : first ∈ prepared.baseBoundarySources) (lastMember : last ∈ prepared.baseBoundarySources)
    (same : (prepared.origins.get first).occurrence.key = (prepared.origins.get last).occurrence.key) :
    first = last :=
  prepared.baseBoundarySource_injective firstMember lastMember
    ((prepared.origins.get first).occurrence.eq_of_key _ same)

/-- Every surviving edge has its original signed source represented at the same retained zero sheet. -/
theorem baseBoundarySource_exists (prepared : assembly.BoundaryPreparation sides)
    (position : Fin assembly.triangulation.boundary.length) :
    ∃ source ∈ prepared.baseBoundarySources,
      (prepared.origins.get source).occurrence = (prepared.origins.get position).occurrence := by
  let original := prepared.origins.get position
  let zero : Fin degree.value := ⟨0, degree.positive⟩
  obtain ⟨index, bound, same⟩ := Membership.getElem_of_mem (prepared.all_source_sheets_mem position zero)
  let source : Fin assembly.triangulation.boundary.length := ⟨index, bound⟩
  let origin := prepared.origins.get source
  have recovered := (identified.occurrenceEdge_eq_iff _ _ _ _).mp (origin.edge_eq.trans same)
  exact ⟨source, (prepared.mem_baseBoundarySources source).mpr recovered.2, recovered.1⟩

/-- Materialize the complete original sheet block of each supplied signed boundary source position. -/
def boundarySourceBlocks (prepared : assembly.BoundaryPreparation sides)
    (sources : List (Fin assembly.triangulation.boundary.length)) : List (Stokes.OrientedEdge vertices.count) :=
  sources.flatMap fun position =>
    let occurrence := (prepared.origins.get position).occurrence
    List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge occurrence sheet

/-- The original source blocks read the stored occurrence and its complete ordered sheet list. -/
theorem boundarySourceBlocks_eq (prepared : assembly.BoundaryPreparation sides)
    (sources : List (Fin assembly.triangulation.boundary.length)) :
    prepared.boundarySourceBlocks sources = sources.flatMap fun position =>
      let occurrence := (prepared.origins.get position).occurrence
      List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge occurrence sheet := by
  unfold boundarySourceBlocks
  rfl

/-- The complete sheet blocks of the selected signed base sources retain the exact original residual word. -/
theorem boundary_reordering_sourceBlocks (prepared : assembly.BoundaryPreparation sides) :
    Stokes.EdgeReordering assembly.triangulation.boundary
      (prepared.boundarySourceBlocks prepared.baseBoundarySources) := by
  let block := fun position => List.ofFn fun sheet : Fin degree.value =>
    identified.occurrenceEdge (prepared.origins.get position).occurrence sheet
  have unique : (prepared.boundarySourceBlocks prepared.baseBoundarySources).Nodup := by
    apply Nodup.flatMap block prepared.baseBoundarySources_nodup
    · intro position _
      apply OfFn.Nodup.nodup_ofFn_of_injective
      intro first last same
      exact ((identified.occurrenceEdge_eq_iff _ _ _ _).mp same).2
    · intro first firstMember last lastMember different edge firstBlock lastBlock
      obtain ⟨firstSheet, firstRead⟩ := OfFn.Basic.mem_ofFn.mp firstBlock
      obtain ⟨lastSheet, lastRead⟩ := OfFn.Basic.mem_ofFn.mp lastBlock
      have same := ((identified.occurrenceEdge_eq_iff _ _ firstSheet lastSheet).mp
        (firstRead.trans lastRead.symm)).1
      exact different (prepared.baseBoundarySource_injective firstMember lastMember same)
  apply Stokes.EdgeReordering.ofPerm
  apply Permutation.of_nodup_mem_iff assembly.boundary_nodup unique
  intro edge
  constructor
  · intro member
    obtain ⟨index, bound, same⟩ := Membership.getElem_of_mem member
    let position : Fin assembly.triangulation.boundary.length := ⟨index, bound⟩
    let original := prepared.origins.get position
    obtain ⟨source, selected, sourceRead⟩ := prepared.baseBoundarySource_exists position
    have read := (congrArg (fun occurrence => identified.occurrenceEdge occurrence original.sheet) sourceRead).trans
      (original.edge_eq.trans same)
    exact Flatten.mem_flatMap.mpr ⟨source, selected, OfFn.Basic.mem_ofFn.mpr ⟨original.sheet, read⟩⟩
  · intro member
    obtain ⟨source, _, inBlock⟩ := Flatten.mem_flatMap.mp member
    obtain ⟨sheet, same⟩ := OfFn.Basic.mem_ofFn.mp inBlock
    exact same ▸ prepared.all_source_sheets_mem source sheet

/-- Every retained signed base boundary source contributes exactly its complete original sheet block. -/
theorem boundaryCount_eq (prepared : assembly.BoundaryPreparation sides) :
    assembly.triangulation.boundary.length = degree.value * prepared.baseBoundarySources.length := by
  have blocks : (prepared.boundarySourceBlocks prepared.baseBoundarySources).length =
      prepared.baseBoundarySources.length * degree.value :=
    Flatten.flatMap_length_of_constant _ _ _ (fun _ _ => OfFn.Basic.length_ofFn)
  exact (Stokes.EdgeReordering.length_eq prepared.boundary_reordering_sourceBlocks).trans
    (blocks.trans (Nat.mul_comm _ _))

end BoundaryPreparation

/-- Eliminate the internal edge count using the original face-side incidence balance. -/
private theorem twice_count (vertex boundary internal face : Nat) (incidence : 3 * face = boundary + 2 * internal) :
    2 * ((vertex : Int) - ((boundary + internal : Nat) : Int) + (face : Int)) =
      2 * (vertex : Int) - (boundary : Int) - (face : Int) := by
  omega0

/-- Factor a common integer multiplier through a difference using constructive integer arithmetic. -/
private theorem scale_subtraction (factor first last : Int) :
    factor * (first - last) = factor * first - factor * last := by
  have negative : factor * -last = -(factor * last) :=
    (Arithmetic.mul_comm factor (-last)).trans ((Arithmetic.neg_mul last factor).trans
      (congrArg Neg.neg (Arithmetic.mul_comm last factor)))
  exact (Arithmetic.mul_add factor first (-last)).trans (congrArg (factor * first + ·) negative)

/-- Twice the active fine Euler count factors over the original base inventories.

The vertices count only labels occurring in actual fine faces. The edges
and faces retain the same original incidence and residual occurrence
multiplicities. Its base factors are the used coordinate list, original
signed boundary sources, and the two retained base triangle halves per leaf.
-/
theorem twice_activeEuler_eq (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    {sides : sewing.Sides neighbors} (prepared : assembly.BoundaryPreparation sides)
    (active : assembly.triangulation.ActiveVertices) :
    2 * ((active.labels.length : Int) -
      ((assembly.triangulation.boundary.length + assembly.triangulation.internalEdges.length : Nat) : Int) +
      (assembly.count : Int)) =
      (degree.value : Int) *
        (2 * (refined.baseCoordinates.length : Int) - (prepared.baseBoundarySources.length : Int) -
          (refined.baseFaceCount : Int)) := by
  let degreeInt : Int := degree.value
  let baseVertices : Int := refined.baseCoordinates.length
  let baseBoundary : Int := prepared.baseBoundarySources.length
  let baseFaces : Int := refined.baseFaceCount
  have incidence := assembly.triangulation.cell_count
  have verticesEq : (active.labels.length : Int) = degreeInt * baseVertices :=
    (congrArg Int.ofNat (assembly.activeVertexCount_eq active)).trans (Int.natCast_mul _ _)
  have boundaryEq : (assembly.triangulation.boundary.length : Int) = degreeInt * baseBoundary :=
    (congrArg Int.ofNat prepared.boundaryCount_eq).trans (Int.natCast_mul _ _)
  have facesEq : (assembly.count : Int) = degreeInt * baseFaces :=
    (congrArg Int.ofNat assembly.faceCount_eq).trans (Int.natCast_mul _ _)
  have factor : 2 * (degreeInt * baseVertices) = degreeInt * (2 * baseVertices) :=
    (Arithmetic.mul_assoc _ _ _).symm.trans
      ((congrArg (· * baseVertices) (Arithmetic.mul_comm 2 degreeInt)).trans (Arithmetic.mul_assoc _ _ _))
  calc
    _ = 2 * (active.labels.length : Int) - (assembly.triangulation.boundary.length : Int) -
        (assembly.count : Int) := twice_count _ _ _ _ incidence
    _ = 2 * (degreeInt * baseVertices) - degreeInt * baseBoundary - degreeInt * baseFaces := by
      rewrite [verticesEq, boundaryEq, facesEq]
      rfl
    _ = degreeInt * (2 * baseVertices) - degreeInt * baseBoundary - degreeInt * baseFaces :=
      congrArg (fun doubled => doubled - degreeInt * baseBoundary - degreeInt * baseFaces) factor
    _ = _ :=
      (congrArg (· - degreeInt * baseFaces) (scale_subtraction _ _ _).symm).trans (scale_subtraction _ _ _).symm

end Exteriors.Sewing.Vertices.Meshes.Incidence

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
