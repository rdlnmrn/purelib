module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Clip
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Refinement
-- Read the existing refinement's exact saved vector cache instead of rebuilding the projected points.
-- The original ofCorners and its zero-image constructor determine the stored target point function.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Polygon
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces
import Purelib.Tactic.Ring

/-! # Actual parallel transfers of the retained clipped source triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFace.Clipped

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (TriangleLocation trianglePoint)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Coordinates PlaneRestriction sum_cyclic trianglePosition)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip coordinateCorner)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (TriangleTransfer)

variable {box : Box} {equation : Sparse Rational 3} {partition : box.Partition} {input : SectionInput box}
  {volume : SectionVolume equation partition} {right : Prepared input equation} {leaf : Fin partition.leaves.length}
  {points : Fin 3 → Fin 3 → Rational} {proper : box.Proper} {direction : Fin 3 → Rational}
  {original : TriangleLocation partition leaf points}
  {saved : TriangleTransfer volume right.sections proper original direction}
  {face : TargetFace right saved.targetImage}
  {transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0}

/-- The exact planar vertex of the actual selected line-cut leaf. -/
@[expose] public def corner (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (slot : Fin 3) : Canonical :=
  coordinateCorner (clip.cells.work.leaves.get child) slot

/-- Recover the original normalized source row from the actual retained chart corner. -/
@[expose] public def sourceWeights (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (slot : Fin 3) : Fin 3 → Rational :=
  let tag := clip.corner child slot
  Fin.cases (1 - tag.re - tag.im) (Fin.cases tag.re (fun _ => tag.im))

/-- The recovered reference chart row has exact unit total. -/
public theorem sourceWeights_total (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (slot : Fin 3) : sumFin (clip.sourceWeights child slot) = 1 := by
  rw [sum_cyclic _ 0]
  let tag := clip.corner child slot
  change 1 - tag.re - tag.im + tag.re + tag.im = 1
  ring1

/-- The recovered weight row retains both coordinates of its original planar corner. -/
public theorem sourceWeights_parameter (clip : face.Clipped transverse)
    (child : Fin clip.cells.work.leaves.length) (slot : Fin 3) :
    TargetFaceRows.parameter (clip.sourceWeights child slot) = clip.corner child slot :=
  (rfl)

/-- An admitted original clipped corner maps to a convex row of that same original target triangle. -/
public def targetCoordinates (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (slot : Fin 3) (admitted : (clip.cells.cells.get child).selected slot = true) :
    Coordinates face.corners (trianglePosition (targetCorner saved) (clip.sourceWeights child slot)) := by
  let weights := clip.sourceWeights child slot
  let total := clip.sourceWeights_total child slot
  let vertex : HalfspaceClip.Vertex clip.cells := ⟨child, slot, clip.corner child slot, rfl, admitted⟩
  let row := clip.affineAt weights total
  refine ⟨⟨row.val.val, fun facet => ?_, row.val.property⟩, row.property⟩
  have inward := (PlaneRestriction.Bank.lines_iff clip.restrictions clip.constants vertex.position).mp
    vertex.inward facet
  rw [show vertex.position = TargetFaceRows.parameter weights from (clip.sourceWeights_parameter child slot).symm]
    at inward
  change 0 ≤ (clip.restrictions.get facet).chartLevel ⟨weights 1, weights 2⟩ at inward
  rw [(clip.restrictions.get facet).chartLevel_eq weights total] at inward
  exact inward.trans_eq (face.sourceCut_weight facet transverse weights row)

/-- The physical source corners are computed using the same exact source barycentric rows. -/
@[expose] public def sourcePoints (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length) :
    Fin 3 → Fin 3 → Rational :=
  fun slot => trianglePoint points (clip.sourceWeights child slot)

/-- The clipped source points stay in the same actual original source tetrahedron. -/
public def sourceLocation (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (nonnegative : ∀ slot weight, 0 ≤ clip.sourceWeights child slot weight) :
    TriangleLocation partition leaf (clip.sourcePoints child) :=
  TriangleLocation.ofCorners proper original.val.index fun slot =>
    original.atWeights proper (clip.sourceWeights child slot) (nonnegative slot) (clip.sourceWeights_total child slot)

/-- Each recovered closed source point remains a zero in that same original tetrahedron. -/
public theorem sourceLocation_zero (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (nonnegative : ∀ slot weight, 0 ≤ clip.sourceWeights child slot weight) (slot : Fin 3) :
    volume.affineValue ⟨leaf, ((clip.sourceLocation child nonnegative).atCorner proper slot).val⟩ = 0 := by
  let weights := clip.sourceWeights child slot
  let total := clip.sourceWeights_total child slot
  let old := original.atWeights proper weights (nonnegative slot) total
  let selected := (clip.sourceLocation child nonnegative).atCorner proper slot
  have reference := TriangleLocation.ofCorners_index proper original.val.index
    (fun i => original.atWeights proper (clip.sourceWeights child i) (nonnegative i)
      (clip.sourceWeights_total child i))
  have same : selected.val.index = old.val.index := (selected.property.trans reference).trans old.property.symm
  calc
    _ = volume.affineExtension leaf selected.val.index (clip.sourcePoints child slot) :=
      (volume.affineExtension_eq_value proper leaf selected.val).symm
    _ = volume.affineExtension leaf old.val.index (clip.sourcePoints child slot) :=
      congrArg (fun index => volume.affineExtension leaf index (clip.sourcePoints child slot)) same
    _ = volume.affineValue ⟨leaf, old.val⟩ := volume.affineExtension_eq_value proper leaf old.val
    _ = 0 := saved.source_zero_at weights (nonnegative slot) total

/-- A retained full clipped child realizes the exact restricted original parallel transfer. -/
public def transfer (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (nonnegative : ∀ slot weight, 0 ≤ clip.sourceWeights child slot weight) :
    {projected : TriangleTransfer volume right.sections proper (clip.sourceLocation child nonnegative) direction //
      projected.targetLeaf = saved.targetLeaf ∧ projected.target.val.index = saved.target.val.index} :=
  saved.refine (clip.sourceLocation child nonnegative) (clip.sourceWeights child) nonnegative
    (clip.sourceWeights_total child) (fun _ _ => rfl) (clip.sourceLocation_zero child nonnegative)

/-- The retained child target positions are the same exact affine combinations of the original target corners. -/
public theorem transfer_targetPoints (clip : face.Clipped transverse)
    (child : Fin clip.cells.work.leaves.length)
    (nonnegative : ∀ slot weight, 0 ≤ clip.sourceWeights child slot weight) (slot axis : Fin 3) :
    (clip.transfer child nonnegative).val.targetPoints slot axis =
      trianglePoint saved.targetPoints (clip.sourceWeights child slot) axis := by
  let row (i : Fin 3) := DependentVector.ofFn (trianglePoint saved.targetPoints (clip.sourceWeights child i))
  let bank := DependentVector.ofFn row
  change (bank.get slot).get axis = _
  exact (congrArg (fun values : DependentVector (fun _ : Fin 3 => Rational) => values.get axis)
    (DependentVector.ofFn_get row slot)).trans (DependentVector.ofFn_get _ axis)

/-- The transferred child's spatial vertex is the exact weighted target position used by the retained row. -/
public theorem transfer_corner (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length)
    (nonnegative : ∀ slot weight, 0 ≤ clip.sourceWeights child slot weight) (slot : Fin 3) :
    targetCorner (clip.transfer child nonnegative).val slot =
      trianglePosition (targetCorner saved) (clip.sourceWeights child slot) :=
  Vector3.ext
    (clip.transfer_targetPoints child nonnegative slot 0)
    (clip.transfer_targetPoints child nonnegative slot 1)
    (clip.transfer_targetPoints child nonnegative slot 2)

set_option genInjectivity false in
/-- The selected original leaf has a checked full parallel transfer or retains its exact excluded slot. -/
public inductive Piece (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length) where
  /-- The selected-slot hull contributes no full triangle from this leaf. -/
  | lowerDimensional (slot : Fin 3) (inactive : (clip.cells.cells.get child).selected slot = false)
  /-- An original normalized source word has a negative coefficient. -/
  | outsideSource (slot weight : Fin 3) (negative : ¬ 0 ≤ clip.sourceWeights child slot weight)
  /-- All actual source corners transfer to the selected original target triangle. -/
  | accepted (nonnegative : ∀ slot weight, 0 ≤ clip.sourceWeights child slot weight)
      (projected : {image : TriangleTransfer volume right.sections proper
        (clip.sourceLocation child nonnegative) direction //
        image.targetLeaf = saved.targetLeaf ∧ image.target.val.index = saved.target.val.index})
      (rows : ∀ slot, Coordinates face.corners (targetCorner projected.val slot))

/-- Inspect the actual retained leaf without changing its source or target occurrence. -/
public def readPiece (clip : face.Clipped transverse) (child : Fin clip.cells.work.leaves.length) :
    clip.Piece child := by
  match Check.check (fun slot => (clip.cells.cells.get child).selected slot = true) with
  | .invalid slot missing =>
    cases read : (clip.cells.cells.get child).selected slot with
    | false => exact .lowerDimensional slot read
    | true => exact (missing read).elim
  | .valid present =>
    match Check.check (fun slot => ∀ weight, 0 ≤ clip.sourceWeights child slot weight) with
    | .valid nonnegative =>
      exact .accepted nonnegative (clip.transfer child nonnegative)
        (fun slot => (clip.transfer_corner child nonnegative slot).symm ▸
          clip.targetCoordinates child slot (present slot))
    | .invalid slot missing =>
      match Check.check (fun weight => 0 ≤ clip.sourceWeights child slot weight) with
      | .valid positive => exact (missing positive).elim
      | .invalid weight negative => exact .outsideSource slot weight negative

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFace.Clipped
