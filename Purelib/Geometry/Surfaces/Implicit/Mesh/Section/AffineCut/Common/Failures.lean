module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Geometry of actual common-cut diagnostics -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Arithmetic (sub_eq_add_neg_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Boundary (sub_nonpositive_iff)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra
  (TriangleFacetConforms axisNormal axisNormal_dot triangleCorners_above_of_side triangleCorners_below_of_side)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (Stage OnSide faceCorners level trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The chosen spatial coordinate reads the same weighted sum of the triangle's vertex coordinates. -/
private theorem triangleCoordinate (points : Fin 3 → Vector3 Rational) (weights : Fin 3 → Rational) (axis : Fin 3) :
    spatialCoordinate (trianglePosition points weights) axis =
      sumFin (fun slot => weights slot * spatialCoordinate (points slot) axis) := by
  have axes : ∀ direction : Fin 3, direction = 0 ∨ direction = 1 ∨ direction = 2 := by decide +kernel
  rcases axes axis with rfl | rfl | rfl <;> rfl

/-- Every current corner remains in any original box that contains all source face corners.

The same materialized original coordinate row supplies the three
nonnegative weights and their normalization. No current-point test is required.
-/
public theorem corners_inside {box : Box} {vertices faces : Nat}
    {source : Stokes.Triangulation vertices faces} {points : Fin vertices → Vector3 Rational}
    (stage : Stage source points) (inside : ∀ face slot, box.Contains (spatialCoordinate
      (faceCorners source points face slot))) (child : Fin stage.faceCount) (slot : Fin 3) :
    box.Contains (corners stage child slot) := by
  let row := (stage.coordinates.get child).get slot
  let parent := stage.parent child
  let weight := row.val.val
  have nonneg := row.val.property.1
  have total := row.val.property.2
  intro axis
  have low := sumFin_le (fun corner =>
    Arithmetic.mul_le_mul_of_nonneg_left_direct (inside parent corner axis).1 (nonneg corner))
  have high := sumFin_le (fun corner =>
    Arithmetic.mul_le_mul_of_nonneg_left_direct (inside parent corner axis).2 (nonneg corner))
  change sumFin (fun corner => weight corner * (box.axis axis).lower) ≤ _ at low
  change _ ≤ sumFin (fun corner => weight corner * (box.axis axis).upper) at high
  change sumFin weight = 1 at total
  rw [sumFin_mul_right, total, one_mul] at low high
  have read : spatialCoordinate (faceCorners stage.owner stage.point child slot) axis =
      sumFin (fun corner => weight corner * spatialCoordinate (faceCorners source points parent corner) axis) :=
    (congrArg (fun point => spatialCoordinate point axis) row.property).symm.trans
      (triangleCoordinate (faceCorners source points parent) weight axis)
  change (box.axis axis).Contains (spatialCoordinate (faceCorners stage.owner stage.point child slot) axis)
  rw [read]
  exact ⟨low, high⟩

/-- The root covers every actual corner of every stage of the original checked section mesh. -/
public theorem mesh_corners_inside {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
    {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
    (mesh : SectionMesh proposal)
    (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (child : Fin stage.faceCount) (slot : Fin 3) : box.Contains (corners stage child slot) := by
  refine corners_inside stage (fun face position => ?_) child slot
  let corner : Corner mesh.owner := ⟨face, position⟩
  change box.Contains (spatialCoordinate ((proposal.keys corner.vertex).position prepared.ambient.proposal.positions))
  rw [mesh.corner_position prepared.ambient.proposal.positions corner]
  exact prepared.sourceKey_inside face position

/-- The three original coordinate readings reconstruct the same spatial vector. -/
private theorem reconstruct (point : Vector3 Rational) :
    (⟨spatialCoordinate point 0, spatialCoordinate point 1, spatialCoordinate point 2⟩ : Vector3 Rational) = point := by
  cases point
  rfl

/-- A coordinate plane reads the displacement from its exact original bound. -/
private theorem axisLevel (axis : Fin 3) (bound : Rational) (point : Vector3 Rational) :
    level ⟨axisNormal axis, -bound⟩ point = spatialCoordinate point axis - bound := by
  have read : (axisNormal axis).dot point = spatialCoordinate point axis :=
    (congrArg (axisNormal axis).dot (reconstruct point)).symm.trans (axisNormal_dot axis (spatialCoordinate point))
  change (axisNormal axis).dot point + -bound = _
  rw [read, sub_eq_add_neg_direct]

/-- The weak sides of an actual axis plane read the same weak coordinate inequalities. -/
private theorem axisSide {points : Fin 3 → Vector3 Rational} (axis : Fin 3) (bound : Rational)
    (side : OnSide ⟨axisNormal axis, -bound⟩ points) :
    (∀ corner, bound ≤ spatialCoordinate (points corner) axis) ∨
      (∀ corner, spatialCoordinate (points corner) axis ≤ bound) := by
  rcases side with above | below
  · exact Or.inl (fun corner => Arithmetic.le_of_sub_nonneg_direct
      (axisLevel axis bound (points corner) ▸ above corner))
  · exact Or.inr (fun corner => sub_nonpositive_iff.mp (axisLevel axis bound (points corner) ▸ below corner))

/-- The actual oriented facet level is the same level checked by the original corner inspector. -/
private theorem facetSide {points : Fin 3 → Vector3 Rational} (leaf : Box) (tetrahedron : Fin 6) (facet : Fin 4)
    (side : OnSide (leaf.tetrahedronWeightPlane tetrahedron facet) points) :
    TriangleFacetConforms leaf tetrahedron facet (fun corner => spatialCoordinate (points corner)) := by
  rcases side with above | below
  · apply Or.inl
    intro corner
    change 0 ≤ level (leaf.tetrahedronWeightPlane tetrahedron facet) _
    rw [reconstruct]
    exact above corner
  · apply Or.inr
    intro corner
    change level (leaf.tetrahedronWeightPlane tetrahedron facet) _ ≤ 0
    rw [reconstruct]
    exact below corner

namespace ChildCheck

variable {box : Box} {first last : box.Partition} {shared : CommonRefinement first last}
  {points : Fin 3 → Vector3 Rational}

/-- An original reported repair always cuts across the actual failed triangle.

For a box failure, the exact barycenter lies in the selected leaf, so
its weak side cannot contain a corner strictly beyond the failed bound.
An original tetrahedron facet failure already asserts this same straddle.
-/
public theorem repairPlane_straddles
    (saved : ChildCheck shared (fun corner => spatialCoordinate (points corner))) {plane : Plane3 Rational}
    (reads : saved.repairPlane = some plane) : ¬ OnSide plane points := by
  intro side
  obtain ⟨origin, selected, fromOrigin⟩ := saved.repairPlane_origin reads
  rw [← fromOrigin] at side
  cases saved with
  | outsideRoot _ _ => cases selected
  | inspected leaf observation =>
    cases observation with
    | located _ _ => cases selected
    | firstFacet tetrahedron facet failed =>
      have same : (leaf.val, PlaneLocation.firstFacet tetrahedron facet) = origin := Option.some.inj selected
      rw [← same] at side
      exact failed (facetSide _ tetrahedron facet side)
    | lastFacet tetrahedron facet failed =>
      have same : (leaf.val, PlaneLocation.lastFacet tetrahedron facet) = origin := Option.some.inj selected
      rw [← same] at side
      exact failed (facetSide _ tetrahedron facet side)
    | outside corner axis failed =>
      let range := (shared.partition.leaves.get leaf.val).axis axis
      have same : (leaf.val, PlaneLocation.boundary axis
          (if spatialCoordinate (points corner) axis < range.lower then false else true)) = origin :=
        Option.some.inj selected
      rw [← same] at side
      by_cases low : spatialCoordinate (points corner) axis < range.lower
      · rw [ite_eq_left low] at side
        have below := axisSide axis range.lower side
        exact not_lt_of_ge (triangleCorners_above_of_side axis (leaf.property axis).1 below corner) low
      · rw [ite_eq_right low] at side
        have above := axisSide axis range.upper side
        exact failed ⟨Arithmetic.le_of_not_gt_direct low,
          triangleCorners_below_of_side axis (leaf.property axis).2
            (above.elim Or.inr Or.inl) corner⟩

/-- A row whose three original corners fit the root cannot be both unlocated and without a repair plane. -/
public theorem noRepair_false (saved : ChildCheck shared (fun corner => spatialCoordinate (points corner)))
    (inside : ∀ corner, box.Contains (spatialCoordinate (points corner)))
    (missing : ¬ saved.Located) (noRepair : saved.repairPlane = none) : False := by
  have noSource := saved.repairPlane_eq_none.mp noRepair
  cases saved with
  | outsideRoot corner failed => exact failed (inside corner)
  | inspected _ observation =>
    cases observation with
    | located _ _ => exact missing True.intro
    | outside _ _ _ | firstFacet _ _ _ | lastFacet _ _ _ => cases noSource

/-- Every unlocated row in a covered root supplies a genuine cutting plane of its own observed failure. -/
public theorem needsRepair (saved : ChildCheck shared (fun corner => spatialCoordinate (points corner)))
    (inside : ∀ corner, box.Contains (spatialCoordinate (points corner))) (missing : ¬ saved.Located) :
    ∃ plane, saved.repairPlane = some plane ∧ ¬ OnSide plane points := by
  cases request : saved.repairPlane with
  | none => exact (saved.noRepair_false inside missing request).elim
  | some plane => exact ⟨plane, rfl, saved.repairPlane_straddles request⟩

end ChildCheck

/-- A failed checked-mesh row always has a genuine repair of its own original source.

The same geometric corner banks prove root membership and select the
same diagnostic plane. This proof applies after any number of accepted cuts.
-/
public theorem mesh_child_needsRepair {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
    {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
    {target : box.Partition} {shared : CommonRefinement input.partition target}
    (mesh : SectionMesh proposal) (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (survey : Survey shared stage) (child : Fin stage.faceCount) (missing : ¬ (survey.get child).Located) :
    ∃ plane, (survey.get child).repairPlane = some plane ∧ ¬ OnSide plane (faceCorners stage.owner stage.point child) :=
  (survey.get child).needsRepair (mesh_corners_inside mesh stage child) missing

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
