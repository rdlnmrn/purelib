module
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftLines
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Boundary
import Purelib.Geometry.Triangles.Radial.Cell
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Exact intersections of paired original radial curvature cells -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (sum_cyclic)
open Purelib.Geometry.Triangles
open BoxRefinement (HalfspaceClip FaceContains Refinement coordinateCorner edgeSide)
open Crossing.Chain (point)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open FaceLift (ConvexWeights CurvatureObservation)
open Projection (Placed)

/-- The positively oriented reference triangle carrying the common child's original barycentric tags. -/
public def referenceTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- An original convex tag represents its own exact point of the common reference triangle. -/
public theorem referenceTriangle_contains (tag : ConvexWeights) :
    FaceContains referenceTriangle ⟨tag.val 1, tag.val 2⟩ := by
  apply LiesOnTriangle.ofWeights _ _ _ _ (tag.val 0) (tag.val 1) (tag.val 2)
    (tag.property.1 0) (tag.property.1 1) (tag.property.1 2)
  · exact sum_cyclic tag.val 0 ▸ tag.property.2
  · apply Point.ext
    · change tag.val 0 * 0 + tag.val 1 * 1 + tag.val 2 * 0 = tag.val 1
      ring1
    · change tag.val 0 * 0 + tag.val 1 * 0 + tag.val 2 * 1 = tag.val 2
      ring1

/-- The common barycentric weights of an actual member of the fixed reference triangle. -/
private def referenceTag (query : Point Rational) (inside : FaceContains referenceTriangle query) : ConvexWeights := by
  have bounds := (Radial.contains_iff query).mp inside
  let values : Fin 3 → Rational := Fin.cases (1 - query.x - query.y)
    (Fin.cases query.x (Fin.cases query.y Fin.elim0))
  have nonnegative : 0 ≤ 1 - query.x - query.y :=
    (show 1 - (query.x + query.y) = 1 - query.x - query.y by ring1) ▸ Arithmetic.sub_nonneg_direct bounds.2.2
  refine ⟨values, Fin.cases nonnegative (Fin.cases bounds.1 (Fin.cases bounds.2.1 (fun rest => Fin.elim0 rest))), ?_⟩
  rw [sum_cyclic _ 0]
  change 1 - query.x - query.y + query.x + query.y = 1
  ring1

/-- Each of the exact three original corner occurrences belongs to its own closed triangle. -/
private theorem contains_corner (triangle : CoordinateTriangle) (slot : Fin 3) :
    FaceContains triangle (point (coordinateCorner triangle slot)) := by
  have cases : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases cases slot with rfl | rfl | rfl
  · rw [show coordinateCorner triangle 0 = triangle.first from rfl]
    refine LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1
  · rw [show coordinateCorner triangle 1 = triangle.second from rfl]
    refine LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1
  · rw [show coordinateCorner triangle 2 = triangle.third from rfl]
    refine LiesOnTriangle.ofWeights _ _ _ _ 0 0 1 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1

/-- Original leaves of the shared clip as one signed-area-preserving refinement of its reference face. -/
public def clipRefinement {lines : List (Canonical × Canonical)}
    (clip : HalfspaceClip lines referenceTriangle) : Refinement referenceTriangle clip.work.leaves := by
  have initial : Refinement referenceTriangle ([] ++ [referenceTriangle] ++ []) := .original
  simpa only [List.nil_append, List.append_nil] using clip.work.refine [] [] initial

/-- All leaves of the cut arrangement recover the common child's exact signed reference area. -/
public theorem clipSplitArea {lines : List (Canonical × Canonical)}
    (clip : HalfspaceClip lines referenceTriangle) :
    CoordinateFan.areaSum clip.work.leaves = 1 / 2 :=
  (clipRefinement clip).area.trans
    (show coordinateTriangleArea referenceTriangle.first referenceTriangle.second referenceTriangle.third = 1 / 2 by
      decide +kernel)

/-- Read a retained leaf's original corner as a common-triangle tag, without choosing new coordinates. -/
public def clipCornerTag {lines : List (Canonical × Canonical)} (clip : HalfspaceClip lines referenceTriangle)
    (child : Fin clip.work.leaves.length) (slot : Fin 3) : ConvexWeights :=
  let triangle := clip.work.leaves.get child
  let query := point (coordinateCorner triangle slot)
  let inside := ((clipRefinement clip).cover query).mpr
    ⟨triangle, List.get_mem _ child, contains_corner triangle slot⟩
  referenceTag query inside

/-- The clipped leaf tag reads the same original rational corner and same cyclic slot. -/
public theorem clipCornerTag_read {lines : List (Canonical × Canonical)}
    (clip : HalfspaceClip lines referenceTriangle) (child : Fin clip.work.leaves.length) (slot : Fin 3) :
    (⟨(clipCornerTag clip child slot).val 1, (clipCornerTag clip child slot).val 2⟩ : Point Rational) =
      point (coordinateCorner (clip.work.leaves.get child) slot) := (rfl)

namespace Projection.Placed

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}
  {weights : Fin 3 → Rational} {seed : FaceLift mesh index weights} {spatial extra : Nat}
  {quarter : QuarterPeriod.Quadrature}

/-- A common tag lies in the original radial cell image with an exact parameter preimage. -/
public def nativeCellContains (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length)
    (tag : ConvexWeights) : Prop :=
  ∃ parameter : Point Rational, (original.parameterBox row column).Contains ⟨parameter.x, parameter.y⟩ ∧
    Radial.map.eval parameter = (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩

/-- Read the original radial parameter preimage of this placed common tag. -/
public theorem nativeCellContains_image (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length)
    (tag : ConvexWeights) (inside : placed.nativeCellContains rows original row column tag) :
    ∃ parameter : Point Rational, (original.parameterBox row column).Contains ⟨parameter.x, parameter.y⟩ ∧
      Radial.map.eval parameter = (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩ :=
  inside

/-- An admitted original parameter proves that a common tag belongs to the original radial cell image. -/
public theorem nativeCellContains_of_image (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length)
    (tag : ConvexWeights) (parameter : Point Rational)
    (inside : (original.parameterBox row column).Contains ⟨parameter.x, parameter.y⟩)
    (reads : Radial.map.eval parameter = (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩) :
    placed.nativeCellContains rows original row column tag :=
  ⟨parameter, inside, reads⟩

/-- Pull the four lines of the actual indexed original radial cell into this common triangle. -/
public def nativeCellLines (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length) :
    List (Canonical × Canonical) :=
  (Radial.cellLines (original.parameterBox row column)).map (placed.pullNativeLine rows)

/-- A common convex tag passes the four transported tests exactly when it lies in the original radial cell image. -/
public theorem nativeCellLines_inward_iff (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length)
    (tag : ConvexWeights) :
    (∀ cut ∈ placed.nativeCellLines rows original row column, 0 ≤ edgeSide cut ⟨tag.val 1, tag.val 2⟩) ↔
      placed.nativeCellContains rows original row column tag := by
  let region := original.parameterBox row column
  have scale : 0 ≤ region.xLower := by
    have endpoints := original.parameterBox_endpoints row column
    change 0 ≤ (original.parameterBox row column).xLower
    rw [endpoints.1]
    exact (Cell.dyadic_contained QuarterPeriod.span spatial (interval := original.cells.get row)
      (original.cells_eq ▸ List.getElem_mem row.isLt)).1.1
  let query := (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩
  refine Iff.trans ?_ (Radial.cellLines_image_iff region scale query)
  constructor
  · intro accepts line member
    exact (placed.pullNativeLine_nonneg_iff rows line tag).mp
      (accepts _ (Map.mem_map_of_mem member))
  · intro accepts cut member
    obtain ⟨line, originalMember, read⟩ := Map.mem_map.mp member
    rw [← read]
    exact (placed.pullNativeLine_nonneg_iff rows line tag).mpr (accepts line originalMember)

end Projection.Placed

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {firstSeed : FaceLift first firstIndex firstWeights} {lastSeed : FaceLift last lastIndex lastWeights}
  {firstSpatial lastSpatial firstExtra lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}

/-- The exact common triangle cut only at the lines of the supplied two original radial cells.

Both placements share the same three original physical points. The eight
transported lines and the finite clipped leaf slots retain the original
radial cell selection from each source mesh.
-/
public def pairedCellClip (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length) (lastRow lastColumn : Fin lastRead.cells.length) :
    HalfspaceClip (firstPlaced.nativeCellLines firstRows firstRead firstRow firstColumn ++
      lastPlaced.nativeCellLines lastRows lastRead lastRow lastColumn) referenceTriangle :=
  HalfspaceClip.build _ referenceTriangle

/-- The exact clipped leaves contain precisely the original pairs of radial cell images on this common child.

The statement includes contacts. The existing clipped leaf selection
retains vertices or segments that have zero area, as well as full leaves.
-/
public theorem pairedCellClip_cover (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length) (lastRow lastColumn : Fin lastRead.cells.length)
    (tag : ConvexWeights) :
    let query : Point Rational := ⟨tag.val 1, tag.val 2⟩
    let clip := pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      firstRow firstColumn lastRow lastColumn
    (firstPlaced.nativeCellContains firstRows firstRead firstRow firstColumn tag ∧
      lastPlaced.nativeCellContains lastRows lastRead lastRow lastColumn tag) ↔
        ∃ child, (clip.cells.get child).Contains query := by
  intro query clip
  have firstIff := firstPlaced.nativeCellLines_inward_iff firstRows firstRead firstRow firstColumn tag
  have lastIff := lastPlaced.nativeCellLines_inward_iff lastRows lastRead lastRow lastColumn tag
  have cover := clip.cover query
  constructor
  · intro ⟨one, two⟩
    apply cover.mp
    refine ⟨referenceTriangle_contains tag, fun cut member => ?_⟩
    rcases Membership.mem_append.mp member with member | member
    · exact (firstIff.mpr one) cut member
    · exact (lastIff.mpr two) cut member
  · intro hit
    have inside := (cover.mpr hit).2
    exact ⟨firstIff.mp (fun cut member => inside cut (Membership.mem_append.mpr (.inl member))),
      lastIff.mp (fun cut member => inside cut (Membership.mem_append.mpr (.inr member)))⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
