module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget.SideDisplacement
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.List.Fold
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! Signed target area of a nested rectangle cut from its two original source faces. -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open ClippedTriangle.Fan
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Polygon

/-- Translate a physical coordinate by the original source corner. -/
private def translated (anchor value : Canonical) : Canonical :=
  ⟨value.re - anchor.re, value.im - anchor.im⟩

/-- The endpoint potential for the change of shoelace origin. -/
private def correction (anchor value : Canonical) : Rational :=
  (value.re * anchor.im - anchor.re * value.im) / 2

/-- The shoelace translation is an exact endpoint coboundary on each original edge. -/
private theorem translate_edge (anchor first last : Canonical) :
    CoordinateBoundary.edgeArea (translated anchor first) (translated anchor last) =
      CoordinateBoundary.edgeArea first last + (correction anchor last - correction anchor first) := by
  dsimp only [CoordinateBoundary.edgeArea, translated, correction]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The orientation-preserving translation keeps every original edge occurrence. -/
private theorem translate_edgeSum {n : Nat} (anchor : Canonical) (coordinates : Fin n → Canonical)
    (bank : List (Stokes.OrientedEdge n)) :
    CoordinateBoundary.edgeSum (fun index => translated anchor (coordinates index)) bank =
      CoordinateBoundary.edgeSum coordinates bank + endpointSum (fun index => correction anchor (coordinates index))
        bank := by
  induction bank with
  | nil => change (0 : Rational) = 0 + 0; ring1
  | cons edge rest ih =>
      change CoordinateBoundary.edgeArea (translated anchor (coordinates edge.start))
        (translated anchor (coordinates edge.finish)) + CoordinateBoundary.edgeSum
        (fun index => translated anchor (coordinates index)) rest =
        (CoordinateBoundary.edgeArea (coordinates edge.start) (coordinates edge.finish) +
          CoordinateBoundary.edgeSum coordinates rest) +
        (correction anchor (coordinates edge.finish) - correction anchor (coordinates edge.start) +
          endpointSum (fun index => correction anchor (coordinates index)) rest)
      rw [translate_edge, ih]
      ring1

/-- The exact retained boundary and exposed area can use any fixed translated origin. -/
private theorem index_area_translated (target : Box) (proper : target.Proper)
    (original : CoordinateTriangle) (anchor : Canonical) :
    let leaves := (boxLineSequence target original).leaves
    let work := filteredIncidence target original
    let vertices := CoordinateTriangulation.triangleVertices leaves
    let coordinates := CoordinateTriangulation.vertexAt vertices
    cellArea target original =
      CoordinateBoundary.edgeSum (fun index => translated anchor (coordinates index))
        ((work.boundarySides ++ work.exposedSides).map (edge cornerIndex)) := by
  let work := filteredIncidence target original
  let coordinates := CoordinateTriangulation.vertexAt
    (CoordinateTriangulation.triangleVertices (boxLineSequence target original).leaves)
  have originalArea := work.cellArea_eq_boundary proper
  have balance := work.boundary_exposed_endpoint_zero (fun index => correction anchor (coordinates index))
  have translatedArea := translate_edgeSum anchor coordinates ((work.boundarySides ++ work.exposedSides).map
    (edge cornerIndex))
  rw [balance] at translatedArea
  apply originalArea.trans
  exact (translatedArea.trans (by ring1)).symm

/-- The translated shoelace contribution of one actual coordinate pair. -/
public def pairArea (anchor : Canonical) (ends : Canonical × Canonical) : Rational :=
  CoordinateBoundary.edgeArea (translated anchor ends.1) (translated anchor ends.2)

/-- The translated pair at the zero origin reads the original directed edge area. -/
public theorem pairArea_zero (ends : Canonical × Canonical) :
    CoordinateBoundary.edgeArea ends.1 ends.2 = pairArea ⟨0, 0⟩ ends := by
  unfold pairArea translated
  dsimp only [CoordinateBoundary.edgeArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The translated index fold reads exactly the actual original endpoint pairs. -/
private theorem index_area_pairs {faces : List CoordinateTriangle} (anchor : Canonical)
    (bank : List (IndexedSide faces)) :
    CoordinateBoundary.edgeSum
      (fun index => translated anchor (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices faces) index)) (bank.map (edge cornerIndex)) =
      (bank.map fun side => pairArea anchor (sourceCoordinates faces side.val)).sum := by
  induction bank with
  | nil => rfl
  | cons side rest ih =>
      let coordinates := CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces)
      let indexed := edge cornerIndex side
      have same := edge_coordinates cornerIndex coordinates cornerIndex_coordinates side
      change CoordinateBoundary.edgeArea (translated anchor (coordinates indexed.start))
          (translated anchor (coordinates indexed.finish)) +
          CoordinateBoundary.edgeSum (fun v => translated anchor (coordinates v))
            (rest.map (edge cornerIndex)) =
        pairArea anchor (sourceCoordinates faces side.val) +
          (rest.map fun child => pairArea anchor (sourceCoordinates faces child.val)).sum
      exact congrArg₂ (· + ·) (congrArg (pairArea anchor) same) ih

/-- The clipped area is the translated shoelace sum of its same actual original incidence pairs. -/
private theorem cellArea_eq_pairs (target : Box) (proper : target.Proper) (original : CoordinateTriangle)
    (anchor : Canonical) :
    cellArea target original = ((originalBoundaryPairs target original).map (pairArea anchor)).sum := by
  have area := index_area_translated target proper original anchor
  dsimp only at area
  unfold originalBoundaryPairs
  rw [Map.map_map]
  exact area.trans (index_area_pairs anchor _)

/-- A bounded descendant of an original supported segment has the same exact fixed real coordinate. -/
private theorem position_fixed_real {first last value : Canonical} {scalar : Rational}
    (position : DiagonalCrossing.SegmentPosition value first last)
    (firstEq : first.re = scalar) (lastEq : last.re = scalar) : value.re = scalar := by
  have original := congrArg Point.x position.reading
  change (1 - position.time) * first.re + position.time * last.re = value.re at original
  rw [firstEq, lastEq] at original
  exact original.symm.trans (by ring1)

/-- A bounded descendant of an original supported segment has the same exact fixed imaginary coordinate. -/
private theorem position_fixed_imaginary {first last value : Canonical} {scalar : Rational}
    (position : DiagonalCrossing.SegmentPosition value first last)
    (firstEq : first.im = scalar) (lastEq : last.im = scalar) : value.im = scalar := by
  have original := congrArg Point.y position.reading
  change (1 - position.time) * first.im + position.time * last.im = value.im at original
  rw [firstEq, lastEq] at original
  exact original.symm.trans (by ring1)

/-- A descendant on the outer side of a source box and inside a nested target is on the same target side. -/
private theorem source_side_support (source target : Box) (nested : target.Refines source)
    (boundary : Fin 4) (value : Canonical) (inside : target.Contains value)
    (position : DiagonalCrossing.SegmentPosition value (Corners.sideStart source boundary)
      (Corners.sideFinish source boundary)) :
    sideDistance target boundary value = 0 := by
  revert position
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro position
    have sourceSide : value.im = source.yLower := position_fixed_imaginary position rfl rfl
    have exactTarget := Basic.le_antisymm value.im target.yLower
      ((le_of_eq sourceSide).trans nested.2.2.1) inside.2.2.1
    have zero : value.im - target.yLower = 0 := by
      rw [exactTarget]
      ring1
    exact (sideDistance_bottom target value).trans zero
  · intro position
    have sourceSide : value.re = source.xUpper := position_fixed_real position rfl rfl
    have exactTarget := Basic.le_antisymm value.re target.xUpper inside.2.1
      (nested.2.1.trans_eq sourceSide.symm)
    have zero : target.xUpper - value.re = 0 := by
      rw [exactTarget]
      ring1
    exact (sideDistance_right target value).trans zero
  · intro position
    have sourceSide : value.im = source.yUpper := position_fixed_imaginary position rfl rfl
    have exactTarget := Basic.le_antisymm value.im target.yUpper inside.2.2.2
      (nested.2.2.2.trans_eq sourceSide.symm)
    have zero : target.yUpper - value.im = 0 := by
      rw [exactTarget]
      ring1
    exact (sideDistance_top target value).trans zero
  · intro position
    have sourceSide : value.re = source.xLower := position_fixed_real position rfl rfl
    have exactTarget := Basic.le_antisymm value.re target.xLower
      ((le_of_eq sourceSide).trans nested.1) inside.1
    have zero : value.re - target.xLower = 0 := by
      rw [exactTarget]
      ring1
    exact (sideDistance_left target value).trans zero

/-- Two points on the same original source diagonal have zero area at the original lower-left origin. -/
private theorem diagonal_pair_zero (source : Box) (ends : Canonical × Canonical)
    (first : DiagonalCrossing.SegmentPosition ends.1 (Corners.lowerLeft source) (Corners.upperRight source))
    (last : DiagonalCrossing.SegmentPosition ends.2 (Corners.lowerLeft source) (Corners.upperRight source)) :
    pairArea (Corners.lowerLeft source) ends = 0 := by
  have coordinate (lo hi value time : Rational) (reading : (1 - time) * lo + time * hi = value) :
      value - lo = time * (hi - lo) := by
    rw [← reading]
    ring1
  have fx := coordinate _ _ _ _ (congrArg Point.x first.reading)
  have fy := coordinate _ _ _ _ (congrArg Point.y first.reading)
  have lx := coordinate _ _ _ _ (congrArg Point.x last.reading)
  have ly := coordinate _ _ _ _ (congrArg Point.y last.reading)
  change ends.1.re - source.xLower = first.time * (source.xUpper - source.xLower) at fx
  change ends.1.im - source.yLower = first.time * (source.yUpper - source.yLower) at fy
  change ends.2.re - source.xLower = last.time * (source.xUpper - source.xLower) at lx
  change ends.2.im - source.yLower = last.time * (source.yUpper - source.yLower) at ly
  change ((ends.1.re - source.xLower) * (ends.2.im - source.yLower) -
    (ends.2.re - source.xLower) * (ends.1.im - source.yLower)) / 2 = 0
  rw [fx, fy, lx, ly]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The endpoints of the actual combined bank lie on a target side or its shared source diagonal. -/
private theorem rectangle_pair_support (source target : Box) (proper : target.Proper) (nested : target.Refines source)
    (ends : Canonical × Canonical) (member : ends ∈ boundaryPairs source target) :
    (∃ side : Fin 4, Supports target side ends) ∨ pairArea (Corners.lowerLeft source) ends = 0 := by
  have sourcePair (original : CoordinateTriangle)
      (originalMember : ends ∈ originalBoundaryPairs target original) :
      (∃ side : Fin 4, Supports target side ends) ∨
      ∃ index : Fin 3,
        let parent := coordinateSide original index
        Nonempty (DiagonalCrossing.SegmentPosition ends.1 parent.1 parent.2) ∧
          Nonempty (DiagonalCrossing.SegmentPosition ends.2 parent.1 parent.2) := by
    let work := filteredIncidence target original
    obtain ⟨child, childMember, readback⟩ := Map.mem_map.mp originalMember
    rcases Membership.mem_append.mp childMember with onBoundary | exposed
    · obtain ⟨index, inOriginal⟩ := (boundaryBank_mem work.incidence child).mp
        ((work.mem_boundarySides child).mp onBoundary).1
      have positions := work.incidence.boundarySides_positions index child inOriginal
      rw [← readback]
      rw [originalBoundarySide_coordinates] at positions
      exact .inr ⟨index, positions⟩
    · left
      rw [← readback]
      exact ⟨supportingSide child, work.supportingSide_support proper child exposed⟩
  have setTarget (boundary : Fin 4) (inside : target.Contains ends.1 ∧ target.Contains ends.2)
      (first : DiagonalCrossing.SegmentPosition ends.1 (Corners.sideStart source boundary)
        (Corners.sideFinish source boundary))
      (last : DiagonalCrossing.SegmentPosition ends.2 (Corners.sideStart source boundary)
        (Corners.sideFinish source boundary)) :
      (∃ side : Fin 4, Supports target side ends) ∨ pairArea (Corners.lowerLeft source) ends = 0 :=
    .inl ⟨boundary, source_side_support source target nested boundary ends.1 inside.1 first,
      source_side_support source target nested boundary ends.2 inside.2 last⟩
  rcases Membership.mem_append.mp member with upper | lower
  · have inside := (pair_vertices target (upperTriangle source) ends upper).1
    rcases sourcePair _ upper with supported | ⟨index, positions⟩
    · exact .inl supported
    · revert positions
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) index
      · rintro ⟨⟨first⟩, ⟨last⟩⟩
        exact .inr (diagonal_pair_zero source ends first last)
      · rintro ⟨⟨first⟩, ⟨last⟩⟩
        exact setTarget 2 inside first last
      · rintro ⟨⟨first⟩, ⟨last⟩⟩
        exact setTarget 3 inside first last
  · have inside := (pair_vertices target (lowerTriangle source) ends lower).1
    rcases sourcePair _ lower with supported | ⟨index, positions⟩
    · exact .inl supported
    · revert positions
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) index
      · rintro ⟨⟨first⟩, ⟨last⟩⟩
        exact setTarget 0 inside first last
      · rintro ⟨⟨first⟩, ⟨last⟩⟩
        exact setTarget 1 inside first last
      · rintro ⟨⟨first⟩, ⟨last⟩⟩
        exact .inr (diagonal_pair_zero source ends first.reverse last.reverse)

/-- Read the fixed physical coordinate of a point on the bottom target side. -/
private theorem on_bottom (box : Box) (p : Canonical) (support : sideDistance box 0 p = 0) :
    p.im = box.yLower :=
  Purelib.Algebra.Group.eq_of_sub_eq_zero ((sideDistance_bottom box p).symm.trans support)

/-- Read the fixed physical coordinate of a point on the right target side. -/
private theorem on_right (box : Box) (p : Canonical) (support : sideDistance box 1 p = 0) :
    p.re = box.xUpper :=
  (Purelib.Algebra.Group.eq_of_sub_eq_zero ((sideDistance_right box p).symm.trans support)).symm

/-- Read the fixed physical coordinate of a point on the top target side. -/
private theorem on_top (box : Box) (p : Canonical) (support : sideDistance box 2 p = 0) :
    p.im = box.yUpper :=
  (Purelib.Algebra.Group.eq_of_sub_eq_zero ((sideDistance_top box p).symm.trans support)).symm

/-- Read the fixed physical coordinate of a point on the left target side. -/
private theorem on_left (box : Box) (p : Canonical) (support : sideDistance box 3 p = 0) :
    p.re = box.xLower :=
  Purelib.Algebra.Group.eq_of_sub_eq_zero ((sideDistance_left box p).symm.trans support)

/-- Each proper box has four original side indices. -/
private theorem side_cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide

/-- A pair supported on two different sides of a proper box has identical endpoints. -/
private theorem double_support (box : Box) (proper : box.Proper)
    (ends : Canonical × Canonical) (first last : Fin 4) (distinct : first ≠ last)
    (left : Supports box first ends) (right : Supports box last ends) : ends.1 = ends.2 := by
  have bottom (h : Supports box 0 ends) : ends.1.im = ends.2.im :=
    (on_bottom box ends.1 h.1).trans (on_bottom box ends.2 h.2).symm
  have rightSide (h : Supports box 1 ends) : ends.1.re = ends.2.re :=
    (on_right box ends.1 h.1).trans (on_right box ends.2 h.2).symm
  have top (h : Supports box 2 ends) : ends.1.im = ends.2.im :=
    (on_top box ends.1 h.1).trans (on_top box ends.2 h.2).symm
  have leftSide (h : Supports box 3 ends) : ends.1.re = ends.2.re :=
    (on_left box ends.1 h.1).trans (on_left box ends.2 h.2).symm
  have noHorizontal (bottomEdge : Supports box 0 ends) (topEdge : Supports box 2 ends) : False :=
    proper.2.ne ((on_bottom box ends.1 bottomEdge.1).symm.trans (on_top box ends.1 topEdge.1))
  have noVertical (rightEdge : Supports box 1 ends) (leftEdge : Supports box 3 ends) : False :=
    proper.1.ne ((on_left box ends.1 leftEdge.1).symm.trans (on_right box ends.1 rightEdge.1))
  rcases side_cases first with rfl | rfl | rfl | rfl <;>
    rcases side_cases last with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact (distinct rfl).elim
    | exact (noHorizontal left right).elim
    | exact (noHorizontal right left).elim
    | exact (noVertical left right).elim
    | exact (noVertical right left).elim
    | exact Canonical.ext (rightSide left) (bottom right)
    | exact Canonical.ext (rightSide right) (bottom left)
    | exact Canonical.ext (rightSide left) (top right)
    | exact Canonical.ext (rightSide right) (top left)
    | exact Canonical.ext (leftSide left) (bottom right)
    | exact Canonical.ext (leftSide right) (bottom left)
    | exact Canonical.ext (leftSide left) (top right)
    | exact Canonical.ext (leftSide right) (top left)

/-- The translated shoelace factor for the scalar displacement on one original box side. -/
private def sideFactor (target : Box) (anchor : Canonical) (side : Fin 4) : Rational :=
  Fin.cases (-(target.yLower - anchor.im) / 2)
    (Fin.cases ((target.xUpper - anchor.re) / 2)
      (Fin.cases (-(target.yUpper - anchor.im) / 2)
        (Fin.cases ((target.xLower - anchor.re) / 2) Fin.elim0))) side

/-- The area read on one supported target side retains its exact signed scalar displacement. -/
private def sidePairArea (target : Box) (anchor : Canonical) (side : Fin 4) (ends : Canonical × Canonical) : Rational :=
  if Supports target side ends then
    sideFactor target anchor side * (sideScalar side ends.2 - sideScalar side ends.1)
  else 0

/-- The side displacement of a supported pair is its entire translated shoelace contribution. -/
private theorem supported_pair_area (target : Box) (anchor : Canonical)
    (side : Fin 4) (ends : Canonical × Canonical) (support : Supports target side ends) :
    sidePairArea target anchor side ends = pairArea anchor ends := by
  rw [sidePairArea, ite_eq_left support]
  revert support
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · intro support
    change (-(target.yLower - anchor.im) / 2) * (ends.2.re - ends.1.re) =
      ((ends.1.re - anchor.re) * (ends.2.im - anchor.im) -
        (ends.2.re - anchor.re) * (ends.1.im - anchor.im)) / 2
    rw [on_bottom target ends.1 support.1, on_bottom target ends.2 support.2]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro support
    change ((target.xUpper - anchor.re) / 2) * (ends.2.im - ends.1.im) =
      ((ends.1.re - anchor.re) * (ends.2.im - anchor.im) -
        (ends.2.re - anchor.re) * (ends.1.im - anchor.im)) / 2
    rw [on_right target ends.1 support.1, on_right target ends.2 support.2]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro support
    change (-(target.yUpper - anchor.im) / 2) * (ends.2.re - ends.1.re) =
      ((ends.1.re - anchor.re) * (ends.2.im - anchor.im) -
        (ends.2.re - anchor.re) * (ends.1.im - anchor.im)) / 2
    rw [on_top target ends.1 support.1, on_top target ends.2 support.2]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro support
    change ((target.xLower - anchor.re) / 2) * (ends.2.im - ends.1.im) =
      ((ends.1.re - anchor.re) * (ends.2.im - anchor.im) -
        (ends.2.re - anchor.re) * (ends.1.im - anchor.im)) / 2
    rw [on_left target ends.1 support.1, on_left target ends.2 support.2]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Each retained original pair contributes once across four supported side folds. -/
private theorem pair_area_four (target : Box) (proper : target.Proper) (anchor : Canonical)
    (ends : Canonical × Canonical)
    (classified : (∃ side : Fin 4, Supports target side ends) ∨ pairArea anchor ends = 0) :
    pairArea anchor ends =
      sidePairArea target anchor 0 ends + sidePairArea target anchor 1 ends +
        sidePairArea target anchor 2 ends + sidePairArea target anchor 3 ends := by
  have excludes (zero : pairArea anchor ends = 0) (side : Fin 4) : sidePairArea target anchor side ends = 0 := by
    by_cases on : Supports target side ends
    · exact (supported_pair_area target anchor side ends on).trans zero
    · exact ite_eq_right on
  have collapsed (same : ends.1 = ends.2) : pairArea anchor ends = 0 := by
    unfold pairArea
    rw [same]
    dsimp only [CoordinateBoundary.edgeArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have zeroTerms (zero : pairArea anchor ends = 0) : pairArea anchor ends =
      sidePairArea target anchor 0 ends + sidePairArea target anchor 1 ends +
        sidePairArea target anchor 2 ends + sidePairArea target anchor 3 ends := by
    rw [zero, excludes zero 0, excludes zero 1, excludes zero 2, excludes zero 3]
    ring1
  rcases classified with ⟨side, on⟩ | zero
  · by_cases same : ends.1 = ends.2
    · exact zeroTerms (collapsed same)
    · have other (index : Fin 4) (different : side ≠ index) : sidePairArea target anchor index ends = 0 :=
        ite_eq_right (fun supported => same (double_support target proper ends side index different on supported))
      have value := supported_pair_area target anchor side ends on
      rcases side_cases side with rfl | rfl | rfl | rfl
      · rw [← value, other 1 (by decide), other 2 (by decide), other 3 (by decide)]
        ring1
      · rw [← value, other 0 (by decide), other 2 (by decide), other 3 (by decide)]
        ring1
      · rw [← value, other 0 (by decide), other 1 (by decide), other 3 (by decide)]
        ring1
      · rw [← value, other 0 (by decide), other 1 (by decide), other 2 (by decide)]
        ring1
  · exact zeroTerms zero

/-- Integrate the actual support filter and scalar displacements through the original coordinate fold. -/
private theorem side_area_sum (target : Box) (anchor : Canonical) (side : Fin 4)
    (pairs : List (Canonical × Canonical)) :
    (pairs.map (sidePairArea target anchor side)).sum =
      sideFactor target anchor side * IntervalFlux.displacement (projectedBank target side pairs) := by
  induction pairs with
  | nil => change (0 : Rational) = _ * 0; ring1
  | cons head rest ih =>
      change sidePairArea target anchor side head + (rest.map (sidePairArea target anchor side)).sum =
        sideFactor target anchor side * IntervalFlux.displacement (projectedBank target side (head :: rest))
      rw [ih]
      by_cases support : Supports target side head
      · have yes : decide (Supports target side head) = true := decide_eq_true support
        have step : projectedBank target side (head :: rest) =
            (sideScalar side head.1, sideScalar side head.2) :: projectedBank target side rest := by
          unfold projectedBank
          rw [Filter.filter_cons, yes]
          rfl
        rw [step, sidePairArea, ite_eq_left support]
        change _ = sideFactor target anchor side * ((sideScalar side head.2 - sideScalar side head.1) +
          IntervalFlux.displacement (projectedBank target side rest))
        ring1
      · have no : decide (Supports target side head) = false := decide_eq_false support
        have step : projectedBank target side (head :: rest) = projectedBank target side rest := by
          unfold projectedBank
          rw [Filter.filter_cons, no]
          rfl
        rw [step, sidePairArea, ite_eq_right support]
        ring1

/-- Four original directed side displacements read the exact signed area of a proper box.

Each nonvanishing pair lies on one of the original target sides. The
shoelace sum may use any fixed translated origin and retains every
supplied directed occurrence in its original order.
-/
public theorem area_of_side_displacements (target : Box) (proper : target.Proper)
    (anchor : Canonical) (pairs : List (Canonical × Canonical))
    (supported : ∀ ends ∈ pairs, (∃ side : Fin 4, Supports target side ends) ∨ pairArea anchor ends = 0)
    (displacement : ∀ side : Fin 4, IntervalFlux.displacement (projectedBank target side pairs) =
      (if side.val = 0 ∨ side.val = 1 then 1 else -1) * (sideUpper target side - sideLower target side)) :
    (pairs.map (pairArea anchor)).sum =
      (target.xUpper - target.xLower) * (target.yUpper - target.yLower) := by
  have combined := Purelib.Data.List.Rat.Linear.sum_congr (pairArea anchor)
    (fun ends => sidePairArea target anchor 0 ends + sidePairArea target anchor 1 ends +
      sidePairArea target anchor 2 ends + sidePairArea target anchor 3 ends) pairs
    (fun ends member => pair_area_four target proper anchor ends (supported ends member))
  rw [combined, Purelib.Data.List.Rat.Linear.sum_add, Purelib.Data.List.Rat.Linear.sum_add,
    Purelib.Data.List.Rat.Linear.sum_add, side_area_sum, side_area_sum, side_area_sum, side_area_sum,
    displacement 0, displacement 1, displacement 2, displacement 3]
  change
    (-(target.yLower - anchor.im) / 2) * (1 * (target.xUpper - target.xLower)) +
    ((target.xUpper - anchor.re) / 2) * (1 * (target.yUpper - target.yLower)) +
    (-(target.yUpper - anchor.im) / 2) * (-1 * (target.xUpper - target.xLower)) +
    ((target.xLower - anchor.re) / 2) * (-1 * (target.yUpper - target.yLower)) = _
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  have two : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
  calc
    _ = ((target.xUpper - target.xLower) * (target.yUpper - target.yLower)) *
        ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rw [two]; ring1

/-- The full signed target marginal of the two original faces of a proper rational rectangle.

The source rectangle and target box retain their own original bounds. The two
independent original cut sequences and their selected occurrence banks are
read through target-side chambers, with the shared diagonal contributing
zero in the original source-corner shoelace coordinates.
-/
public theorem cellArea_sum (source target : Box) (sourceProper : source.Proper)
    (targetProper : target.Proper) (nested : target.Refines source) :
    cellArea target (upperTriangle source) + cellArea target (lowerTriangle source) =
      (target.xUpper - target.xLower) * (target.yUpper - target.yLower) := by
  let anchor := Corners.lowerLeft source
  let pairs := boundaryPairs source target
  have area : cellArea target (upperTriangle source) + cellArea target (lowerTriangle source) =
      (pairs.map (pairArea anchor)).sum := by
    unfold pairs boundaryPairs
    rw [Map.map_append, Fold.sum_append (by intro; ring1) (by intros; ring1)]
    exact congrArg₂ (· + ·) (cellArea_eq_pairs target targetProper _ anchor)
      (cellArea_eq_pairs target targetProper _ anchor)
  exact area.trans (area_of_side_displacements target targetProper anchor pairs
    (rectangle_pair_support source target targetProper nested)
    (side_displacement source target sourceProper targetProper nested))

end Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget
