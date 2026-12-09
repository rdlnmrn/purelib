module

public import Purelib.Geometry.Triangles.BoxRefinement
public import Purelib.Geometry.Triangles.Containment.Boundary
-- The corner gap reduces the owner's private previousSide at each original side.
import Purelib.Geometry.Triangles.Containment.ExteriorStability
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Map
import Purelib.Geometry.Triangles.SignedArea

/-! # Finite exterior clearance for original cut faces -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Rat
open Purelib.Data.List
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- A positive clearance for one original face, excluding its exterior near the query.

For a nondegenerate face, every point within the two coordinate bounds that
belongs to the face forces the original query to belong to that same face.
The finite membership decision retains either its weights or its rejection.
-/
def faceExteriorClearance (q : Point Rational) (face : CoordinateTriangle) :
    {radius : Rational // 0 < radius ∧ ∀ p : Point Rational,
      positionDeterminant (displacement (point face.third) (point face.first))
        (displacement (point face.third) (point face.second)) ≠ 0 →
      Fraction.abs (p.x - q.x) < radius → Fraction.abs (p.y - q.y) < radius →
      FaceContains face p → FaceContains face q} := by
  by_cases nonzero : positionDeterminant (displacement (point face.third) (point face.first))
      (displacement (point face.third) (point face.second)) ≠ 0
  · match LiesOnTriangle.decideMembership q (point face.first) (point face.second) (point face.third) with
    | .inside weights => exact ⟨1, by decide, fun _ _ _ _ _ => weights.contains⟩
    | .outside outside =>
      let clearance := LiesOnTriangle.exteriorClearance q (point face.first) (point face.second)
        (point face.third) nonzero outside
      exact ⟨clearance.val, clearance.property.1, fun p _ hx hy inside =>
        (clearance.property.2 p hx hy inside).elim⟩
  · exact ⟨1, by decide, fun _ h _ _ _ => (nonzero h).elim⟩

/-- Compute one positive clearance for every original occurrence in a finite face list.

The minimum visits the supplied list in order. For every nondegenerate face
in that same list, membership of a point within the returned coordinate radius
implies membership of the original query in that face.
-/
def exteriorFloor (q : Point Rational) : (faces : List CoordinateTriangle) →
    {radius : Rational // 0 < radius ∧ ∀ face ∈ faces, ∀ p : Point Rational,
      positionDeterminant (displacement (point face.third) (point face.first))
        (displacement (point face.third) (point face.second)) ≠ 0 →
      Fraction.abs (p.x - q.x) < radius → Fraction.abs (p.y - q.y) < radius →
      FaceContains face p → FaceContains face q}
  | [] => ⟨1, by decide, fun _ member => nomatch member⟩
  | face :: rest => by
      let head := faceExteriorClearance q face
      let tail := exteriorFloor q rest
      refine ⟨min head.val tail.val, Basic.lt_min head.property.1 tail.property.1, ?_⟩
      intro other member p nonzero hx hy inside
      cases member with
      | head =>
          exact head.property.2 p nonzero (hx.trans_le (Basic.min_le_left _ _))
            (hy.trans_le (Basic.min_le_left _ _)) inside
      | tail _ member =>
          exact tail.property.2 other member p nonzero (hx.trans_le (Basic.min_le_right _ _))
            (hy.trans_le (Basic.min_le_right _ _)) inside

/-- A nonzero signed area supplies the determinant required by the clearance. -/
theorem determinant_ne_zero_of_area_ne_zero (face : CoordinateTriangle)
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0) :
    positionDeterminant (displacement (point face.third) (point face.first))
      (displacement (point face.third) (point face.second)) ≠ 0 := by
  intro zero
  apply nonzero
  rw [signed_determinant]
  have same : positionDeterminant (displacement (point face.first) (point face.second))
      (displacement (point face.first) (point face.third)) =
      positionDeterminant (displacement (point face.third) (point face.first))
        (displacement (point face.third) (point face.second)) := by
    dsimp only [positionDeterminant, displacement, point]
    ring1
  rw [same, zero]
  rfl

/-- The point one original corner step along the selected oriented box side. -/
@[expose] def cornerSidePoint (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) : Canonical :=
  let step := cornerStep box side faces
  Fin.cases ⟨box.xLower + step, box.yLower⟩
    (Fin.cases ⟨box.xUpper, box.yLower + step⟩
      (Fin.cases ⟨box.xUpper - step, box.yUpper⟩
        (Fin.cases ⟨box.xLower, box.yUpper - step⟩ Fin.elim0))) side

/-- The selected side point lies on the actual supporting line of the original side. -/
theorem cornerSidePoint_onSide (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) :
    if side.val = 0 then (cornerSidePoint box side faces).im = box.yLower
    else if side.val = 1 then (cornerSidePoint box side faces).re = box.xUpper
    else if side.val = 2 then (cornerSidePoint box side faces).im = box.yUpper
    else (cornerSidePoint box side faces).re = box.xLower := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side <;> rfl

/-- The side point stays in the same proper box, using the original corner step. -/
theorem cornerSidePoint_inside (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) : box.Contains (cornerSidePoint box side faces) := by
  have inside := cornerSample_strict box proper side faces
  revert inside
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · intro h
    exact ⟨h.1.le, h.2.1.le, Basic.le_refl _, box.y_valid⟩
  · intro h
    exact ⟨box.x_valid, Basic.le_refl _, h.2.2.1.le, h.2.2.2.le⟩
  · intro h
    exact ⟨h.1.le, h.2.1.le, box.y_valid, Basic.le_refl _⟩
  · intro h
    exact ⟨Basic.le_refl _, box.x_valid, h.2.2.1.le, h.2.2.2.le⟩

/-- The side point has exactly one original corner step of incident distance. -/
theorem cornerSidePoint_gap (box : Box) (side : Fin 4) (faces : List CoordinateTriangle) :
    cornerGap box side (cornerSidePoint box side faces) = cornerStep box side faces := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · change (box.yLower - box.yLower) + (box.xLower + cornerStep box 0 faces - box.xLower) = cornerStep box 0 faces
    ring1
  · change (box.xUpper - box.xUpper) + (box.yLower + cornerStep box 1 faces - box.yLower) = cornerStep box 1 faces
    ring1
  · change (box.yUpper - box.yUpper) + (box.xUpper - (box.xUpper - cornerStep box 2 faces)) = cornerStep box 2 faces
    ring1
  · change (box.xLower - box.xLower) + (box.yUpper - (box.yUpper - cornerStep box 3 faces)) = cornerStep box 3 faces
    ring1

/-- The selected side point differs from every vertex of every original occurrence.

The positive gap at the point is strictly below the floor computed from the
same ordered face list, while any original vertex with that gap is bounded
below by the floor.
-/
theorem cornerSidePoint_ne_vertex (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (face : CoordinateTriangle) (member : face ∈ faces)
    (vertex : Canonical) (atFace : VertexAt face vertex) :
    cornerSidePoint box side faces ≠ vertex := by
  intro same
  have step := cornerStep_bounds box proper side faces
  have gap : cornerGap box side vertex = cornerStep box side faces := by
    rw [← same, cornerSidePoint_gap]
  have lower := cornerFloor_le_gap box side faces face member vertex atFace (gap ▸ step.1)
  rw [gap] at lower
  have enlarged := Arithmetic.add_lt_add_right_direct step.1 (cornerStep box side faces)
  have less : cornerStep box side faces < cornerStep box side faces + cornerStep box side faces := by
    calc
      _ = 0 + cornerStep box side faces := by ring1
      _ < _ := enlarged
  exact (less.trans step.2.2.2).not_ge lower

/-- The vertex exclusion retains each bounded original face-list index. -/
theorem cornerSidePoint_ne_indexedVertex (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (index : Fin faces.length) (vertex : Canonical)
    (atFace : VertexAt (faces[index.val]'index.isLt) vertex) :
    cornerSidePoint box side faces ≠ vertex :=
  cornerSidePoint_ne_vertex box proper side faces _ (List.getElem_mem index.isLt) vertex atFace

/-- A positive step below a positive side length defines a closed unit parameter. -/
private theorem stepParameter_bounds {step length : Rational} (positive : 0 < step)
    (small : step < length) : 0 ≤ step / length ∧ step / length ≤ 1 := by
  have lengthPositive := positive.trans small
  refine ⟨Field.div_nonneg_direct positive.le lengthPositive.le, ?_⟩
  apply (Field.div_le_iff_pos lengthPositive).mpr
  exact small.le.trans_eq (by ring1)

/-- The original corner-step side point belongs to the original triangle.

Its segment parameter and both endpoints come from the same proper box and
its original corner containment witnesses.
-/
theorem cornerSidePoint_contains (box : Box) (proper : box.Proper) {original : CoordinateTriangle}
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (side : Fin 4) (faces : List CoordinateTriangle) :
    FaceContains original (point (cornerSidePoint box side faces)) := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · have step := cornerStep_bounds box proper 0 faces
    let t := cornerStep box 0 faces / (box.xUpper - box.xLower)
    have bounds := stepParameter_bounds step.1 step.2.1
    have member := LiesOnTriangle.segment t bounds.1 bounds.2 (corners 0) (corners 1)
    have paid := Fraction.Field.div_mul_cancel_of_ne (cornerStep box 0 faces)
      (box.xUpper - box.xLower) (Arithmetic.sub_pos_direct proper.1).ne'
    have reading : Purelib.Geometry.Plane.Point.Affine.affineCombination (1 - t)
        (point (Corners.sideStart box 0)) t (point (Corners.sideStart box 1)) =
        point (cornerSidePoint box 0 faces) := by
      apply Point.ext
      · change (1 - t) * box.xLower + t * box.xUpper = box.xLower + cornerStep box 0 faces
        calc
          _ = box.xLower + t * (box.xUpper - box.xLower) := by ring1
          _ = _ := by rw [paid]
      · change (1 - t) * box.yLower + t * box.yLower = box.yLower
        ring1
    exact reading ▸ member
  · have step := cornerStep_bounds box proper 1 faces
    let t := cornerStep box 1 faces / (box.yUpper - box.yLower)
    have bounds := stepParameter_bounds step.1 step.2.2.1
    have member := LiesOnTriangle.segment t bounds.1 bounds.2 (corners 1) (corners 2)
    have paid := Fraction.Field.div_mul_cancel_of_ne (cornerStep box 1 faces)
      (box.yUpper - box.yLower) (Arithmetic.sub_pos_direct proper.2).ne'
    have reading : Purelib.Geometry.Plane.Point.Affine.affineCombination (1 - t)
        (point (Corners.sideStart box 1)) t (point (Corners.sideStart box 2)) =
        point (cornerSidePoint box 1 faces) := by
      apply Point.ext
      · change (1 - t) * box.xUpper + t * box.xUpper = box.xUpper
        ring1
      · change (1 - t) * box.yLower + t * box.yUpper = box.yLower + cornerStep box 1 faces
        calc
          _ = box.yLower + t * (box.yUpper - box.yLower) := by ring1
          _ = _ := by rw [paid]
    exact reading ▸ member
  · have step := cornerStep_bounds box proper 2 faces
    let t := cornerStep box 2 faces / (box.xUpper - box.xLower)
    have bounds := stepParameter_bounds step.1 step.2.1
    have member := LiesOnTriangle.segment t bounds.1 bounds.2 (corners 2) (corners 3)
    have paid := Fraction.Field.div_mul_cancel_of_ne (cornerStep box 2 faces)
      (box.xUpper - box.xLower) (Arithmetic.sub_pos_direct proper.1).ne'
    have reading : Purelib.Geometry.Plane.Point.Affine.affineCombination (1 - t)
        (point (Corners.sideStart box 2)) t (point (Corners.sideStart box 3)) =
        point (cornerSidePoint box 2 faces) := by
      apply Point.ext
      · change (1 - t) * box.xUpper + t * box.xLower = box.xUpper - cornerStep box 2 faces
        calc
          _ = box.xUpper - t * (box.xUpper - box.xLower) := by ring1
          _ = _ := by rw [paid]
      · change (1 - t) * box.yUpper + t * box.yUpper = box.yUpper
        ring1
    exact reading ▸ member
  · have step := cornerStep_bounds box proper 3 faces
    let t := cornerStep box 3 faces / (box.yUpper - box.yLower)
    have bounds := stepParameter_bounds step.1 step.2.2.1
    have member := LiesOnTriangle.segment t bounds.1 bounds.2 (corners 3) (corners 0)
    have paid := Fraction.Field.div_mul_cancel_of_ne (cornerStep box 3 faces)
      (box.yUpper - box.yLower) (Arithmetic.sub_pos_direct proper.2).ne'
    have reading : Purelib.Geometry.Plane.Point.Affine.affineCombination (1 - t)
        (point (Corners.sideStart box 3)) t (point (Corners.sideStart box 0)) =
        point (cornerSidePoint box 3 faces) := by
      apply Point.ext
      · change (1 - t) * box.xLower + t * box.xLower = box.xLower
        ring1
      · change (1 - t) * box.yUpper + t * box.yLower = box.yUpper - cornerStep box 3 faces
        calc
          _ = box.yUpper - t * (box.yUpper - box.yLower) := by ring1
          _ = _ := by rw [paid]
    exact reading ▸ member

/-- The common positive scale for the original corner, exterior floor, and requested accuracy. -/
def cornerSideRadius (box : Box) (side : Fin 4) (faces : List CoordinateTriangle)
    (accuracy : Rational) : Rational :=
  min (cornerStep box side faces)
    (min (exteriorFloor (point (cornerSidePoint box side faces)) faces).val accuracy)

/-- The common scale is positive and bounded by each of its three retained inputs. -/
theorem cornerSideRadius_bounds (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (accuracy : Rational) (positive : 0 < accuracy) :
    0 < cornerSideRadius box side faces accuracy ∧
    cornerSideRadius box side faces accuracy ≤ cornerStep box side faces ∧
    cornerSideRadius box side faces accuracy ≤
      (exteriorFloor (point (cornerSidePoint box side faces)) faces).val ∧
    cornerSideRadius box side faces accuracy ≤ accuracy := by
  exact ⟨Basic.lt_min (cornerStep_bounds box proper side faces).1
      (Basic.lt_min (exteriorFloor _ faces).property.1 positive),
    Basic.min_le_left _ _, (Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
    (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)⟩

/-- Positive translations in both directions bound the same rational centre. -/
private theorem translated_strict (centre radius : Rational) (positive : 0 < radius) :
    centre - radius < centre ∧ centre < centre + radius := by
  constructor <;> apply Arithmetic.lt_of_sub_pos_direct
  · have same : centre - (centre - radius) = radius := by ring1
    rw [same]
    exact positive
  · have same : centre + radius - centre = radius := by ring1
    rw [same]
    exact positive

/-- A smaller positive offset stays between the corresponding full-step endpoints. -/
private theorem translation_bounds (centre step radius : Rational) (small : radius ≤ step) :
    centre ≤ centre + step - radius ∧ centre + radius ≤ centre + step ∧
    centre - step ≤ centre - radius ∧ centre - step + radius ≤ centre := by
  have remainder := Arithmetic.sub_nonneg_direct small
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Arithmetic.le_of_sub_nonneg_direct
  · have same : centre + step - radius - centre = step - radius := by ring1
    rw [same]
    exact remainder
  · have same : centre + step - (centre + radius) = step - radius := by ring1
    rw [same]
    exact remainder
  · have same : centre - radius - (centre - step) = step - radius := by ring1
    rw [same]
    exact remainder
  · have same : centre - (centre - step + radius) = step - radius := by ring1
    rw [same]
    exact remainder

/-- Construct the proper one-sided window adjoining the exact original side point. -/
def cornerSideWindow (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (accuracy : Rational) (positive : 0 < accuracy) :
    {window : Box // window.Proper} := by
  let q := cornerSidePoint box side faces
  let radius := cornerSideRadius box side faces accuracy
  have radiusPositive := (cornerSideRadius_bounds box proper side faces accuracy positive).1
  have horizontal := translated_strict q.re radius radiusPositive
  have vertical := translated_strict q.im radius radiusPositive
  exact Fin.cases
    ⟨⟨q.re - radius, q.re, q.im, q.im + radius, horizontal.1.le, vertical.2.le⟩,
      horizontal.1, vertical.2⟩
    (Fin.cases
      ⟨⟨q.re - radius, q.re, q.im - radius, q.im, horizontal.1.le, vertical.1.le⟩,
        horizontal.1, vertical.1⟩
      (Fin.cases
        ⟨⟨q.re, q.re + radius, q.im - radius, q.im, horizontal.2.le, vertical.1.le⟩,
          horizontal.2, vertical.1⟩
        (Fin.cases
          ⟨⟨q.re, q.re + radius, q.im, q.im + radius, horizontal.2.le, vertical.2.le⟩,
            horizontal.2, vertical.2⟩ Fin.elim0))) side

/-- A coordinate strictly below a centre by less than a radius has that absolute bound. -/
private theorem abs_below {centre value radius : Rational} (lower : centre - radius < value)
    (upper : value < centre) : Fraction.abs (value - centre) < radius := by
  have nonpositive : value - centre ≤ 0 := by
    have h := Arithmetic.sub_nonneg_direct upper.le
    have h' := Arithmetic.neg_le_neg_direct h
    have same : -(centre - value) = value - centre := by ring1
    rw [same] at h'
    exact h'
  rw [Bounds.Abs.abs_of_nonpositive nonpositive]
  have h := Arithmetic.sub_lt_sub_left_direct lower centre
  have same : centre - (centre - radius) = radius := by ring1
  rw [same] at h
  have same' : -(value - centre) = centre - value := by ring1
  rw [same']
  exact h

/-- A coordinate strictly above a centre by less than a radius has that absolute bound. -/
private theorem abs_above {centre value radius : Rational} (lower : centre < value)
    (upper : value < centre + radius) : Fraction.abs (value - centre) < radius := by
  rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct lower.le)]
  have h := Arithmetic.sub_lt_sub_right_direct upper centre
  have same : centre + radius - centre = radius := by ring1
  rw [same] at h
  exact h

/-- Every strict side-window point lies in the original corner window and near the same side point.

Both coordinate differences are bounded by the original finite exterior floor
and by the requested accuracy. The result uses the actual window and query,
not a coverage or area hypothesis.
-/
theorem cornerSideWindow_bounds (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (accuracy : Rational) (positive : 0 < accuracy)
    (value : Canonical) (inside : (cornerSideWindow box proper side faces accuracy positive).val.StrictContains value) :
    (cornerWindow box proper side faces).val.StrictContains value ∧
    Fraction.abs (value.re - (cornerSidePoint box side faces).re) <
      (exteriorFloor (point (cornerSidePoint box side faces)) faces).val ∧
    Fraction.abs (value.im - (cornerSidePoint box side faces).im) <
      (exteriorFloor (point (cornerSidePoint box side faces)) faces).val ∧
    Fraction.abs (value.re - (cornerSidePoint box side faces).re) < accuracy ∧
    Fraction.abs (value.im - (cornerSidePoint box side faces).im) < accuracy := by
  have close :
      Fraction.abs (value.re - (cornerSidePoint box side faces).re) < cornerSideRadius box side faces accuracy ∧
      Fraction.abs (value.im - (cornerSidePoint box side faces).im) < cornerSideRadius box side faces accuracy := by
    revert inside
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
    · intro h
      exact ⟨abs_below h.1 h.2.1, abs_above h.2.2.1 h.2.2.2⟩
    · intro h
      exact ⟨abs_below h.1 h.2.1, abs_below h.2.2.1 h.2.2.2⟩
    · intro h
      exact ⟨abs_above h.1 h.2.1, abs_below h.2.2.1 h.2.2.2⟩
    · intro h
      exact ⟨abs_above h.1 h.2.1, abs_above h.2.2.1 h.2.2.2⟩
  have contained : (cornerWindow box proper side faces).val.StrictContains value := by
    revert inside
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
    · intro h
      have radius := cornerSideRadius_bounds box proper 0 faces accuracy positive
      have ox := translation_bounds box.xLower _ _ radius.2.1
      have oy := translation_bounds box.yLower _ _ radius.2.1
      exact ⟨ox.1.trans_lt h.1, h.2.1, h.2.2.1, h.2.2.2.trans_le oy.2.1⟩
    · intro h
      have radius := cornerSideRadius_bounds box proper 1 faces accuracy positive
      have ox := translation_bounds box.xUpper _ _ radius.2.1
      have oy := translation_bounds box.yLower _ _ radius.2.1
      exact ⟨ox.2.2.1.trans_lt h.1, h.2.1, oy.1.trans_lt h.2.2.1, h.2.2.2⟩
    · intro h
      have radius := cornerSideRadius_bounds box proper 2 faces accuracy positive
      have ox := translation_bounds box.xUpper _ _ radius.2.1
      have oy := translation_bounds box.yUpper _ _ radius.2.1
      exact ⟨h.1, h.2.1.trans_le ox.2.2.2, oy.2.2.1.trans_lt h.2.2.1, h.2.2.2⟩
    · intro h
      have radius := cornerSideRadius_bounds box proper 3 faces accuracy positive
      have ox := translation_bounds box.xLower _ _ radius.2.1
      have oy := translation_bounds box.yUpper _ _ radius.2.1
      exact ⟨h.1, h.2.1.trans_le ox.2.1, h.2.2.1, h.2.2.2.trans_le oy.2.2.2⟩
  have radius := cornerSideRadius_bounds box proper side faces accuracy positive
  exact ⟨contained, close.1.trans_le radius.2.2.1, close.2.trans_le radius.2.2.1,
    close.1.trans_le radius.2.2.2, close.2.trans_le radius.2.2.2⟩

/-- The original face-list index selected by a retained location. -/
def Location.faceIndex {query : Canonical} {faces : List CoordinateTriangle}
    (selected : Location query faces) : Fin faces.length :=
  ⟨selected.before.length, by
    have lengths := congrArg List.length selected.split_eq
    rw [lengths, Append.length_append]
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)⟩

/-- The retained bounded face index is the length of the original prefix. -/
theorem Location.faceIndex_val {query : Canonical} {faces : List CoordinateTriangle}
    (selected : Location query faces) : selected.faceIndex.val = selected.before.length := (rfl)

/-- The retained face index reads the parent occurrence from the same ordered list. -/
theorem Location.face_at {query : Canonical} {faces : List CoordinateTriangle}
    (selected : Location query faces) : faces[selected.faceIndex.val]'selected.faceIndex.isLt = selected.parent := by
  have bound : selected.before.length + 0 < (selected.before ++ selected.parent :: selected.after).length := by
    rw [Append.length_append]
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  exact (getElem_congr selected.split_eq (Nat.add_zero _).symm selected.faceIndex.isLt).trans
    (Append.getElem_append_right selected.before (selected.parent :: selected.after) 0
      (Nat.zero_lt_succ _) bound)

/-- A regular side-window sample identifies a nondegenerate face containing the side point. -/
private theorem cornerSide_sample_face (box : Box) (proper : box.Proper) (side : Fin 4)
    (faces : List CoordinateTriangle) (accuracy : Rational) (positive : 0 < accuracy)
    (sample : Purelib.Geometry.Projective.Hermitian.Box.Sample (faces.map faceBarrier)
      (cornerSideWindow box proper side faces accuracy positive).val)
    (selected : Location sample.point faces) :
    coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 ∧
      FaceContains selected.parent (point (cornerSidePoint box side faces)) := by
  have member : selected.parent ∈ faces :=
    Eq.mpr (congrArg (fun list => selected.parent ∈ list) selected.split_eq)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  have barrierMember : faceBarrier selected.parent ∈ faces.map faceBarrier :=
    Map.mem_map_of_mem (f := faceBarrier) member
  have avoided := sample.regular (faceBarrier selected.parent) barrierMember (faceBarrier_nonzero selected.parent)
  have nonzero : coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 := by
    intro zero
    exact avoided (faceBarrier_zero_of_area_zero selected.parent selected.weights zero)
  have bounds := cornerSideWindow_bounds box proper side faces accuracy positive sample.point sample.inside
  exact ⟨nonzero, (exteriorFloor (point (cornerSidePoint box side faces)) faces).property.2
    selected.parent member (point sample.point) (determinant_ne_zero_of_area_ne_zero selected.parent nonzero)
    bounds.2.1 bounds.2.2.1 selected.weights.contains⟩

/-- Locate a nondegenerate original face of an arbitrary retained refinement at a box side point.

The finite sample is strictly inside the box and near the side point. The
location keeps its original occurrence, index and weights, and the same face
contains the side point. No containment of its vertices in the box is assumed.
-/
def Refinement.locate_cornerSide (box : Box) (proper : box.Proper)
    {original : CoordinateTriangle} {faces : List CoordinateTriangle} (refinement : Refinement original faces)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (side : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    (Σ sample : Purelib.Geometry.Projective.Hermitian.Box.Sample (faces.map faceBarrier)
        (cornerSideWindow box proper side faces accuracy positive).val,
      {selected : Location sample.point faces //
        box.StrictContains sample.point ∧
        cornerGap box side sample.point < cornerFloor box side faces ∧
        Fraction.abs (sample.point.re - (cornerSidePoint box side faces).re) < accuracy ∧
        Fraction.abs (sample.point.im - (cornerSidePoint box side faces).im) < accuracy ∧
        coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 ∧
        FaceContains selected.parent (point (cornerSidePoint box side faces))}) := by
  let window := cornerSideWindow box proper side faces accuracy positive
  let sample := Purelib.Geometry.Projective.Hermitian.Box.sampleAvoidingForms
    (faces.map faceBarrier) window.val window.property
  have bounds := cornerSideWindow_bounds box proper side faces accuracy positive sample.point sample.inside
  have sampleBounds := cornerWindow_bounds box proper side faces sample.point bounds.1
  have inside := box_inside_triangle box proper original corners sample.point sampleBounds.1.contains
  let selected := locate sample.point faces ((refinement.cover (point sample.point)).mp inside)
  have face := cornerSide_sample_face box proper side faces accuracy positive sample selected
  exact ⟨sample, selected, sampleBounds.1, sampleBounds.2, bounds.2.2.2.1, bounds.2.2.2.2, face⟩

/-- Locate the original nondegenerate cut face meeting the actual near-corner side point.

The retained avoidance sample lies in the genuine corner window and is within
both the finite exterior clearance and requested accuracy of the same side
point. The returned location is exactly the original strict-box search result,
including its split and weights; its original face contains the side point.
-/
def LineSequence.locate_cornerSide (box : Box) (proper : box.Proper)
    {original : CoordinateTriangle} {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (work : LineSequence (boxLines box) faces)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (side : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    (Σ sample : Purelib.Geometry.Projective.Hermitian.Box.Sample (work.leaves.map faceBarrier)
        (cornerSideWindow box proper side work.leaves accuracy positive).val,
      {selected : Location sample.point work.leaves //
        box.StrictContains sample.point ∧
        cornerGap box side sample.point < cornerFloor box side work.leaves ∧
        Fraction.abs (sample.point.re - (cornerSidePoint box side work.leaves).re) < accuracy ∧
        Fraction.abs (sample.point.im - (cornerSidePoint box side work.leaves).im) < accuracy ∧
        (box.Contains selected.parent.first ∧ box.Contains selected.parent.second ∧
          box.Contains selected.parent.third) ∧
        coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 ∧
        FaceContains selected.parent (point (cornerSidePoint box side work.leaves))}) := by
  let window := cornerSideWindow box proper side work.leaves accuracy positive
  let barriers := work.leaves.map faceBarrier
  let sample := Purelib.Geometry.Projective.Hermitian.Box.sampleAvoidingForms barriers window.val window.property
  have windowBounds := cornerSideWindow_bounds box proper side work.leaves accuracy positive sample.point sample.inside
  have sampleBounds := cornerWindow_bounds box proper side work.leaves sample.point windowBounds.1
  let found := work.locate_strict box proper previous corners sample.point sampleBounds.1
  have face := cornerSide_sample_face box proper side work.leaves accuracy positive sample found.val
  exact ⟨sample, found.val, sampleBounds.1, sampleBounds.2, windowBounds.2.2.2.1,
    windowBounds.2.2.2.2, found.property, face.1, face.2⟩

/-- Each point of the box is inward of its original directed side. -/
private theorem box_side_nonnegative (box : Box) (index : Fin 4) (value : Canonical)
    (inside : box.Contains value) :
    0 ≤ side (point value) (point (Corners.sideStart box index))
      (point (Corners.sideFinish box index)) := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) index
  · have reading : side (point value) (point (Corners.sideStart box 0))
        (point (Corners.sideFinish box 0)) =
        (box.xUpper - box.xLower) * (value.im - box.yLower) := by
      change (box.xUpper - box.xLower) * (value.im - box.yLower) -
        (value.re - box.xLower) * (box.yLower - box.yLower) = _
      ring1
    rw [reading]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct box.x_valid)
      (Arithmetic.sub_nonneg_direct inside.2.2.1)
  · have reading : side (point value) (point (Corners.sideStart box 1))
        (point (Corners.sideFinish box 1)) =
        (box.yUpper - box.yLower) * (box.xUpper - value.re) := by
      change (box.xUpper - box.xUpper) * (value.im - box.yLower) -
        (value.re - box.xUpper) * (box.yUpper - box.yLower) = _
      ring1
    change 0 ≤ side (point value) (point (Corners.sideStart box 1)) (point (Corners.sideFinish box 1))
    rw [reading]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct box.y_valid)
      (Arithmetic.sub_nonneg_direct inside.2.1)
  · have reading : side (point value) (point (Corners.sideStart box 2))
        (point (Corners.sideFinish box 2)) =
        (box.xUpper - box.xLower) * (box.yUpper - value.im) := by
      change (box.xLower - box.xUpper) * (value.im - box.yUpper) -
        (value.re - box.xUpper) * (box.yUpper - box.yUpper) = _
      ring1
    change 0 ≤ side (point value) (point (Corners.sideStart box 2)) (point (Corners.sideFinish box 2))
    rw [reading]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct box.x_valid)
      (Arithmetic.sub_nonneg_direct inside.2.2.2)
  · have reading : side (point value) (point (Corners.sideStart box 3))
        (point (Corners.sideFinish box 3)) =
        (box.yUpper - box.yLower) * (value.re - box.xLower) := by
      change (box.xLower - box.xLower) * (value.im - box.yUpper) -
        (value.re - box.xLower) * (box.yLower - box.yUpper) = _
      ring1
    change 0 ≤ side (point value) (point (Corners.sideStart box 3)) (point (Corners.sideFinish box 3))
    rw [reading]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct box.y_valid)
      (Arithmetic.sub_nonneg_direct inside.1)

/-- A proper box has a nonzero directed original side. -/
private theorem box_side_ne (box : Box) (proper : box.Proper) (index : Fin 4) :
    point (Corners.sideStart box index) ≠ point (Corners.sideFinish box index) := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) index
  · intro same
    exact proper.1.ne (congrArg Point.x same)
  · intro same
    exact proper.2.ne (congrArg Point.y same)
  · intro same
    exact proper.1.ne (congrArg Point.x same).symm
  · intro same
    exact proper.2.ne (congrArg Point.y same).symm

/-- The retained corner-side point lies on the directed original box line. -/
private theorem cornerSidePoint_on_line (box : Box) (index : Fin 4)
    (faces : List CoordinateTriangle) :
    side (point (cornerSidePoint box index faces)) (point (Corners.sideStart box index))
      (point (Corners.sideFinish box index)) = 0 := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) index
  · change (box.xUpper - box.xLower) * (box.yLower - box.yLower) -
      (box.xLower + cornerStep box 0 faces - box.xLower) * (box.yLower - box.yLower) = 0
    ring1
  · change (box.xUpper - box.xUpper) * (box.yLower + cornerStep box 1 faces - box.yLower) -
      (box.xUpper - box.xUpper) * (box.yUpper - box.yLower) = 0
    ring1
  · change (box.xLower - box.xUpper) * (box.yUpper - box.yUpper) -
      (box.xUpper - cornerStep box 2 faces - box.xUpper) * (box.yUpper - box.yUpper) = 0
    ring1
  · change (box.xLower - box.xLower) * (box.yUpper - cornerStep box 3 faces - box.yUpper) -
      (box.xLower - box.xLower) * (box.yLower - box.yUpper) = 0
    ring1

/-- The original located face has a strict cyclic side at the retained side point.

The line is the actual directed side of the proper box, and the three side
alternatives use the parent and index of the same location returned by
`locate_cornerSide`. Reversal is available through `StrictSide.reverse`.
-/
theorem LineSequence.locate_cornerSide_strict (box : Box) (proper : box.Proper)
    {original : CoordinateTriangle} {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (work : LineSequence (boxLines box) faces)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (index : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    let selected := (work.locate_cornerSide box proper previous corners index accuracy positive).2.val
    let q := point (cornerSidePoint box index work.leaves)
    let a := point (Corners.sideStart box index)
    let b := point (Corners.sideFinish box index)
    LiesOnTriangle.StrictSide q (point selected.parent.first) (point selected.parent.second) a b ∨
      LiesOnTriangle.StrictSide q (point selected.parent.second) (point selected.parent.third) a b ∨
      LiesOnTriangle.StrictSide q (point selected.parent.third) (point selected.parent.first) a b := by
  let result := work.locate_cornerSide box proper previous corners index accuracy positive
  let selected := result.2.val
  have facts := result.2.property.2.2.2.2
  obtain ⟨a, b, c, ha, hb, hc, sum, reading⟩ := facts.2.2
  let weights : LiesOnTriangle.Weights (point (cornerSidePoint box index work.leaves))
      (point selected.parent.first) (point selected.parent.second) (point selected.parent.third) :=
    ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, sum, reading⟩
  have different (vertex : Canonical) (atFace : VertexAt selected.parent vertex) :
      point (cornerSidePoint box index work.leaves) ≠ point vertex := by
    intro same
    apply cornerSidePoint_ne_indexedVertex box proper index work.leaves selected.faceIndex vertex
    · rw [selected.face_at]
      exact atFace
    · exact Canonical.ext (congrArg Point.x same) (congrArg Point.y same)
  have inward (vertex : Canonical) (inside : box.Contains vertex) :
      0 ≤ (1 : Rational) * side (point vertex) (point (Corners.sideStart box index))
        (point (Corners.sideFinish box index)) := by
    have h := box_side_nonnegative box index vertex inside
    have eq : (1 : Rational) * side (point vertex) (point (Corners.sideStart box index))
        (point (Corners.sideFinish box index)) =
        side (point vertex) (point (Corners.sideStart box index))
          (point (Corners.sideFinish box index)) := by ring1
    rw [eq]
    exact h
  have area : side (point selected.parent.third) (point selected.parent.first)
      (point selected.parent.second) ≠ 0 := by
    intro zero
    apply facts.2.1
    rw [signed_determinant]
    change side (point selected.parent.third) (point selected.parent.first)
      (point selected.parent.second) / 2 = 0
    rw [zero]
    rfl
  exact weights.strict_side_of_supporting_line 1 (by decide) (box_side_ne box proper index)
    area
    (cornerSidePoint_on_line box index work.leaves)
    (inward _ facts.1.1) (inward _ facts.1.2.1) (inward _ facts.1.2.2)
    (different _ (Or.inl rfl)) (different _ (Or.inr (Or.inl rfl)))
    (different _ (Or.inr (Or.inr rfl)))

end Purelib.Geometry.Triangles.BoxRefinement
