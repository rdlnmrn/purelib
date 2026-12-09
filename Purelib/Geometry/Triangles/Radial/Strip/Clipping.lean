module

public import Purelib.Geometry.Triangles.Radial.Strip.Area
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Uniform
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Stability
import Purelib.Geometry.Triangles.Containment
import Purelib.Geometry.Triangles.Crossing
import Purelib.Geometry.Triangles.Crossing.Side
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Exact clipped area and tagged error for the regular radial strip -/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_eq_sum coordinateSum_map_eq_sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells cells_proper)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Triangles.Crossing.Chain (point reading)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The ordered triangle of the original radial segment from zero through the given scale. -/
@[expose] def scaleTriangle (scale : Rational) : CoordinateTriangle :=
  ⟨⟨0, 0⟩, ⟨scale, 0⟩, ⟨0, scale⟩⟩

/-- The actual outer and inner radial triangles form the two ordered clipping sources. -/
@[expose] def stripTriangles (cut : Rational) : List CoordinateTriangle :=
  [scaleTriangle 1, scaleTriangle cut]

/-- The interior area of the original scaled image has the signed radial square value. -/
private theorem scaleTriangle_area (scale : Rational) :
    coordinateTriangleArea (scaleTriangle scale).first (scaleTriangle scale).second (scaleTriangle scale).third =
      scale ^ 2 / 2 := by
  apply congrArg (fun value : Rational => value / 2)
  change (scale - 0) * (scale - 0) - (0 - 0) * (0 - 0) = scale ^ 2
  ring1

/-- An actual scaled triangle member is characterized by its original positive radial coordinates. -/
private theorem scaleTriangle_contains (scale : Rational) (positive : 0 < scale) (tag : Canonical) :
    LiesOnTriangle (point tag) (point (scaleTriangle scale).first) (point (scaleTriangle scale).second)
      (point (scaleTriangle scale).third) ↔ 0 ≤ tag.re ∧ 0 ≤ tag.im ∧ tag.re + tag.im ≤ scale := by
  let a : Point Rational := ⟨0, 0⟩
  let b : Point Rational := ⟨scale, 0⟩
  let c : Point Rational := ⟨0, scale⟩
  constructor
  · rintro ⟨first, second, third, firstLo, secondLo, thirdLo, total, original⟩
    have xRead : second * scale = tag.re := by
      have x := congrArg Point.x original
      change first * 0 + second * scale + third * 0 = tag.re at x
      exact (show second * scale = first * 0 + second * scale + third * 0 by ring1).trans x
    have yRead : third * scale = tag.im := by
      have y := congrArg Point.y original
      change first * 0 + second * 0 + third * scale = tag.im at y
      exact (show third * scale = first * 0 + second * 0 + third * scale by ring1).trans y
    refine ⟨xRead ▸ Arithmetic.mul_nonneg_direct secondLo positive.le,
      yRead ▸ Arithmetic.mul_nonneg_direct thirdLo positive.le, ?_⟩
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.add_le_add_direct firstLo (le_refl (second + third))) positive.le
    calc
      _ = (0 + (second + third)) * scale := by rw [← xRead, ← yRead]; ring1
      _ ≤ (first + (second + third)) * scale := h
      _ = scale := by
        rw [show first + (second + third) = 1 from (by ring1 : _ = first + second + third).trans total]
        ring1
  · intro h
    let x := tag.re / scale
    let y := tag.im / scale
    have xRead := Fraction.Field.div_mul_cancel_of_ne tag.re scale (Ne.symm positive.ne)
    have yRead := Fraction.Field.div_mul_cancel_of_ne tag.im scale (Ne.symm positive.ne)
    have sumHi : x + y ≤ 1 := by
      apply Arithmetic.le_of_mul_le_mul_right_direct (c := scale) _ positive
      calc
        _ = x * scale + y * scale := by ring1
        _ = tag.re + tag.im := congrArg₂ (fun first last : Rational => first + last) xRead yRead
        _ ≤ scale := h.2.2
        _ = 1 * scale := by ring1
    refine LiesOnTriangle.ofWeights (point tag) a b c (1 - (x + y)) x y
      (Arithmetic.sub_nonneg_direct sumHi) (Fraction.Order.Field.div_nonneg_direct h.1 positive.le)
      (Fraction.Order.Field.div_nonneg_direct h.2.1 positive.le) (by ring1) ?_
    apply Point.ext
    · change (1 - (x + y)) * 0 + x * scale + y * 0 = tag.re
      exact (show _ = x * scale by ring1).trans xRead
    · change (1 - (x + y)) * 0 + x * 0 + y * scale = tag.im
      exact (show _ = y * scale by ring1).trans yRead

/-- The unchanged signed clip of each original scale triangle reads exactly over the actual target grid. -/
private theorem scaleTriangle_column_sum {root : Box} {depth : Nat}
    (observed : Mesh.Observation (Mesh.uniform root depth) (fun _ => (1 : Rational)))
    (scale : Rational) (triangleInside : root.Contains (scaleTriangle scale).first ∧
      root.Contains (scaleTriangle scale).second ∧ root.Contains (scaleTriangle scale).third) :
    sumFin (fun j : Fin observed.samples.length => cellArea (observed.samples.get j).box (scaleTriangle scale)) =
      scale ^ 2 / 2 := by
  let rows : List Unit := [()]
  let faces := fun _ : Unit => [scaleTriangle scale]
  let overlaps := Overlaps.build rows observed.samples faces Mesh.Sample.box
  let row : Fin rows.length := ⟨0, by decide⟩
  have covered : ∀ face ∈ faces (rows.get row), root.Contains face.first ∧ root.Contains face.second ∧
      root.Contains face.third := by
    intro face member
    cases member with
    | head => exact triangleInside
    | tail _ absent => cases absent
  calc
    _ = sumFin (overlaps.weight row) := sumFin_congr fun j => (overlaps.weight_singleton row j _ rfl).symm
    _ = CoordinateFan.areaSum (faces (rows.get row)) := overlaps.source_area_uniform row covered
    _ = _ := by
      change coordinateTriangleArea (scaleTriangle scale).first (scaleTriangle scale).second
        (scaleTriangle scale).third + 0 = _
      rw [add_zero, scaleTriangle_area]

/-- The sign and strict interior reading use the original ordered scale triangle. -/
private theorem scaleTriangle_clear_data (scale : Rational) (positive : 0 < scale)
    {box : Box} (tag : Canonical) (member : box.Contains tag) (clear : EdgeClear box (scaleTriangle scale))
    (inside : 0 ≤ tag.re ∧ 0 ≤ tag.im ∧ tag.re + tag.im ≤ scale) :
    reading (point tag) (scaleTriangle scale) = 1 ∧ tag.re + tag.im < scale := by
  let face := scaleTriangle scale
  let a := point face.first
  let b := point face.second
  let c := point face.third
  let q := point tag
  have sign : 0 < Crossing.side c a b := by
    have scalar : Crossing.side c a b = scale * scale := by
      change (scale - 0) * (scale - 0) - (0 - 0) * (0 - 0) = _
      ring1
    exact (Arithmetic.mul_pos_direct positive positive).trans_eq scalar.symm
  have barycentric := (scaleTriangle_contains scale positive tag).mpr inside
  have avoids := clear tag member
  rcases Crossing.strict_sides_of_member_avoiding_edges q a b c barycentric avoids.1 avoids.2.1 avoids.2.2 with
    forward | backward
  · have slack : 0 < scale * (scale - (tag.re + tag.im)) := by
      apply forward.2.2.1.trans_eq
      dsimp only [Crossing.side, positionDeterminant, displacement, b, c, q, face, scaleTriangle, point]
      ring1
    have strict : tag.re + tag.im < scale := by
      have scalar : 0 < scale - (tag.re + tag.im) :=
        Arithmetic.lt_of_mul_lt_mul_right_direct (by
          calc
            0 * scale = 0 := by ring1
            _ < _ := slack
            _ = _ := by ring1) positive
      exact Arithmetic.lt_of_sub_pos_direct scalar
    exact ⟨Crossing.triangle_of_positive_sides q a b c forward.2.1 forward.2.2.1 forward.2.2.2, strict⟩
  · exact (lt_irrefl _ (sign.trans backward.1)).elim

/-- Clear actual leaf boxes clip to their own entire area or zero according to the original scale test. -/
private theorem scaleTriangle_clip_of_clear (scale : Rational) (positive : 0 < scale)
    (entry : Mesh.Sample (fun _ => (1 : Rational))) (proper : entry.box.Proper)
    (clear : EdgeClear entry.box (scaleTriangle scale)) :
    cellArea entry.box (scaleTriangle scale) =
      if 0 ≤ entry.tag.point.re ∧ 0 ≤ entry.tag.point.im ∧ entry.tag.point.re + entry.tag.point.im ≤ scale
      then entry.weight else 0 := by
  let tag := entry.tag.point
  have clip := cellArea_eq_tagCrossing_of_edgeClear proper entry.tag (scaleTriangle scale) clear
  rw [clip, ← entry.weight_eq]
  by_cases inside : 0 ≤ tag.re ∧ 0 ≤ tag.im ∧ tag.re + tag.im ≤ scale
  · have signed := (scaleTriangle_clear_data scale positive tag entry.tag.inside clear inside).1
    rw [ite_eq_left inside, signed]
    change 1 * entry.weight = _
    ring1
  · have signed : reading (point tag) (scaleTriangle scale) = 0 := by
      by_cases zero : reading (point tag) (scaleTriangle scale) = 0
      · exact zero
      · exact (inside ((scaleTriangle_contains scale positive tag).mp
          (Crossing.contains_of_crossing _ _ _ _ zero))).elim
    rw [ite_eq_right inside, signed]
    change 0 * entry.weight = _
    ring1

/-- The retained right-strip mask reads the difference of the original outer and inner clear clips. -/
private theorem regular_clip_of_clear {cut : Rational} (positive : 0 < cut) (atMostOne : cut ≤ 1)
    (entry : Mesh.Sample (fun _ => (1 : Rational))) (proper : entry.box.Proper)
    (outer : EdgeClear entry.box (scaleTriangle 1)) (inner : EdgeClear entry.box (scaleTriangle cut)) :
    cellArea entry.box (scaleTriangle 1) - cellArea entry.box (scaleTriangle cut) =
      if regularImage cut entry.tag.point then entry.weight else 0 := by
  let tag := entry.tag.point
  let small := 0 ≤ tag.re ∧ 0 ≤ tag.im ∧ tag.re + tag.im ≤ cut
  have outerRead := scaleTriangle_clip_of_clear 1 (by decide) entry proper outer
  have innerRead := scaleTriangle_clip_of_clear cut positive entry proper inner
  change cellArea entry.box (scaleTriangle 1) = (if image tag then entry.weight else 0) at outerRead
  change cellArea entry.box (scaleTriangle cut) = (if small then entry.weight else 0) at innerRead
  rw [outerRead, innerRead]
  by_cases low : small
  · have outerMem : image tag := ⟨low.1, low.2.1, low.2.2.trans atMostOne⟩
    have strict := (scaleTriangle_clear_data cut positive tag entry.tag.inside inner low).2
    have excluded : ¬ regularImage cut tag := fun regular => lt_irrefl _ (strict.trans_le regular.2)
    rw [ite_eq_left low, ite_eq_left outerMem, ite_eq_right excluded]
    ring1
  · rw [ite_eq_right low]
    by_cases whole : image tag
    · have always : regularImage cut tag :=
        ⟨whole, (lt_of_not_ge (fun atMost => low ⟨whole.1, whole.2.1, atMost⟩)).le⟩
      rw [ite_eq_left whole, ite_eq_left always]
      ring1
    · rw [ite_eq_right whole, ite_eq_right (fun regular : regularImage cut tag => whole regular.1)]
      ring1

/-- A signed reading error supported on selected actual entries pays only their retained weights. -/
private theorem supported_error_sum {density : Canonical → Rational}
    (samples : List (Mesh.Sample density)) (paid : Mesh.Sample density → Bool) (error : Mesh.Sample density → Rational)
    (rate : Rational) (bound : ∀ entry ∈ samples,
      Fraction.abs (error entry) ≤ if paid entry then entry.weight * rate else 0) :
    Fraction.abs (samples.map error).sum ≤ ((samples.filter paid).map Mesh.Sample.weight).sum * rate := by
  induction samples with
  | nil =>
    change Fraction.abs (0 : Rational) ≤ 0 * rate
    rw [Bounds.Abs.abs_of_nonnegative (le_refl 0), Fraction.Field.zero_mul_direct]
  | cons entry rest retained =>
    have first := bound entry List.mem_cons_self
    have next := retained (fun candidate saved => bound candidate (List.mem_cons_of_mem _ saved))
    have add := (Bounds.Abs.abs_add_le_direct (error entry) (rest.map error).sum).trans
      (Arithmetic.add_le_add_direct first next)
    change Fraction.abs (error entry + (rest.map error).sum) ≤ _
    rw [Purelib.Data.List.Filter.filter_cons]
    cases selected : paid entry with
    | false =>
      rw [selected] at add
      exact add.trans_eq (by
        change 0 + ((rest.filter paid).map Mesh.Sample.weight).sum * rate =
          ((rest.filter paid).map Mesh.Sample.weight).sum * rate
        ring1)
    | true =>
      rw [selected] at add
      exact add.trans_eq (by
        change entry.weight * rate + ((rest.filter paid).map Mesh.Sample.weight).sum * rate =
          (entry.weight + ((rest.filter paid).map Mesh.Sample.weight).sum) * rate
        ring1)

/-- Pay the original uniform physical reading by the actual triangle clipping and its boundary cover.

The exact clipped area is the difference of the two original radial
triangles' areas. Every target sample keeps its original leaf, tag and
weight. Off the certified geometric cover, its clip agrees with the
regular-strip tag mask. The original covered leaves alone pay the error.
-/
theorem regularImage_mask_error {root : Box} {depth : Nat}
    (observed : Mesh.Observation (Mesh.uniform root depth) (fun _ => (1 : Rational)))
    (cut : Rational) (positive : 0 < cut) (atMostOne : cut ≤ 1)
    (covered : ∀ face ∈ stripTriangles cut, root.Contains face.first ∧ root.Contains face.second ∧
      root.Contains face.third)
    (rootProper : root.Proper)
    (cover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin)
    (fine : (Mesh.uniform root depth).Fine (margin ^ 2))
    (clear : ∀ entry ∈ observed.samples, Mesh.meetsCover entry.box cover = false →
      EdgeClear entry.box (scaleTriangle 1) ∧ EdgeClear entry.box (scaleTriangle cut)) :
    Fraction.abs ((1 - cut ^ 2) / 2 - (observed.mask (regularImage cut)).total) ≤
      (cover.map fun box => boxContent (box.enlarge margin nonnegative)).sum * 513 := by
  have partition := observed.uniform_boxes_perm
  have proper (entry : Mesh.Sample (fun _ => (1 : Rational))) (member : entry ∈ observed.samples) :
      entry.box.Proper := by
    have listed : entry.box ∈ observed.samples.map Mesh.Sample.box :=
      Purelib.Data.List.Map.mem_map.mpr ⟨entry, member, rfl⟩
    exact cells_proper depth rootProper ((Purelib.Data.List.Permutation.mem_iff partition _).mp listed)
  let err := fun entry : Mesh.Sample (fun _ => (1 : Rational)) =>
    cellArea entry.box (scaleTriangle 1) - cellArea entry.box (scaleTriangle cut) -
      (if regularImage cut entry.tag.point then entry.weight else 0)
  have mask := observed.signedMask_total (regularImage cut) 1
  rw [one_mul] at mask
  have read : (observed.mask (regularImage cut)).total =
      sumFin (fun j : Fin observed.samples.length =>
        let entry := observed.samples.get j
        if regularImage cut entry.tag.point then entry.weight else 0) := by
    refine mask.trans (sumFin_congr fun j => ?_)
    let entry := observed.samples.get j
    change (if regularImage cut entry.tag.point then (1 : Rational) else 0) * entry.weighted = _
    have weight : entry.weighted = entry.weight := by
      change entry.value * entry.weight = _
      rw [entry.value_eq]
      exact one_mul _
    rw [weight]
    by_cases inside : regularImage cut entry.tag.point
    · rw [ite_eq_left inside, ite_eq_left inside, one_mul]
    · rw [ite_eq_right inside, ite_eq_right inside, Fraction.Field.zero_mul_direct]
  have errorTotal : (observed.samples.map err).sum = (1 - cut ^ 2) / 2 - (observed.mask (regularImage cut)).total := by
    rw [← coordinateSum_eq_sum, coordinateSum_map_eq_sumFin]
    let outer := fun j : Fin observed.samples.length => cellArea (observed.samples.get j).box (scaleTriangle 1)
    let inner := fun j : Fin observed.samples.length => cellArea (observed.samples.get j).box (scaleTriangle cut)
    let tagArea := fun j : Fin observed.samples.length =>
      let entry := observed.samples.get j
      if regularImage cut entry.tag.point then entry.weight else 0
    change sumFin (fun j => (outer j - inner j) - tagArea j) = _
    rw [sumFin_sub (fun j => outer j - inner j) tagArea, sumFin_sub outer inner]
    change (sumFin outer - sumFin inner) - _ = _
    dsimp only [outer, inner]
    rw [← (show (observed.mask (regularImage cut)).total = sumFin tagArea from read)]
    rw [scaleTriangle_column_sum observed 1 (covered _ List.mem_cons_self)]
    rw [scaleTriangle_column_sum observed cut (covered _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    rw [show (1 : Rational) ^ 2 = 1 by decide]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have bounded (entry : Mesh.Sample (fun _ => (1 : Rational))) (saved : entry ∈ observed.samples) :
      Fraction.abs (err entry) ≤ if Mesh.meetsCover entry.box cover then entry.weight * 513 else 0 := by
    cases visit : Mesh.meetsCover entry.box cover with
    | false =>
      have avoids := clear entry saved visit
      have exactClip := regular_clip_of_clear positive atMostOne entry (proper entry saved) avoids.1 avoids.2
      have zero : err entry = 0 := by
        dsimp only [err]
        rw [exactClip]
        ring1
      change Fraction.abs (err entry) ≤ 0
      rw [zero, Bounds.Abs.abs_of_nonnegative (le_refl 0)]
    | true =>
      have weight : 0 ≤ entry.weight := entry.weight_eq ▸ boxContent_nonneg _
      have readBound : Fraction.abs (if regularImage cut entry.tag.point then entry.weight else 0) ≤ entry.weight := by
        by_cases inside : regularImage cut entry.tag.point
        · rw [ite_eq_left inside, Bounds.Abs.abs_of_nonnegative weight]
        · rw [ite_eq_right inside, Bounds.Abs.abs_of_nonnegative (le_refl 0)]
          exact weight
      have outer := cellArea_abs_le_boxContent entry.box (scaleTriangle 1)
      have inner := cellArea_abs_le_boxContent entry.box (scaleTriangle cut)
      rw [← entry.weight_eq] at outer inner
      let readingArea := if regularImage cut entry.tag.point then entry.weight else 0
      have sub (first last : Rational) : Fraction.abs (first - last) ≤ Fraction.abs first + Fraction.abs last := by
        rw [show first - last = first + (-last) by ring1]
        have h := Bounds.Abs.abs_add_le_direct first (-last)
        rw [Bounds.Abs.abs_neg_direct] at h
        exact h
      change Fraction.abs (cellArea entry.box (scaleTriangle 1) - cellArea entry.box (scaleTriangle cut) -
        readingArea) ≤ entry.weight * 513
      calc
        _ ≤ (Fraction.abs (cellArea entry.box (scaleTriangle 1) - cellArea entry.box (scaleTriangle cut))) +
          Fraction.abs readingArea := sub _ _
        _ ≤ (256 * entry.weight + 256 * entry.weight) + entry.weight :=
          Arithmetic.add_le_add_direct ((sub _ _).trans (Arithmetic.add_le_add_direct outer inner)) readBound
        _ = _ := by ring1
  have actual := supported_error_sum observed.samples (fun entry => Mesh.meetsCover entry.box cover) err 513 bounded
  rw [errorTotal] at actual
  have area := observed.boundarySamples_cover_le cover nonnegative fine
  have rate : (0 : Rational) ≤ 513 := by decide +kernel
  exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct area rate)

/-- Compare the original regular source and independently tagged physical strip readings.

The two finite observations share the exact signed area via the source
moment and the two actual target clipping rows. The displayed error
charges the source variation and the original target boundary cover.
-/
theorem regularStrip_error (expressions : RationalMap.Expressions map)
    (cut : Rational) (inside : Box.unit.xLower ≤ cut ∧ cut ≤ Box.unit.xUpper) (positive : 0 < cut)
    {mesh : Mesh (Box.unit.verticalRight cut inside)}
    (source : Mesh.Observation mesh (pullbackDensity expressions (fun _ => 1)))
    {root : Box} {depth : Nat}
    (target : Mesh.Observation (Mesh.uniform root depth) (fun _ => (1 : Rational)))
    (covered : ∀ face ∈ stripTriangles cut, root.Contains face.first ∧ root.Contains face.second ∧
      root.Contains face.third)
    (rootProper : root.Proper)
    (cover : List Box) {sourceMargin targetMargin : Rational}
    (sourceNonnegative : 0 ≤ sourceMargin) (targetNonnegative : 0 ≤ targetMargin)
    (sourceFine : mesh.Fine (sourceMargin ^ 2))
    (targetFine : (Mesh.uniform root depth).Fine (targetMargin ^ 2))
    (clear : ∀ entry ∈ target.samples, Mesh.meetsCover entry.box cover = false →
      EdgeClear entry.box (scaleTriangle 1) ∧ EdgeClear entry.box (scaleTriangle cut)) :
    Fraction.abs (source.total - (target.mask (regularImage cut)).total) ≤
      3 * sourceMargin * (1 - cut) +
        (cover.map fun box => boxContent (box.enlarge targetMargin targetNonnegative)).sum *
      513 := by
  let area := (1 - cut ^ 2) / 2
  let targetTotal := (target.mask (regularImage cut)).total
  have sourceBound := regularChild_moment_bounds expressions cut inside source sourceNonnegative sourceFine
  have sourceError : Fraction.abs (source.total - area) ≤ 3 * sourceMargin * (1 - cut) := by
    rw [Bounds.Abs.abs_sub_comm_direct]
    apply Basic.max_le sourceBound.2
    exact (Arithmetic.neg_le_neg_direct sourceBound.1).trans_eq (by ring1)
  have targetError := regularImage_mask_error target cut positive inside.2 covered rootProper cover
    targetNonnegative targetFine clear
  change Fraction.abs (source.total - targetTotal) ≤ _
  rw [show source.total - targetTotal = (source.total - area) + (area - targetTotal) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct sourceError targetError)

end Purelib.Geometry.Triangles.Radial

end
