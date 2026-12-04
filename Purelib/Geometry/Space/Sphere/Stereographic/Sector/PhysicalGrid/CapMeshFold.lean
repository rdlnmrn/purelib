module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.CapMeshComparison
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceWidth
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # Ordered cap mesh comparison

The overlap word retains the original mesh observation and the supplied grid
reading, including their original tags and clamped overlap contents.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List.Rat.Linear
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

/-- The ordered overlap sample payments regroup at the same original leaves.

Both closed-cover tests inspect each original sample box. The original
content conservation includes repeated and zero-content leaves.
-/
theorem capMeshSamplePayment_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * capMeshSamplePayment tagged observation cover margin index.1)).sum =
      (observation.samples.map (fun sample => sample.weight *
        (if Mesh.meetsCover sample.box tagged.reading.chordCover = true then 4
         else if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin))).sum := by
  let target := tagged.reading.grid.productPartition
  let pay := capMeshSamplePayment tagged observation cover margin
  rw [indices_sum]
  have grouped (i : Fin observation.samples.length) :
      sumFin (fun x : Fin target.horizontal.intervals.length =>
        sumFin (fun y : Fin target.vertical.intervals.length =>
          content (observation := observation) (target := target) (i, x, y) * pay i)) =
        (observation.samples.get i).weight * pay i := by
    calc
      _ = sumFin (fun x : Fin target.horizontal.intervals.length =>
          (sumFin (fun y : Fin target.vertical.intervals.length =>
            content (observation := observation) (target := target) (i, x, y))) * pay i) :=
        sumFin_congr (fun _ => sumFin_mul_right _ _)
      _ = (sumFin (fun x : Fin target.horizontal.intervals.length =>
          sumFin (fun y : Fin target.vertical.intervals.length =>
            content (observation := observation) (target := target) (i, x, y)))) * pay i :=
        sumFin_mul_right _ _
      _ = _ := congrArg (· * pay i) (sample_content observation target i)
  change sumFin (fun i : Fin observation.samples.length => sumFin (fun x : Fin target.horizontal.intervals.length =>
    sumFin (fun y : Fin target.vertical.intervals.length =>
      content (observation := observation) (target := target) (i, x, y) * pay i))) = _
  rw [sumFin_congr grouped]
  let term := fun sample : Mesh.Sample (capReading quarter) => sample.weight *
    (if Mesh.meetsCover sample.box tagged.reading.chordCover = true then 4
     else if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin)
  have fold := Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_eq_sumFin observation.samples term
  change coordinateSum (observation.samples.map term) =
    sumFin (fun i : Fin observation.samples.length => (observation.samples.get i).weight * pay i) at fold
  have sumEqual (values : List Rational) : coordinateSum values = values.sum := by
    induction values with
    | nil => rfl
    | cons head tail ih => exact congrArg (head + ·) ih
  exact fold.symm.trans (sumEqual _)

/-- The actual overlap contents regroup the original target cell oscillations.

Each target value uses the supplied reading's cap cell and its original square;
the overlap contents are conserved across the original sample occurrences.
-/
theorem capMeshTargetOscillation_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * ((tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).upper -
        (tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).lower))).sum =
      coordinateSum ((Grid.squares (2 ^ depth)).map (fun index =>
        (tagged.reading.capCell (Cell.build quarter index)).upper -
          (tagged.reading.capCell (Cell.build quarter index)).lower)) * Grid.area (2 ^ depth) := by
  let value := fun index => (tagged.reading.capCell (Cell.build quarter index)).upper -
    (tagged.reading.capCell (Cell.build quarter index)).lower
  have swap : ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * value (meshGridIndex tagged observation index))).sum =
      ((indices observation tagged.reading.grid.productPartition).map (fun index =>
        value (meshGridIndex tagged observation index) * content index)).sum := by
    apply sum_congr
    intro index _
    ring1
  exact swap.trans (meshGridTarget_sum tagged.reading.grid observation value)

/-- The target fold is paid by the same reading's child payments, radius and closed chord tests.

The ordered square word retains each original child payment and the inclusive
chord indicator before their aggregate area bounds are applied.
-/
theorem capMeshTargetOscillation_payment_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * ((tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).upper -
        (tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).lower))).sum ≤
      coordinateSum ((Grid.squares (2 ^ depth)).map (fun index =>
        (tagged.reading.childPayment index + tagged.reading.meshRadius) +
          (if ChordCrossing index then 4 else 0))) * Grid.area (2 ^ depth) := by
  rw [capMeshTargetOscillation_sum]
  let reading := tagged.reading
  have word (items : List (Grid.Index (2 ^ depth))) :
      coordinateSum (items.map (fun index =>
        (reading.capCell (Cell.build quarter index)).upper -
          (reading.capCell (Cell.build quarter index)).lower)) ≤
      coordinateSum (items.map (fun index =>
        (reading.childPayment index + reading.meshRadius) + (if ChordCrossing index then 4 else 0))) := by
    induction items with
    | nil => exact le_rfl
    | cons head tail ih =>
        let cell := Cell.build quarter head
        have point := (reading.pieceCell_oscillation_le cell).2.trans
          (Arithmetic.add_le_add_direct (reading.boxCell_oscillation_le cell) (le_refl _))
        exact Arithmetic.add_le_add_direct point ih
  have meshNonnegative : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
  have areaNonnegative : (0 : Rational) ≤ Grid.area (2 ^ depth) :=
    Arithmetic.mul_nonneg_direct meshNonnegative meshNonnegative
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (word _) areaNonnegative

/-- A Boolean-selected weighted word is the corresponding filtered word. -/
private theorem selected_weight_sum {α : Type} (values : List α) (selected : α → Bool)
    (weight : α → Rational) :
    (values.map (fun value => if selected value then weight value else 0)).sum =
      ((values.filter selected).map weight).sum := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      cases hit : selected head with
      | false =>
          rw [Purelib.Data.List.Filter.filter_cons_of_neg (by rw [hit]; intro impossible; nomatch impossible)]
          change (if selected head then weight head else 0) +
            (tail.map (fun value => if selected value then weight value else 0)).sum = _
          rw [hit, ih]
          change (0 : Rational) + _ = _
          ring1
      | true =>
          rw [Purelib.Data.List.Filter.filter_cons_of_pos hit]
          change (if selected head then weight head else 0) +
            (tail.map (fun value => if selected value then weight value else 0)).sum =
              weight head + ((tail.filter selected).map weight).sum
          rw [hit, ih]
          rfl

/-- Original leaf payments are bounded by the actual circle and chord sample words. -/
theorem capMeshSamplePayment_sum_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * capMeshSamplePayment tagged observation cover margin index.1)).sum ≤
      2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum +
        4 * ((observation.boundarySamples tagged.reading.chordCover).map Mesh.Sample.weight).sum := by
  rw [capMeshSamplePayment_sum]
  let circle := fun sample : Mesh.Sample (capReading quarter) => Mesh.meetsCover sample.box cover
  let chord := fun sample : Mesh.Sample (capReading quarter) => Mesh.meetsCover sample.box tagged.reading.chordCover
  have coefficientEq : (2000 : Rational) = Fraction.Cast.fromInt 2000 :=
    Fraction.Cast.natCast_eq_fromInt 2000
  let base : Rational := Fraction.Cast.fromInt 2000 * margin
  have coefficient : (0 : Rational) ≤ Fraction.Cast.fromInt 2000 := by decide
  have baseNonnegative : 0 ≤ base := Arithmetic.mul_nonneg_direct coefficient nonnegative
  have pointwise (sample : Mesh.Sample (capReading quarter)) :
      sample.weight * (if Mesh.meetsCover sample.box tagged.reading.chordCover = true then 4
        else if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin) ≤
      (sample.weight * base + (if circle sample then sample.weight * 4 else 0)) +
        (if chord sample then sample.weight * 4 else 0) := by
    rewrite [coefficientEq]
    have weight : 0 ≤ sample.weight := sample.weight_eq.symm ▸ Box.Content.boxContent_nonneg sample.box
    have wb := Arithmetic.mul_nonneg_direct weight baseNonnegative
    have w4 := Arithmetic.mul_nonneg_direct weight (show (0 : Rational) ≤ 4 by decide)
    change sample.weight * (if chord sample = true then 4 else if circle sample = true then 4 else base) ≤ _
    cases hc : chord sample <;> cases hs : circle sample
    · change sample.weight * base ≤ sample.weight * base + 0 + 0
      exact ((add_zero (sample.weight * base + 0)).trans (add_zero _)).symm.le
    · change sample.weight * 4 ≤ sample.weight * base + sample.weight * 4 + 0
      have h := Arithmetic.add_le_add_direct wb (le_refl (sample.weight * 4))
      have eq : (0 : Rational) + sample.weight * 4 = sample.weight * 4 := zero_add _
      rw [eq] at h
      exact h.trans_eq (add_zero _).symm
    · change sample.weight * 4 ≤ sample.weight * base + 0 + sample.weight * 4
      have h := Arithmetic.add_le_add_direct wb (le_refl (sample.weight * 4))
      have eq : (0 : Rational) + sample.weight * 4 = sample.weight * 4 := zero_add _
      rw [eq] at h
      exact h.trans_eq (congrArg (fun scale : Rational => scale + sample.weight * 4) (add_zero _).symm)
    · change sample.weight * 4 ≤ sample.weight * base + sample.weight * 4 + sample.weight * 4
      have h := Arithmetic.add_le_add_direct wb w4
      have h' := Arithmetic.add_le_add_direct h (le_refl (sample.weight * 4))
      have eq : (0 : Rational) + 0 + sample.weight * 4 = sample.weight * 4 := by
        rw [zero_add, zero_add]
      rw [eq] at h'
      exact h'
  have bound := sum_le _ _ observation.samples (fun sample _ => pointwise sample)
  rw [sum_add, sum_add, sum_mul_right, selected_weight_sum, selected_weight_sum,
    sum_mul_right, sum_mul_right, mesh_sample_weights_sum observation] at bound
  change _ ≤ (1 * base + (((observation.boundarySamples cover).map Mesh.Sample.weight).sum * 4)) +
    (((observation.boundarySamples tagged.reading.chordCover).map Mesh.Sample.weight).sum * 4) at bound
  let circleWeight := ((observation.boundarySamples cover).map Mesh.Sample.weight).sum
  let chordWeight := ((observation.boundarySamples tagged.reading.chordCover).map Mesh.Sample.weight).sum
  have scalar : 1 * base + circleWeight * 4 + chordWeight * 4 = base + 4 * circleWeight + 4 * chordWeight := by
    rw [one_mul, mul_comm circleWeight 4, mul_comm chordWeight 4]
  have originalBase : base = 2000 * margin :=
    congrArg (fun scaling : Rational => scaling * margin) coefficientEq.symm
  exact (bound.trans_eq scalar).trans_eq
    (congrArg (fun value : Rational => value + 4 * circleWeight + 4 * chordWeight) originalBase)

/-- The target oscillation fold is the width of the same reading's cap enclosure. -/
theorem capMeshTargetOscillation_eq_width {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * ((tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).upper -
        (tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).lower))).sum =
      tagged.reading.capBound.width := by
  rw [capMeshTargetOscillation_sum]
  let reading := tagged.reading
  have fold (items : List (Grid.Index (2 ^ depth))) :
      Purelib.Integration.integralOscillation (Purelib.Integration.Box.Cell.boxIntegrationCells
          ((items.map (Cell.build quarter)).map reading.capCell)) =
        coordinateSum (items.map (fun index =>
          (reading.capCell (Cell.build quarter index)).upper -
            (reading.capCell (Cell.build quarter index)).lower)) * Grid.area (2 ^ depth) := by
    induction items with
    | nil => change (0 : Rational) = 0 * Grid.area (2 ^ depth); ring1
    | cons head tail ih =>
        let cell := Cell.build quarter head
        have area : Box.Content.boxContent (reading.capCell cell).box = Grid.area (2 ^ depth) := by
          rw [reading.capCell_box, reading.squareBox_content]
        change Box.Content.boxContent (reading.capCell cell).box *
            ((reading.capCell cell).upper - (reading.capCell cell).lower) +
          Purelib.Integration.integralOscillation (Purelib.Integration.Box.Cell.boxIntegrationCells
            ((tail.map (Cell.build quarter)).map reading.capCell)) =
          ((reading.capCell cell).upper - (reading.capCell cell).lower +
            coordinateSum (tail.map (fun index =>
              (reading.capCell (Cell.build quarter index)).upper -
                (reading.capCell (Cell.build quarter index)).lower))) * Grid.area (2 ^ depth)
        rw [area, ih]
        ring1
  change _ = (Purelib.Integration.Box.Cell.boxIntegralBound reading.capCells).width
  rw [Purelib.Integration.Box.Cell.boxIntegralBound_width]
  unfold Reading.capCells
  rw [reading.cells_eq, reading.grid.cells_eq]
  exact (fold _).symm

/-- The overlap payments use the original selected leaves and cap-cell width. -/
theorem capMeshOverlapPayment_sum_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) :
    ((indices observation tagged.reading.grid.productPartition).map
      (capMeshOverlapPayment tagged observation cover margin)).sum ≤
      (2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum +
        4 * ((observation.boundarySamples tagged.reading.chordCover).map Mesh.Sample.weight).sum) +
      ((4000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) +
        4 * Grid.chordArea (2 ^ depth)) := by
  let occurrences := indices observation tagged.reading.grid.productPartition
  let sample := fun index : Index observation tagged.reading.grid.productPartition =>
    content index * capMeshSamplePayment tagged observation cover margin index.1
  let target := fun index : Index observation tagged.reading.grid.productPartition =>
    content index * ((tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).upper -
      (tagged.reading.capCell (Cell.build quarter (meshGridIndex tagged observation index))).lower)
  have split : (occurrences.map (capMeshOverlapPayment tagged observation cover margin)).sum =
      (occurrences.map sample).sum + (occurrences.map target).sum := by
    calc
      _ = (occurrences.map (fun index => sample index + target index)).sum := by
        apply sum_congr
        intro index _
        unfold capMeshOverlapPayment
        change content index * (_ + _) = content index * _ + content index * _
        ring1
      _ = _ := sum_add sample target occurrences
  rw [split, capMeshTargetOscillation_eq_width]
  have width := tagged.reading.pieceBounds_width_area_le.2
  have box := tagged.reading.boxBound_width_area_le
  have total := Arithmetic.add_le_add_direct box (le_refl (4 * Grid.chordArea (2 ^ depth)))
  exact Arithmetic.add_le_add_direct (capMeshSamplePayment_sum_le tagged observation cover margin nonnegative)
    (width.trans total)

/-- The ordered cap overlap differences recover the two original totals.

Each occurrence uses the original sample tag and the supplied reading's piece
tag; content conservation applies even to collapsed overlaps.
-/
theorem capMeshOverlapDifference_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map
      (capMeshOverlapDifference tagged observation)).sum = observation.total - tagged.reading.capTagTotal := by
  let occurrences := indices observation tagged.reading.grid.productPartition
  have split : ∀ values : List (Index observation tagged.reading.grid.productPartition),
      (values.map (capMeshOverlapDifference tagged observation)).sum =
        (values.map weighted).sum - (values.map (meshGridCapWeighted tagged.reading observation)).sum := by
    intro values
    induction values with
    | nil => change (0 : Rational) = 0 - 0; ring1
    | cons head tail ih =>
        have point : capMeshOverlapDifference tagged observation head =
            weighted head - meshGridCapWeighted tagged.reading observation head := by
          unfold capMeshOverlapDifference weighted meshGridCapWeighted meshGridIndex
          rw [(GridOverlap.sample head).value_eq]
          ring1
        change capMeshOverlapDifference tagged observation head +
            (tail.map (capMeshOverlapDifference tagged observation)).sum =
          (weighted head + (tail.map weighted).sum) -
            (meshGridCapWeighted tagged.reading observation head +
              (tail.map (meshGridCapWeighted tagged.reading observation)).sum)
        rw [point, ih]
        ring1
  change (occurrences.map (capMeshOverlapDifference tagged observation)).sum = _
  rw [split, indices_weighted_observation, meshGridCapWeighted_sum]

/-- The ordered local cap payments bound the difference of the retained totals.

The two selection implications are the geometric hypotheses of the original
local comparison, applied to each original overlap occurrence.
-/
theorem capMeshObservation_payment_bound {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (forward : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true)
    (reverse : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true) :
    let payment := ((indices observation tagged.reading.grid.productPartition).map
      (capMeshOverlapPayment tagged observation cover margin)).sum;
    -payment ≤ observation.total - tagged.reading.capTagTotal ∧
      observation.total - tagged.reading.capTagTotal ≤ payment := by
  let occurrences := indices observation tagged.reading.grid.productPartition
  have paid : ∀ values : List (Index observation tagged.reading.grid.productPartition),
      -((values.map (capMeshOverlapPayment tagged observation cover margin)).sum) ≤
          (values.map (capMeshOverlapDifference tagged observation)).sum ∧
        (values.map (capMeshOverlapDifference tagged observation)).sum ≤
          (values.map (capMeshOverlapPayment tagged observation cover margin)).sum := by
    intro values
    induction values with
    | nil =>
        change -(0 : Rational) ≤ 0 ∧ 0 ≤ 0
        have zero : -(0 : Rational) = 0 := by ring1
        rw [zero]
        exact ⟨le_rfl, le_rfl⟩
    | cons head tail ih =>
        have point := capMesh_overlap_paid tagged observation cover nonnegative fine head
          (forward head) (reverse head)
        change -(capMeshOverlapPayment tagged observation cover margin head +
            (tail.map (capMeshOverlapPayment tagged observation cover margin)).sum) ≤
            capMeshOverlapDifference tagged observation head +
              (tail.map (capMeshOverlapDifference tagged observation)).sum ∧
          capMeshOverlapDifference tagged observation head +
              (tail.map (capMeshOverlapDifference tagged observation)).sum ≤
            capMeshOverlapPayment tagged observation cover margin head +
              (tail.map (capMeshOverlapPayment tagged observation cover margin)).sum
        constructor
        · have negSum : -(capMeshOverlapPayment tagged observation cover margin head +
              (tail.map (capMeshOverlapPayment tagged observation cover margin)).sum) =
              -capMeshOverlapPayment tagged observation cover margin head -
                (tail.map (capMeshOverlapPayment tagged observation cover margin)).sum := by ring1
          rw [negSum]
          exact Arithmetic.add_le_add_direct point.1 ih.1
        · exact Arithmetic.add_le_add_direct point.2 ih.2
  have actual := paid occurrences
  rw [capMeshOverlapDifference_sum] at actual
  exact actual

/-- The retained cap totals satisfy the explicit circle, chord and mesh payment bound.

The selection implications are the same per-occurrence geometric conditions as
in the local comparison. Both boundary words retain the original observation.
-/
theorem capMeshObservation_quantitative_bound {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (forward : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true)
    (reverse : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true) :
    let bound := (2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum +
        4 * ((observation.boundarySamples tagged.reading.chordCover).map Mesh.Sample.weight).sum) +
      ((4000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) +
        4 * Grid.chordArea (2 ^ depth));
    -bound ≤ observation.total - tagged.reading.capTagTotal ∧
      observation.total - tagged.reading.capTagTotal ≤ bound := by
  have paid := capMeshObservation_payment_bound tagged observation cover margin nonnegative fine forward reverse
  have bound := capMeshOverlapPayment_sum_le tagged observation cover margin nonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct bound).trans paid.1, paid.2.trans bound⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
