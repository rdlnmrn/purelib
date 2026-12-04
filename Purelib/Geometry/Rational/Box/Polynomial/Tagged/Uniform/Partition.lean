module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring
import Purelib.Data.List.Permutation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear

/-! # Original leaf occurrences of the two midpoint rectangle traversals -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Integration
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells child midpoint_eq_average)

/-- Both midpoint constructions read the original horizontal average. -/
private theorem xMidpoint_eq_partition (box : Box) :
    xMidpoint box = PreparedBoxPartitions.midpoint box.xLower box.xUpper := by
  rw [midpoint_eq_average]
  rfl

/-- Both midpoint constructions read the original vertical average. -/
private theorem yMidpoint_eq_partition (box : Box) :
    yMidpoint box = PreparedBoxPartitions.midpoint box.yLower box.yUpper := by
  rw [midpoint_eq_average]
  rfl

/-- The original vertical-then-horizontal child endpoints are the same quadrant endpoints. -/
private theorem uniform_quadrants (box : Box) :
    let x := xMidpoint box
    let y := yMidpoint box
    let hx := xMidpoint_inside box
    let hy := yMidpoint_inside box
    (box.verticalLeft x hx).horizontalLower y hy = child box false false ∧
    (box.verticalLeft x hx).horizontalUpper y hy = child box false true ∧
    (box.verticalRight x hx).horizontalLower y hy = child box true false ∧
    (box.verticalRight x hx).horizontalUpper y hy = child box true true :=
  ⟨Box.ext rfl (xMidpoint_eq_partition box) rfl (yMidpoint_eq_partition box),
    Box.ext rfl (xMidpoint_eq_partition box) (yMidpoint_eq_partition box) rfl,
    Box.ext (xMidpoint_eq_partition box) rfl rfl (yMidpoint_eq_partition box),
    Box.ext (xMidpoint_eq_partition box) rfl (yMidpoint_eq_partition box) rfl⟩

/-- The original uniform sample boxes permute to the original dyadic partition cells.

Both traversals visit the same four boxes at each level, with the two
middle quadrants exchanged. The permutation retains multiplicities
also when some or all of the box widths vanish.
-/
theorem samples_uniform_boxes_perm (box : Box) (depth : Nat) (source : Canonical → Rational) :
    List.Perm (((uniform box depth).samples source).map Sample.box) (cells depth box) := by
  induction depth generalizing box with
  | zero => exact Permutation.refl [box]
  | succ depth ih =>
    let x := xMidpoint box
    let y := yMidpoint box
    let hx := xMidpoint_inside box
    let hy := yMidpoint_inside box
    let bl := (box.verticalLeft x hx).horizontalLower y hy
    let tl := (box.verticalLeft x hx).horizontalUpper y hy
    let br := (box.verticalRight x hx).horizontalLower y hy
    let tr := (box.verticalRight x hx).horizontalUpper y hy
    change List.Perm
      (((uniform bl depth).samples source ++ (uniform tl depth).samples source ++
        ((uniform br depth).samples source ++ (uniform tr depth).samples source)).map Sample.box)
      (cells (depth + 1) box)
    simp only [Map.map_append]
    have combine {first first' last last' : List Box}
        (left : List.Perm first first') (right : List.Perm last last') :
        List.Perm (first ++ last) (first' ++ last') :=
      (Permutation.append_right last left).trans (Permutation.append_left first' right)
    have readback : List.Perm
        ((((uniform bl depth).samples source).map Sample.box ++
          ((uniform tl depth).samples source).map Sample.box) ++
          (((uniform br depth).samples source).map Sample.box ++
            ((uniform tr depth).samples source).map Sample.box))
        ((cells depth bl ++ cells depth tl) ++ (cells depth br ++ cells depth tr)) :=
      combine (combine (ih bl) (ih tl)) (combine (ih br) (ih tr))
    refine readback.trans ?_
    have ⟨blEq, tlEq, brEq, trEq⟩ := uniform_quadrants box
    change bl = child box false false at blEq
    change tl = child box false true at tlEq
    change br = child box true false at brEq
    change tr = child box true true at trEq
    rw [blEq, tlEq, brEq, trEq, cells]
    simpa only [Append.append_assoc] using Permutation.append_left (cells depth (child box false false))
      (Permutation.append_swap (cells depth (child box false true)) (cells depth (child box true false))
        (cells depth (child box true true)))

/-- The boxes read from the retained observation have the same dyadic permutation.

This law uses the observation's original ordered sample list. It certifies
the list's geometry for clients that keep those original occurrence keys.
-/
theorem Observation.uniform_boxes_perm {box : Box} {depth : Nat} {source : Canonical → Rational}
    (observation : Observation (uniform box depth) source) :
    List.Perm (observation.samples.map Sample.box) (cells depth box) := by
  rw [observation.samples_eq]
  exact samples_uniform_boxes_perm box depth source

/-- Sum the original lower-anchor samples in horizontal-column order. -/
@[expose] def productReading (horizontal vertical : List Partition.Interval)
    (source : Canonical → Rational) : Rational :=
  (horizontal.map (fun x =>
    (vertical.map (fun y => source ⟨x.start, y.start⟩ * (x.signedLength * y.signedLength))).sum)).sum

/-- Each original horizontal weight multiplies its own signed vertical reading. -/
theorem productReading_eq_columns (horizontal vertical : List Partition.Interval) (source : Canonical → Rational) :
    productReading horizontal vertical source = (horizontal.map fun x => x.signedLength *
      (vertical.map fun y => y.signedLength * source ⟨x.start, y.start⟩).sum).sum := by
  apply Rat.Linear.sum_congr
  intro x _
  let value (y : Partition.Interval) := y.signedLength * source ⟨x.start, y.start⟩
  calc
    _ = (vertical.map (fun y => value y * x.signedLength)).sum := by
      apply Rat.Linear.sum_congr
      intro y _
      change _ = (y.signedLength * source ⟨x.start, y.start⟩) * x.signedLength
      ring1
    _ = (vertical.map value).sum * x.signedLength := Rat.Linear.sum_mul_right value _ _
    _ = _ := Fraction.Field.mul_comm _ _

/-- Splitting the list of horizontal intervals adds the two retained column words. -/
private theorem productReading_append_horizontal (left right vertical : List Partition.Interval)
    (source : Canonical → Rational) :
    productReading (left ++ right) vertical source =
      productReading left vertical source + productReading right vertical source := by
  unfold productReading
  rw [Map.map_append]
  exact Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc _ _

/-- Splitting the list of vertical intervals adds the readings of the two retained rows in every column. -/
private theorem productReading_append_vertical (horizontal lower upper : List Partition.Interval)
    (source : Canonical → Rational) :
    productReading horizontal (lower ++ upper) source =
      productReading horizontal lower source + productReading horizontal upper source := by
  induction horizontal with
  | nil =>
      change (0 : Rational) = 0 + 0
      exact (Fraction.Field.zero_add _).symm
  | cons first remaining ih =>
      let value (y : Partition.Interval) :=
        source ⟨first.start, y.start⟩ * (first.signedLength * y.signedLength)
      change ((lower ++ upper).map value).sum + productReading remaining (lower ++ upper) source =
        (lower.map value).sum + productReading remaining lower source +
          ((upper.map value).sum + productReading remaining upper source)
      rw [Map.map_append,
        Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, ih]
      ring1

/-- Read the uniform tagged cut tree as a product of its original dyadic interval words.

At each leaf the coordinates are exactly its lower anchor, and the weight
is the product of the lengths of that leaf's two actual intervals. The
Cartesian order changes only the order of finite signed addition.
-/
theorem uniform_reading_product (box : Box) (depth : Nat) (source : Canonical → Rational) :
    (uniform box depth).reading source =
      productReading
        (Partition.Interval.dyadic ⟨box.xLower, box.xUpper, box.x_valid⟩ depth)
        (Partition.Interval.dyadic ⟨box.yLower, box.yUpper, box.y_valid⟩ depth) source := by
  induction depth generalizing box with
  | zero =>
      change source box.anchor * Box.Content.boxContent box =
        source ⟨box.xLower, box.yLower⟩ * (box.widthX * box.widthY) + 0 + 0
      change source ⟨box.xLower, box.yLower⟩ * (box.widthX * box.widthY) = _
      ring1
  | succ depth ih =>
      let x := xMidpoint box
      let y := yMidpoint box
      let hx := xMidpoint_inside box
      let hy := yMidpoint_inside box
      let left := box.verticalLeft x hx
      let right := box.verticalRight x hx
      let ll := left.horizontalLower y hy
      let lu := left.horizontalUpper y hy
      let rl := right.horizontalLower y hy
      let ru := right.horizontalUpper y hy
      let across := (⟨box.xLower, box.xUpper, box.x_valid⟩ : Interval.Bounds)
      let upright := (⟨box.yLower, box.yUpper, box.y_valid⟩ : Interval.Bounds)
      change (uniform ll depth).reading source + (uniform lu depth).reading source +
        ((uniform rl depth).reading source + (uniform ru depth).reading source) =
        productReading (Partition.Interval.dyadic across (depth + 1))
          (Partition.Interval.dyadic upright (depth + 1)) source
      rw [Partition.Interval.dyadic_split across depth, Partition.Interval.dyadic_split upright depth,
        productReading_append_horizontal, productReading_append_vertical, productReading_append_vertical,
        ih ll, ih lu, ih rl, ih ru]
      rfl

/-- Read the cached total on the two original dyadic interval words. -/
theorem Observation.uniform_total_product {box : Box} {depth : Nat} {source : Canonical → Rational}
    (observation : Observation (uniform box depth) source) :
    observation.total =
      productReading
        (Partition.Interval.dyadic ⟨box.xLower, box.xUpper, box.x_valid⟩ depth)
        (Partition.Interval.dyadic ⟨box.yLower, box.yUpper, box.y_valid⟩ depth) source :=
  observation.total_reading.trans (uniform_reading_product box depth source)

/-- An interval reading adds the values at its same original tags. -/
private theorem taggedReading_add (cells : List Partition.Interval) (first last : Rational → Rational) :
    Partition.Interval.taggedReading cells (fun time => first time + last time) =
      Partition.Interval.taggedReading cells first + Partition.Interval.taggedReading cells last := by
  unfold Partition.Interval.taggedReading
  rw [← Rat.Linear.sum_add]
  apply Rat.Linear.sum_congr
  intro cell _
  ring1

/-- Interchange original rectangular and interval tagged readings.

The rectangular mesh and auxiliary interval both retain their original
tags, weights, and source values. The two folds differ only in order.
-/
theorem reading_taggedReading_swap {box : Box} (mesh : Mesh box) (intervals : List Partition.Interval)
    (source : Rational → Canonical → Rational) :
    mesh.reading (fun tag => Partition.Interval.taggedReading intervals (fun time => source time tag)) =
      Partition.Interval.taggedReading intervals (fun time => mesh.reading (source time)) := by
  induction mesh with
  | @leaf box tag =>
    change Tagged.reading tag
      (fun point => Partition.Interval.taggedReading intervals (fun time => source time point)) =
        Partition.Interval.taggedReading intervals (fun time => Tagged.reading tag (source time))
    unfold Tagged.reading Partition.Interval.taggedReading
    let value := fun cell : Partition.Interval => cell.signedLength * source cell.start tag.point
    change (intervals.map value).sum * Box.Content.boxContent box = _
    rw [← Rat.Linear.sum_mul_right]
    apply Rat.Linear.sum_congr
    intro cell _
    unfold value
    ring1
  | @vertical box cut inside first last firstIH lastIH =>
    change first.reading _ + last.reading _ = Partition.Interval.taggedReading intervals
      (fun time => first.reading (source time) + last.reading (source time))
    rw [taggedReading_add, firstIH, lastIH]
  | @horizontal box cut inside first last firstIH lastIH =>
    change first.reading _ + last.reading _ = Partition.Interval.taggedReading intervals
      (fun time => first.reading (source time) + last.reading (source time))
    rw [taggedReading_add, firstIH, lastIH]

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
