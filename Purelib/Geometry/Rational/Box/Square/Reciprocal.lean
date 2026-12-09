module

public import Purelib.Geometry.Rational.Box.Square.Collar
public import Purelib.Geometry.Rational.Box.Square.Cap
public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Geometry.Rational.Affine.ReciprocalRadial
public import Purelib.Topology.Surface.Boundary.BoundaryCaps
public import Purelib.Data.Gaussian.Scale
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Square
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.List.Search
import Purelib.Data.List.Map
import Purelib.Data.Rat.List.Maximum.Attainment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Reciprocal radial coordinates of original square-cap occurrences

The displayed square sides keep their original order. A finite maximum
selector returns the same side occurrence, while two rational clocks
recover the original reciprocal radial map on its opposite fan triangle.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing

/-- Read the signed outward coordinate at one original square-side position. -/
@[expose] def sideWeight (point : Canonical) (side : Fin 4) : Rational :=
  ([-point.im, point.re, point.im, -point.re] : List Rational)[side.val]'side.isLt

/-- The four original signed coordinates are bounded by the same retained scalar. -/
@[expose] def Bounds (point : Canonical) (maximum : Rational) : Prop :=
  -point.im ≤ maximum ∧ point.re ≤ maximum ∧ point.im ≤ maximum ∧ -point.re ≤ maximum

/-- Choose the first original side occurrence with greatest signed outward coordinate.

The signed table lists the bottom, right, top and left coordinates in that
order. Finite maximum existence supplies the predicate for the original
bounded selector. Its returned occurrence, scalar reading and four bounds
stay together, so corner ties retain the first original occurrence.
-/
private def selectSide (point : Canonical) :
    (side : Fin 4) × {maximum : Rational // maximum = sideWeight point side ∧ Bounds point maximum} := by
  letI : DecidablePred (Bounds point) := fun maximum => by unfold Bounds; infer_instance
  let values : List Rational := [-point.im, point.re, point.im, -point.re]
  have present : ∃ value ∈ values, Bounds point value := by
    obtain ⟨selected, member, maximal⟩ := Maximum.exists_maximizer (fun value : Rational => value)
      values (by intro empty; change [-point.im, point.re, point.im, -point.re] = [] at empty; cases empty)
    exact ⟨selected, member, maximal _ (.head _), maximal _ (.tail _ (.head _)),
      maximal _ (.tail _ (.tail _ (.head _))), maximal _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  let selected := Search.selectIndex (Bounds point) values present
  let side : Fin 4 := ⟨selected.val.val, selected.val.isLt⟩
  let maximum := values[selected.val.val]'selected.val.isLt
  exact ⟨side, maximum, rfl, selected.property⟩

/-- A selected greatest signed coordinate is at least the radius outside the open square.

If all four signed coordinates were below the radius, their corresponding
upper and lower coordinate bounds would place the point in the open square.
The supplied exclusion therefore pays the same selected maximum.
-/
private theorem radius_le_maximum {radius : Rational} (positive : 0 < radius)
    {point : Canonical} (outside : ¬ (Box.symmetric radius positive.le).StrictContains point)
    {maximum : Rational} (bounded : Bounds point maximum) : radius ≤ maximum := by
  by_cases direct : radius ≤ maximum
  · exact direct
  have smaller : maximum < radius := Arithmetic.lt_of_not_ge_direct direct
  have realUpper : point.re < radius := bounded.2.1.trans_lt smaller
  have imaginaryUpper : point.im < radius := bounded.2.2.1.trans_lt smaller
  have realLower : -radius < point.re :=
    (Arithmetic.neg_lt_neg_direct (bounded.2.2.2.trans_lt smaller)).trans_eq (by ring1)
  have imaginaryLower : -radius < point.im :=
    (Arithmetic.neg_lt_neg_direct (bounded.1.trans_lt smaller)).trans_eq (by ring1)
  exact (outside ⟨realLower, realUpper, imaginaryLower, imaginaryUpper⟩).elim

/-- Scaling by the retained radius-to-maximum quotient enters the same original square.

Both radii are positive, and the four signed bounds control each coordinate
after multiplication by their positive quotient. Its product with the
retained maximum is exactly the original square radius.
-/
private theorem scaled_inside {radius maximum : Rational} (radiusPositive : 0 < radius)
    (maximumPositive : 0 < maximum) {point : Canonical} (bounded : Bounds point maximum) :
    (Box.symmetric radius radiusPositive.le).Contains (Gaussian.Scale.scale (radius / maximum) point) := by
  let radial := radius / maximum
  have radialNonnegative : 0 ≤ radial := (Field.div_pos_direct radiusPositive maximumPositive).le
  have product : radial * maximum = radius :=
    Fraction.Field.div_mul_cancel_of_ne _ _ maximumPositive.ne'
  have realLower : -maximum ≤ point.re :=
    (Arithmetic.neg_le_neg_direct bounded.2.2.2).trans_eq (by ring1)
  have imaginaryLower : -maximum ≤ point.im :=
    (Arithmetic.neg_le_neg_direct bounded.1).trans_eq (by ring1)
  have negativeProduct : radial * -maximum = -radius :=
    (by ring1 : radial * -maximum = -(radial * maximum)).trans (congrArg Neg.neg product)
  change -radius ≤ radial * point.re ∧ radial * point.re ≤ radius ∧
    -radius ≤ radial * point.im ∧ radial * point.im ≤ radius
  exact ⟨negativeProduct.symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct realLower radialNonnegative),
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded.2.1 radialNonnegative).trans_eq product,
    negativeProduct.symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct imaginaryLower radialNonnegative),
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded.2.2.1 radialNonnegative).trans_eq product⟩

/-- The selected original side fixes its same lower or upper boundary coordinate. -/
private def OnSide (radius : Rational) (point : Canonical) (side : Fin 4) : Prop :=
  if side.val = 0 then point.im = -radius
  else if side.val = 1 then point.re = radius
  else if side.val = 2 then point.im = radius
  else point.re = -radius

/-- The same selected signed maximum scales onto its original square side.

The selected occurrence identifies which signed coordinate equals the
retained maximum. Cancelling that positive maximum fixes the corresponding
boundary coordinate, with the original bottom, right, top or left sign.
-/
private theorem scaled_onSide {radius maximum : Rational} (maximumPositive : 0 < maximum)
    (point : Canonical) (side : Fin 4) (selected : maximum = sideWeight point side) :
    OnSide radius (Gaussian.Scale.scale (radius / maximum) point) side := by
  let radial := radius / maximum
  have product : radial * maximum = radius :=
    Fraction.Field.div_mul_cancel_of_ne _ _ maximumPositive.ne'
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    subst side
    have reading : radial * -point.im = radius :=
      (congrArg (fun value => radial * value) selected).symm.trans product
    change radial * point.im = -radius
    exact (by ring1 : radial * point.im = -(radial * -point.im)).trans (congrArg Neg.neg reading)
  by_cases second : side.val = 1
  · have same : side = 1 := Fin.ext second
    subst side
    exact (congrArg (fun value => radial * value) selected).symm.trans product
  by_cases third : side.val = 2
  · have same : side = 2 := Fin.ext third
    subst side
    exact (congrArg (fun value => radial * value) selected).symm.trans product
  have same : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  subst side
  have reading : radial * -point.re = radius :=
    (congrArg (fun value => radial * value) selected).symm.trans product
  change radial * point.re = -radius
  exact (by ring1 : radial * point.re = -(radial * -point.re)).trans (congrArg Neg.neg reading)

/-- Normalize one original coordinate of a positive symmetric interval. -/
private def coordinateClock (radius coordinate : Rational) : Rational :=
  (coordinate - -radius) / (radius - -radius)

/-- The original positive symmetric interval gives a unit normalized coordinate. -/
private theorem coordinateClock_unit {radius coordinate : Rational} (positive : 0 < radius)
    (inside : -radius ≤ coordinate ∧ coordinate ≤ radius) :
    0 ≤ coordinateClock radius coordinate ∧ coordinateClock radius coordinate ≤ 1 := by
  have gap : 0 < radius - -radius :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) positive).trans_eq (by ring1)
  exact Field.fraction_inside (Arithmetic.lt_of_sub_pos_direct gap) inside

/-- Reading the same normalized coordinate reconstructs its original interval point. -/
private theorem coordinateClock_read {radius : Rational} (positive : 0 < radius) (coordinate : Rational) :
    -radius + coordinateClock radius coordinate * (radius - -radius) = coordinate := by
  have gap : 0 < radius - -radius :=
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) positive).trans_eq (by ring1)
  have product := Fraction.Field.div_mul_cancel_of_ne (coordinate - -radius) (radius - -radius) gap.ne'
  exact (congrArg (fun value => -radius + value) product).trans (by ring1)

/-- Reverse both endpoints of the same symmetric coordinate interval. -/
private theorem negative_inside {radius coordinate : Rational}
    (inside : -radius ≤ coordinate ∧ coordinate ≤ radius) :
    -radius ≤ -coordinate ∧ -coordinate ≤ radius :=
  ⟨Arithmetic.neg_le_neg_direct inside.2,
    (Arithmetic.neg_le_neg_direct inside.1).trans_eq (by ring1)⟩

/-- Read the original forward side clock from the same selected square-boundary point. -/
private def edgeClock (radius : Rational) (point : Canonical) (side : Fin 4) : Rational :=
  if side.val = 0 then coordinateClock radius point.re
  else if side.val = 1 then coordinateClock radius point.im
  else if side.val = 2 then coordinateClock radius (-point.re)
  else coordinateClock radius (-point.im)

/-- The selected original side clock retains its unit interval. -/
private theorem edgeClock_unit {radius : Rational} (positive : 0 < radius)
    (point : Canonical) (side : Fin 4) (inside : (Box.symmetric radius positive.le).Contains point) :
    0 ≤ edgeClock radius point side ∧ edgeClock radius point side ≤ 1 := by
  unfold edgeClock
  split
  · exact coordinateClock_unit positive ⟨inside.1, inside.2.1⟩
  · split
    · exact coordinateClock_unit positive ⟨inside.2.2.1, inside.2.2.2⟩
    · split
      · exact coordinateClock_unit positive (negative_inside ⟨inside.1, inside.2.1⟩)
      · exact coordinateClock_unit positive (negative_inside ⟨inside.2.2.1, inside.2.2.2⟩)

/-- The four original side occurrences retain their exact two scalar coordinate readings.

Each side keeps the affine point between its original ordered corners.
The fixed coordinate and the varying interval coordinate are read separately
before any reciprocal or radial scaling is applied.
-/
private theorem edgePoint_coordinates (radius : Rational) (side : Fin 4) (time : Rational) :
    (edgePoint radius side time).re =
        (if side.val = 0 then -radius + time * (radius - -radius)
        else if side.val = 1 then radius
        else if side.val = 2 then radius + time * (-radius - radius) else -radius) ∧
      (edgePoint radius side time).im =
        (if side.val = 0 then -radius
        else if side.val = 1 then -radius + time * (radius - -radius)
        else if side.val = 2 then radius else radius + time * (-radius - radius)) := by
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    subst side
    change (Affine.line ⟨-radius, -radius⟩ (⟨radius, -radius⟩ - ⟨-radius, -radius⟩) time).re =
        -radius + time * (radius - -radius) ∧
      (Affine.line ⟨-radius, -radius⟩ (⟨radius, -radius⟩ - ⟨-radius, -radius⟩) time).im = -radius
    constructor <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  by_cases second : side.val = 1
  · have same : side = 1 := Fin.ext second
    subst side
    change (Affine.line ⟨radius, -radius⟩ (⟨radius, radius⟩ - ⟨radius, -radius⟩) time).re = radius ∧
      (Affine.line ⟨radius, -radius⟩ (⟨radius, radius⟩ - ⟨radius, -radius⟩) time).im =
        -radius + time * (radius - -radius)
    constructor <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  by_cases third : side.val = 2
  · have same : side = 2 := Fin.ext third
    subst side
    change (Affine.line ⟨radius, radius⟩ (⟨-radius, radius⟩ - ⟨radius, radius⟩) time).re =
        radius + time * (-radius - radius) ∧
      (Affine.line ⟨radius, radius⟩ (⟨-radius, radius⟩ - ⟨radius, radius⟩) time).im = radius
    constructor <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  have same : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  subst side
  change (Affine.line ⟨-radius, radius⟩ (⟨-radius, -radius⟩ - ⟨-radius, radius⟩) time).re = -radius ∧
    (Affine.line ⟨-radius, radius⟩ (⟨-radius, -radius⟩ - ⟨-radius, radius⟩) time).im =
      radius + time * (-radius - radius)
  constructor <;>
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- The selected side and its normalized clock recover the same original boundary point.

The fixed coordinate is supplied by the original side condition. The other
coordinate follows the normalized interval clock, with reversed signs on
the top and left sides to preserve the original boundary orientation.
-/
private theorem edgeClock_read {radius : Rational} (positive : 0 < radius)
    (point : Canonical) (side : Fin 4) (onSide : OnSide radius point side) :
    edgePoint radius side (edgeClock radius point side) = point := by
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    subst side
    apply Gaussian.Basic.ext
    · exact (edgePoint_coordinates radius 0 _).1.trans (coordinateClock_read positive point.re)
    · exact (edgePoint_coordinates radius 0 _).2.trans onSide.symm
  by_cases second : side.val = 1
  · have same : side = 1 := Fin.ext second
    subst side
    apply Gaussian.Basic.ext
    · exact (edgePoint_coordinates radius 1 _).1.trans onSide.symm
    · exact (edgePoint_coordinates radius 1 _).2.trans (coordinateClock_read positive point.im)
  by_cases third : side.val = 2
  · have same : side = 2 := Fin.ext third
    subst side
    apply Gaussian.Basic.ext
    · apply (edgePoint_coordinates radius 2 _).1.trans
      change radius + coordinateClock radius (-point.re) * (-radius - radius) = point.re
      calc
        _ = -(-radius + coordinateClock radius (-point.re) * (radius - -radius)) := by ring1
        _ = - -point.re := congrArg Neg.neg (coordinateClock_read positive (-point.re))
        _ = point.re := by ring1
    · exact (edgePoint_coordinates radius 2 _).2.trans onSide.symm
  have same : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  subst side
  apply Gaussian.Basic.ext
  · exact (edgePoint_coordinates radius 3 _).1.trans onSide.symm
  · apply (edgePoint_coordinates radius 3 _).2.trans
    change radius + coordinateClock radius (-point.im) * (-radius - radius) = point.im
    calc
      _ = -(-radius + coordinateClock radius (-point.im) * (radius - -radius)) := by ring1
      _ = - -point.im := congrArg Neg.neg (coordinateClock_read positive (-point.im))
      _ = point.im := by ring1

/-- A real scaling multiplies the original outward side coordinate by the same factor. -/
theorem sideWeight_scale (factor : Rational) (point : Canonical) (side : Fin 4) :
    sideWeight (Gaussian.Scale.scale factor point) side = factor * sideWeight point side := by
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    subst side
    change -(Gaussian.Scale.scale factor point).im = factor * -point.im
    rewrite [Gaussian.Scale.scale_im]
    ring1
  by_cases second : side.val = 1
  · have same : side = 1 := Fin.ext second
    subst side
    exact Gaussian.Scale.scale_re _ _
  by_cases third : side.val = 2
  · have same : side = 2 := Fin.ext third
    subst side
    exact Gaussian.Scale.scale_im _ _
  have same : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  subst side
  change -(Gaussian.Scale.scale factor point).re = factor * -point.re
  rewrite [Gaussian.Scale.scale_re]
  ring1

/-- The two original directed square coordinates at a retained point on one side. -/
theorem edgePoint_weights (radius : Rational) (side : Fin 4) (time : Rational) :
    sideWeight (edgePoint radius side time) side = radius ∧
      sideWeight (edgePoint radius side time) (Data.Fin.Cyclic.Successor.cyclicSuccessor (by decide) side) =
        -radius + 2 * radius * time := by
  by_cases first : side.val = 0
  · have same : side = 0 := Fin.ext first
    subst side
    have fixed : (edgePoint radius 0 time).im = -radius := (edgePoint_coordinates radius 0 time).2
    have turning : (edgePoint radius 0 time).re = -radius + time * (radius - -radius) :=
      (edgePoint_coordinates radius 0 time).1
    exact ⟨(congrArg Neg.neg fixed).trans (by ring1), turning.trans (by ring1)⟩
  by_cases second : side.val = 1
  · have same : side = 1 := Fin.ext second
    subst side
    have turning : (edgePoint radius 1 time).im = -radius + time * (radius - -radius) :=
      (edgePoint_coordinates radius 1 time).2
    exact ⟨(edgePoint_coordinates radius 1 time).1, turning.trans (by ring1)⟩
  by_cases third : side.val = 2
  · have same : side = 2 := Fin.ext third
    subst side
    have turning : (edgePoint radius 2 time).re = radius + time * (-radius - radius) :=
      (edgePoint_coordinates radius 2 time).1
    exact ⟨(edgePoint_coordinates radius 2 time).2, (congrArg Neg.neg turning).trans (by ring1)⟩
  have same : side = 3 := Fin.ext (by have bound := side.isLt; omega0)
  subst side
  have fixed : (edgePoint radius 3 time).re = -radius := (edgePoint_coordinates radius 3 time).1
  have turning : (edgePoint radius 3 time).im = radius + time * (-radius - radius) :=
    (edgePoint_coordinates radius 3 time).2
  exact ⟨(congrArg Neg.neg fixed).trans (by ring1), (congrArg Neg.neg turning).trans (by ring1)⟩


/-- An exterior point retains an original side occurrence and its two paid rational clocks.

The radial clock is positive and at most one. The unit edge clock follows
the original square boundary before inversion; its exact source readback
retains the original point and the same radial scaling.
-/
@[expose] def ExteriorSelection (radius : Rational) (point : Canonical) : Type :=
  (side : Fin 4) × {times : Rational × Rational //
    0 < times.1 ∧ times.1 ≤ 1 ∧ 0 ≤ times.2 ∧ times.2 ≤ 1 ∧
      edgePoint radius side times.2 = Gaussian.Scale.scale times.1 point}

/-- The original exterior scale and side clock read its same two signed coordinates. -/
theorem ExteriorSelection.rim_weights {radius : Rational} {point : Canonical}
    (selection : ExteriorSelection radius point) :
    selection.2.val.1 * sideWeight point selection.1 = radius ∧
      selection.2.val.1 * sideWeight point (Data.Fin.Cyclic.Successor.cyclicSuccessor (by decide) selection.1) =
        -radius + 2 * radius * selection.2.val.2 := by
  have scaled := selection.2.property.2.2.2.2
  have rim := edgePoint_weights radius selection.1 selection.2.val.2
  rewrite [scaled, sideWeight_scale, sideWeight_scale] at rim
  exact rim

/-- Scaling the radius scales the same ordered corner. -/
private theorem corner_scale_radius (factor radius : Fraction.Rational) (index : Fin 4) :
    corner (factor * radius) index = Gaussian.Scale.scale factor (corner radius index) := by
  have negative : -(factor * radius) = factor * -radius := by ring1
  unfold corner
  by_cases first : index.val = 0
  · simp only [ite_eq_left first]
    exact Gaussian.Basic.ext negative negative
  · by_cases second : index.val = 1
    · simp only [ite_eq_right first, ite_eq_left second]
      exact Gaussian.Basic.ext rfl negative
    · by_cases third : index.val = 2
      · simp only [ite_eq_right first, ite_eq_right second, ite_eq_left third]
        rfl
      · simp only [ite_eq_right first, ite_eq_right second, ite_eq_right third]
        exact Gaussian.Basic.ext negative rfl

/-- Scaling the square's radius scales the same directed point at its original clock. -/
private theorem edgePoint_scale_radius (factor radius : Fraction.Rational) (side : Fin 4) (time : Fraction.Rational) :
    edgePoint (factor * radius) side time = Gaussian.Scale.scale factor (edgePoint radius side time) := by
  unfold edgePoint
  rw [corner_scale_radius factor radius (edge side).start, corner_scale_radius factor radius (edge side).finish]
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;> ring1

/-- Scaling the selected square side retains the same physical ray and ordered edge clock. -/
theorem ExteriorSelection.edgePoint_scale {radius : Rational} {point : Canonical}
    (selected : ExteriorSelection radius point) (factor : Rational) :
    edgePoint (factor * radius) selected.1 selected.2.val.2 =
      Gaussian.Scale.scale (factor * selected.2.val.1) point := by
  exact (edgePoint_scale_radius factor radius selected.1 selected.2.val.2).trans
    ((congrArg (Gaussian.Scale.scale factor) selected.2.property.2.2.2.2).trans
      (Gaussian.Scale.scale_scale _ _ _))

/-- The exterior selection's original point lies in its selected collar strip.

The same cap radius and original signed side are used. Its radial factor
is at most one, so the point is at least as far out in that normal
coordinate as the selected edge. The outer square supplies the other
coordinate bounds.
-/
theorem ExteriorSelection.collar_inside {radius : Rational} {point : Canonical}
    (selected : ExteriorSelection radius point) (collar : Collar) (same : collar.radius = radius)
    (outer : collar.outerBox.Contains point) : (collar.box selected.1).Contains point := by
  let factor := selected.2.val.1
  let time := selected.2.val.2
  have positive : 0 < radius := collar.positive.trans_eq same
  have neck : collar.neck ≤ radius := collar.neck_lt_radius.le.trans_eq same
  have lower {coordinate : Rational} (read : radius = factor * coordinate) : radius ≤ coordinate := by
    have product : 0 < factor * coordinate := positive.trans_eq read
    have coordinatePositive := Arithmetic.pos_of_mul_pos_right_direct product selected.2.property.1.le
    exact read.trans_le ((Arithmetic.mul_le_mul_of_nonneg_right_direct
      selected.2.property.2.1 coordinatePositive.le).trans_eq (Fraction.Field.one_mul coordinate))
  have coordinates := edgePoint_coordinates radius selected.1 time
  have realRead : (edgePoint radius selected.1 time).re = factor * point.re :=
    congrArg Canonical.re selected.2.property.2.2.2.2
  have imaginaryRead : (edgePoint radius selected.1 time).im = factor * point.im :=
    congrArg Canonical.im selected.2.property.2.2.2.2
  have negative {coordinate : Rational} (read : -radius = factor * coordinate) : coordinate ≤ -collar.neck := by
    have signed : radius = factor * -coordinate := by
      calc
        _ = - -radius := by ring1
        _ = -(factor * coordinate) := congrArg Neg.neg read
        _ = _ := by ring1
    exact (show coordinate = - -coordinate by ring1).trans_le
      (Arithmetic.neg_le_neg_direct (neck.trans (lower signed)))
  by_cases bottom : selected.1.val = 0
  · rewrite [Collar.box, ite_eq_left bottom]
    have read : -radius = factor * point.im :=
      (coordinates.2.trans (ite_eq_left bottom)).symm.trans imaginaryRead
    exact ⟨outer.1, outer.2.1, outer.2.2.1, negative read⟩
  by_cases right : selected.1.val = 1
  · rewrite [Collar.box, ite_eq_right bottom, ite_eq_left right]
    have read : radius = factor * point.re := by
      have normal := coordinates.1
      rewrite [ite_eq_right bottom, ite_eq_left right] at normal
      exact normal.symm.trans realRead
    exact ⟨neck.trans (lower read), outer.2.1, outer.2.2.1, outer.2.2.2⟩
  by_cases top : selected.1.val = 2
  · rewrite [Collar.box, ite_eq_right bottom, ite_eq_right right, ite_eq_left top]
    have read : radius = factor * point.im := by
      have normal := coordinates.2
      rewrite [ite_eq_right bottom, ite_eq_right right, ite_eq_left top] at normal
      exact normal.symm.trans imaginaryRead
    exact ⟨outer.1, outer.2.1, neck.trans (lower read), outer.2.2.2⟩
  · rewrite [Collar.box, ite_eq_right bottom, ite_eq_right right, ite_eq_right top]
    have read : -radius = factor * point.re := by
      have normal := coordinates.1
      rewrite [ite_eq_right bottom, ite_eq_right right, ite_eq_right top] at normal
      exact normal.symm.trans realRead
    exact ⟨outer.1, negative read, outer.2.2.1, outer.2.2.2⟩

/-- Construct the original exterior clocks at an original side with the supplied greatest coordinate. -/
private def exteriorAtMaximum (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (outside : ¬ (Box.symmetric radius positive.le).StrictContains point)
    (choice : (side : Fin 4) × {maximum : Rational // maximum = sideWeight point side ∧ Bounds point maximum}) :
    {selected : ExteriorSelection radius point // selected.1 = choice.1} := by
  let side := choice.1
  let maximum := choice.2.val
  have large : radius ≤ maximum := radius_le_maximum positive outside choice.2.property.2
  have maximumPositive : 0 < maximum := positive.trans_le large
  let radial := radius / maximum
  have radialPositive : 0 < radial := Field.div_pos_direct positive maximumPositive
  have radialAtMostOne : radial ≤ 1 :=
    (Field.div_le_iff_pos maximumPositive).mpr (large.trans_eq (Fraction.one_mul maximum).symm)
  let source := Gaussian.Scale.scale radial point
  have inside : (Box.symmetric radius positive.le).Contains source :=
    scaled_inside positive maximumPositive choice.2.property.2
  have onSide : OnSide radius source side := scaled_onSide maximumPositive point side choice.2.property.1
  let time := edgeClock radius source side
  have unit := edgeClock_unit positive source side inside
  exact ⟨⟨side, ⟨(radial, time), radialPositive, radialAtMostOne, unit.1, unit.2,
    edgeClock_read positive source side onSide⟩⟩, rfl⟩

/-- Select actual side and radial coordinates outside the original open square.

The original finite selector tests the retained signed-coordinate table
once. Its selected maximum pays the radial quotient, and its original
side clock reconstructs the same scaled input, including corner ties.
-/
def locateExterior (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (outside : ¬ (Box.symmetric radius positive.le).StrictContains point) : ExteriorSelection radius point :=
  (exteriorAtMaximum radius positive point outside (selectSide point)).val

/-- Locate the same exterior point on a supplied original side whose signed coordinate is maximal.

At a corner tie either incident side can be kept. The same radial and
unit-clock construction recovers the physical point from that exact side.
-/
def locateExteriorOnSide (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (outside : ¬ (Box.symmetric radius positive.le).StrictContains point) (side : Fin 4)
    (dominates : Bounds point (sideWeight point side)) :
    {selected : ExteriorSelection radius point // selected.1 = side} :=
  exteriorAtMaximum radius positive point outside ⟨side, sideWeight point side, rfl, dominates⟩

/-- The original radial segment from an exterior point to its selected cap side remains outside the open square.

The supplied selection keeps its original side, edge clock and positive
radial factor. Every intermediate point is on the same ray, with scale
between the selected factor and one; the selected boundary coordinate
therefore stays at or beyond its original square side.
-/
theorem ExteriorSelection.radial_segment_outside {radius : Rational} (positive : 0 < radius)
    {point : Canonical} (selected : ExteriorSelection radius point) {time : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    ¬ (Box.symmetric radius positive.le).StrictContains
      (Affine.line point (edgePoint radius selected.1 selected.2.val.2 - point) time) := by
  let radial := selected.2.val.1
  let edge := edgePoint radius selected.1 selected.2.val.2
  let factor := (1 - time) + time * radial
  have radialPositive : 0 < radial := selected.2.property.1
  have radialLeOne : radial ≤ 1 := selected.2.property.2.1
  have radialLeFactor : radial ≤ factor := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have first : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct unit.2
    have second : 0 ≤ 1 - radial := Arithmetic.sub_nonneg_direct radialLeOne
    exact (Arithmetic.mul_nonneg_direct first second).trans_eq (by dsimp only [factor]; ring1)
  have edgeRead : edge = Gaussian.Scale.scale radial point := selected.2.property.2.2.2.2
  have pointRead : Affine.line point (edge - point) time = Gaussian.Scale.scale factor point := by
    rewrite [edgeRead]
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im,
        Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;>
      dsimp only [factor] <;> ring1
  have boundary := edgePoint_onBoundary positive.le selected.1
    ⟨selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩
  have realRead : radial * point.re = edge.re :=
    (congrArg Canonical.re edgeRead).symm
  have imaginaryRead : radial * point.im = edge.im :=
    (congrArg Canonical.im edgeRead).symm
  have outward (coordinate : Rational) (read : radial * coordinate = radius) :
      radius ≤ factor * coordinate := by
    have coordinatePositive : 0 < coordinate :=
      Arithmetic.pos_of_mul_pos_right_direct (read.symm ▸ positive) radialPositive.le
    exact read.symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct radialLeFactor coordinatePositive.le)
  intro inside
  rw [pointRead] at inside
  change -radius < factor * point.re ∧ factor * point.re < radius ∧
    -radius < factor * point.im ∧ factor * point.im < radius at inside
  rcases boundary.2 with left | right | bottom | top
  · change edge.re = -radius at left
    have read : radial * -point.re = radius :=
      (show radial * -point.re = -(radial * point.re) by ring1).trans
        ((congrArg Neg.neg (realRead.trans left)).trans (by ring1))
    have moved := outward (-point.re) read
    have reversed := Arithmetic.neg_le_neg_direct moved
    have lower : factor * point.re ≤ -radius :=
      (show factor * point.re = -(factor * -point.re) by ring1).trans_le reversed
    exact inside.1.not_ge lower
  · change edge.re = radius at right
    exact inside.2.1.not_ge (outward point.re (realRead.trans right))
  · change edge.im = -radius at bottom
    have read : radial * -point.im = radius :=
      (show radial * -point.im = -(radial * point.im) by ring1).trans
        ((congrArg Neg.neg (imaginaryRead.trans bottom)).trans (by ring1))
    have moved := outward (-point.im) read
    have reversed := Arithmetic.neg_le_neg_direct moved
    have lower : factor * point.im ≤ -radius :=
      (show factor * point.im = -(factor * -point.im) by ring1).trans_le reversed
    exact inside.2.2.1.not_ge lower
  · change edge.im = radius at top
    exact inside.2.2.2.not_ge (outward point.im (imaginaryRead.trans top))

/-- An original exterior point cannot be zero at a positive square radius. -/
theorem exterior_ne_zero {radius : Rational} (positive : 0 < radius) {point : Canonical}
    (outside : ¬ (Box.symmetric radius positive.le).StrictContains point) : point ≠ 0 := by
  intro zero
  have negative : -radius < 0 := (Arithmetic.neg_lt_neg_direct positive).trans_eq (by ring1)
  apply outside
  rewrite [zero]
  exact ⟨negative, positive, negative, positive⟩

/-- The exact selected reciprocal point follows the same reversed original source edge.

Positive radius and exclusion from the open square make the supplied point
and its selected boundary source nonzero. The selected side clock is
reversed once on the reversed corner edge; scalar cancellation then recovers
the inverse of the same supplied point with its original radial clock.
-/
theorem ExteriorSelection.reciprocal_read {radius : Rational} (positive : 0 < radius)
    {point : Canonical} (outside : ¬ (Box.symmetric radius positive.le).StrictContains point)
    (selected : ExteriorSelection radius point) :
    ReciprocalRadial.point (corner radius (edge selected.1).finish)
      (corner radius (edge selected.1).start) ⟨selected.2.val.1, 1 - selected.2.val.2⟩ = point⁻¹ := by
  let side := selected.1
  let radial := selected.2.val.1
  let time := selected.2.val.2
  let source := edgePoint radius side time
  have sourceRead : source = Gaussian.Scale.scale radial point := selected.2.property.2.2.2.2
  have pointNonzero := exterior_ne_zero positive outside
  have boundary := edgePoint_onBoundary positive.le side
    ⟨selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩
  have sourceNonzero : source ≠ 0 := by
    intro zero
    have lower := (Symmetric.Norm.symmetric_boundary_norm_bounds positive.le boundary).1
    have normZero : Gaussian.Norm.Basic.normSq source = 0 :=
      (congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero
    exact (Arithmetic.pow_pos_direct positive 2).2 (lower.trans_eq normZero)
  have reverseSource :
      ReciprocalRadial.source (corner radius (edge side).finish)
        (corner radius (edge side).start) (1 - time) = source :=
    (ReciprocalRadial.source_eq_line _ _ _).trans (Affine.Segment.line_reverse _ _ time)
  change Gaussian.Scale.scale radial
    (ReciprocalRadial.source _ _ (1 - time))⁻¹ = point⁻¹
  rewrite [reverseSource]
  apply Gaussian.Field.mul_right_cancel_of_ne pointNonzero
  calc
    Gaussian.Scale.scale radial source⁻¹ * point = source⁻¹ * Gaussian.Scale.scale radial point :=
      (Gaussian.Scale.scale_mul_product radial source⁻¹ point).symm.trans
        (Gaussian.Scale.mul_scale source⁻¹ point radial).symm
    _ = source⁻¹ * source := congrArg (fun value => source⁻¹ * value) sourceRead.symm
    _ = 1 := Gaussian.Basic.Canonical.inv_mul_cancel source sourceNonzero
    _ = point⁻¹ * point := (Gaussian.Basic.Canonical.inv_mul_cancel point pointNonzero).symm

/-- A saved opposite fan retains the original side, its actual face occurrence and both clocks.

The triangle readback uses the supplied saved face list. Its second and
third vertices retain the original finish and start labels, so its true
radial program follows the same source edge at the reversed clock.
-/
@[expose] def FanSelection {count : Nat} (_radius : Rational) (point : Canonical)
    (labels : Fin 4 → Fin count) (apex : Fin count) (fan : List (Stokes.OrientedTriangle count))
    (sourceCoordinates : Fin count → Canonical) : Type :=
  (position : Fin fan.length) × (side : Fin 4) × {times : Rational × Rational //
    position.val = side.val ∧ 0 < times.1 ∧ times.1 ≤ 1 ∧ 0 ≤ times.2 ∧ times.2 ≤ 1 ∧
      fan[position.val]'position.isLt = ⟨apex, labels (edge side).finish, labels (edge side).start⟩ ∧
      ReciprocalRadial.point (sourceCoordinates (fan[position.val]'position.isLt).second)
        (sourceCoordinates (fan[position.val]'position.isLt).third) ⟨times.1, 1 - times.2⟩ = point⁻¹}

/-- Select one actual saved fan face without rebuilding its original word or triangles.

The two defining cache equalities transport the same selected bounded
position through the original map and fan lengths. The original finite
list readback identifies that exact face occurrence, including repeated
labels; no value-to-index search or occurrence deletion is performed.
-/
def locateFan {count : Nat} (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (outside : ¬ (Box.symmetric radius positive.le).StrictContains point)
    (labels : Fin 4 → Fin count) (apex : Fin count)
    (word : List (Stokes.OrientedEdge count))
    (word_eq : word = cap.boundary.map (VertexSewing.OrientedEdge.map labels))
    (fan : List (Stokes.OrientedTriangle count)) (fan_eq : fan = BoundaryCaps.fan apex word)
    (sourceCoordinates : Fin count → Canonical)
    (source_read : ∀ index, sourceCoordinates (labels index) = corner radius index) :
    FanSelection radius point labels apex fan sourceCoordinates := by
  let selected := locateExterior radius positive point outside
  let side := selected.1
  have wordLength : word.length = 4 := by
    exact (congrArg List.length word_eq).trans
      ((Map.length_map _ _).trans ((congrArg List.length cap_boundary).trans rfl))
  have fanLength : fan.length = 4 :=
    (congrArg List.length fan_eq).trans ((BoundaryCaps.fan_length apex word).trans wordLength)
  let position : Fin fan.length := ⟨side.val, fanLength.symm ▸ side.isLt⟩
  have wordBound : side.val < word.length := wordLength.symm ▸ side.isLt
  have wordRead : word[side.val]'wordBound = VertexSewing.OrientedEdge.map labels (edge side) := by
    cases word_eq
    have boundaryBound : side.val < cap.boundary.length := side.isLt
    exact (Map.getElem_map _ cap.boundary side.val boundaryBound wordBound).trans
      (congrArg (VertexSewing.OrientedEdge.map labels) (show cap.boundary[side.val]'boundaryBound = edge side from rfl))
  have triangleRead : fan[position.val]'position.isLt =
      ⟨apex, labels (edge side).finish, labels (edge side).start⟩ := by
    have read : fan[position.val]'position.isLt =
        ⟨apex, (word[side.val]'wordBound).finish, (word[side.val]'wordBound).start⟩ := by
      cases fan_eq
      have mappedBound : side.val <
          (word.map (fun edge => (⟨apex, edge.finish, edge.start⟩ : Stokes.OrientedTriangle count))).length :=
        (Map.length_map _ word).symm ▸ wordBound
      exact Map.getElem_map (fun edge => (⟨apex, edge.finish, edge.start⟩ : Stokes.OrientedTriangle count))
        word side.val wordBound mappedBound
    exact read.trans (congrArg (fun edge : Stokes.OrientedEdge count =>
      (⟨apex, edge.finish, edge.start⟩ : Stokes.OrientedTriangle count)) wordRead)
  refine ⟨position, side, ⟨selected.2.val, rfl, selected.2.property.1, selected.2.property.2.1,
    selected.2.property.2.2.1, selected.2.property.2.2.2.1, triangleRead, ?_⟩⟩
  have secondRead : sourceCoordinates (fan[position.val]'position.isLt).second =
      corner radius (edge side).finish :=
    (congrArg (fun triangle : Stokes.OrientedTriangle count => sourceCoordinates triangle.second)
      triangleRead).trans (source_read _)
  have thirdRead : sourceCoordinates (fan[position.val]'position.isLt).third =
      corner radius (edge side).start :=
    (congrArg (fun triangle : Stokes.OrientedTriangle count => sourceCoordinates triangle.third)
      triangleRead).trans (source_read _)
  exact (congrArg₂ (fun first last => ReciprocalRadial.point first last
    ⟨selected.2.val.1, 1 - selected.2.val.2⟩) secondRead thirdRead).trans
      (selected.reciprocal_read positive outside)

/-- The actual selected square-cap half has three nonnegative original side readings.

Closed square containment supplies the two exterior-side bounds. The
selected diagonal inequality supplies the third determinant bound for
the same lower or upper triangle, including equality on the diagonal.
-/
private theorem cap_readings {radius : Rational} (positive : 0 < radius)
    (point : Canonical) (inside : (Box.symmetric radius positive.le).Contains point) (half : Fin 2)
    (selected : if half.val = 0 then point.im ≤ point.re else point.re ≤ point.im) :
    0 ≤ Triangle.determinant (corner radius (face half).first) (corner radius (face half).second) point ∧
      0 ≤ Triangle.determinant (corner radius (face half).second) (corner radius (face half).third) point ∧
      0 ≤ Triangle.determinant (corner radius (face half).third) (corner radius (face half).first) point := by
  change -radius ≤ point.re ∧ point.re ≤ radius ∧ -radius ≤ point.im ∧ point.im ≤ radius at inside
  have twiceNonnegative : 0 ≤ 2 * radius :=
    Arithmetic.mul_nonneg_direct (by decide) positive.le
  by_cases first : half.val = 0
  · have same : half = 0 := Fin.ext first
    subst half
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ (radius - -radius) * (point.im - -radius) -
        (-radius - -radius) * (point.re - -radius)
      exact (Arithmetic.mul_nonneg_direct twiceNonnegative
        (Arithmetic.sub_nonneg_direct inside.2.2.1)).trans_eq (by ring1)
    · change 0 ≤ (radius - radius) * (point.im - -radius) -
        (radius - -radius) * (point.re - radius)
      exact (Arithmetic.mul_nonneg_direct twiceNonnegative
        (Arithmetic.sub_nonneg_direct inside.2.1)).trans_eq (by ring1)
    · change 0 ≤ (-radius - radius) * (point.im - radius) -
        (-radius - radius) * (point.re - radius)
      exact (Arithmetic.mul_nonneg_direct twiceNonnegative
        (Arithmetic.sub_nonneg_direct selected)).trans_eq (by ring1)
  have same : half = 1 := Fin.ext (by have bound := half.isLt; omega0)
  subst half
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ (radius - -radius) * (point.im - -radius) -
      (radius - -radius) * (point.re - -radius)
    exact (Arithmetic.mul_nonneg_direct twiceNonnegative
      (Arithmetic.sub_nonneg_direct selected)).trans_eq (by ring1)
  · change 0 ≤ (-radius - radius) * (point.im - radius) -
      (radius - radius) * (point.re - radius)
    exact (Arithmetic.mul_nonneg_direct twiceNonnegative
      (Arithmetic.sub_nonneg_direct inside.2.2.2)).trans_eq (by ring1)
  · change 0 ≤ (-radius - -radius) * (point.im - radius) -
      (-radius - radius) * (point.re - -radius)
    exact (Arithmetic.mul_nonneg_direct twiceNonnegative
      (Arithmetic.sub_nonneg_direct inside.1)).trans_eq (by ring1)

/-- An original square-cap face and two unit affine clocks reconstruct the same finite point. -/
@[expose] def InsideSelection (radius : Rational) (point : Canonical) : Type :=
  (half : Fin 2) × {times : Rational × Rational //
    0 ≤ times.1 ∧ times.1 ≤ 1 ∧ 0 ≤ times.2 ∧ times.2 ≤ 1 ∧
      Triangle.point (corner radius (face half).first) (corner radius (face half).second)
        (corner radius (face half).third) times.1 times.2 = point}

/-- Select one of the same two square-cap faces and its original normalized affine clocks.

The diagonal comparison chooses the original lower or upper half. The
original determinant parameters retain their own zero-weight first-vertex
case, so no exceptional vertex or additional coordinate selector is needed.
-/
def locateInside (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (inside : (Box.symmetric radius positive.le).Contains point) : InsideSelection radius point := by
  let half : Fin 2 := if point.im ≤ point.re then 0 else 1
  have selected : if half.val = 0 then point.im ≤ point.re else point.re ≤ point.im := by
    by_cases lower : point.im ≤ point.re
    · change (if (if point.im ≤ point.re then (0 : Fin 2) else 1).val = 0 then
        point.im ≤ point.re else point.re ≤ point.im)
      rewrite [ite_eq_left lower]
      exact lower
    · change (if (if point.im ≤ point.re then (0 : Fin 2) else 1).val = 0 then
        point.im ≤ point.re else point.re ≤ point.im)
      rewrite [ite_eq_right lower]
      exact (Arithmetic.lt_of_not_ge_direct lower).le
  let first := corner radius (face half).first
  let second := corner radius (face half).second
  let third := corner radius (face half).third
  let area := Triangle.determinant first second third
  let firstSide := Triangle.determinant first second point
  let lastSide := Triangle.determinant third first point
  have areaRead : area = faceArea radius half := by
    change (second.re - first.re) * (third.im - first.im) -
        (second.im - first.im) * (third.re - first.re) =
      (second.re - first.re) * (third.im - first.im) -
        (third.re - first.re) * (second.im - first.im)
    ring1
  have areaPositive : 0 < area := areaRead.symm ▸ faceArea_positive positive half
  have readings := cap_readings positive point inside half selected
  let times := Triangle.parameters area firstSide lastSide
  have spec := Triangle.parameters_spec first second third point areaPositive
    readings.1 readings.2.1 readings.2.2
  exact ⟨half, ⟨times, spec.1.1, spec.1.2, spec.2.1.1, spec.2.1.2, spec.2.2⟩⟩

/-- Every supplied rational finite point selects an actual square-cap or saved reciprocal-fan occurrence.

The same closed-square membership decision dispatches internally. The
exterior branch derives its own open-square exclusion and retains the
original side and opposite fan clocks without a caller containment premise.
-/
def locateFinite {count : Nat} (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (labels : Fin 4 → Fin count) (apex : Fin count)
    (word : List (Stokes.OrientedEdge count))
    (word_eq : word = cap.boundary.map (VertexSewing.OrientedEdge.map labels))
    (fan : List (Stokes.OrientedTriangle count)) (fan_eq : fan = BoundaryCaps.fan apex word)
    (sourceCoordinates : Fin count → Canonical)
    (source_read : ∀ index, sourceCoordinates (labels index) = corner radius index) :
    Sum (InsideSelection radius point) (FanSelection radius point labels apex fan sourceCoordinates) :=
  if inside : (Box.symmetric radius positive.le).Contains point then
    .inl (locateInside radius positive point inside)
  else .inr (locateFan radius positive point (fun strict => inside strict.contains)
    labels apex word word_eq fan fan_eq sourceCoordinates source_read)

/-- The zero radial clock selects the same shared apex through an actual saved fan occurrence.

The first retained occurrence exists because the original source word has
four entries. Both returned clocks are zero, and the original radial map
is zero for the actual second and third labels of that same face.
-/
def locateApex {count : Nat} (labels : Fin 4 → Fin count) (apex : Fin count)
    (word : List (Stokes.OrientedEdge count))
    (word_eq : word = cap.boundary.map (VertexSewing.OrientedEdge.map labels))
    (fan : List (Stokes.OrientedTriangle count)) (fan_eq : fan = BoundaryCaps.fan apex word)
    (sourceCoordinates : Fin count → Canonical) :
    (position : Fin fan.length) × {times : Rational × Rational // position.val = 0 ∧ times = (0, 0) ∧
      0 ≤ times.1 ∧ times.1 ≤ 1 ∧ 0 ≤ times.2 ∧ times.2 ≤ 1 ∧
        (fan[position.val]'position.isLt).first = apex ∧
        ReciprocalRadial.point (sourceCoordinates (fan[position.val]'position.isLt).second)
          (sourceCoordinates (fan[position.val]'position.isLt).third) ⟨times.1, times.2⟩ = 0} := by
  have wordLength : word.length = 4 := by
    exact (congrArg List.length word_eq).trans
      ((Map.length_map _ _).trans ((congrArg List.length cap_boundary).trans rfl))
  have fanLength : fan.length = 4 :=
    (congrArg List.length fan_eq).trans ((BoundaryCaps.fan_length apex word).trans wordLength)
  let position : Fin fan.length := ⟨0, fanLength.symm ▸ (by decide : 0 < 4)⟩
  have firstRead : (fan[position.val]'position.isLt).first = apex := by
    cases fan_eq
    have read := Map.getElem_map
      (fun edge => (⟨apex, edge.finish, edge.start⟩ : Stokes.OrientedTriangle count))
      word 0 (wordLength.symm ▸ (by decide : 0 < 4)) position.isLt
    exact congrArg Stokes.OrientedTriangle.first read
  refine ⟨position, ⟨(0, 0), rfl, rfl, by decide, by decide, by decide, by decide, firstRead, ?_⟩⟩
  change Gaussian.Scale.scale 0 (ReciprocalRadial.source _ _ 0)⁻¹ = 0
  apply Gaussian.Basic.ext
  · exact Fraction.Field.zero_mul_direct _
  · exact Fraction.Field.zero_mul_direct _

/-- The original closed square bounds the same point's two coordinate squares. -/
private theorem normSq_le_square {radius : Rational} (nonnegative : 0 ≤ radius) {point : Canonical}
    (inside : (Box.symmetric radius nonnegative).Contains point) :
    Gaussian.Norm.Basic.normSq point ≤ 2 * radius ^ 2 := by
  have realBound := Rat.Bounds.Square.symmetric_coordinate_sq_bound inside.1 inside.2.1
  have imaginaryBound := Rat.Bounds.Square.symmetric_coordinate_sq_bound inside.2.2.1 inside.2.2.2
  change point.re ^ 2 + point.im ^ 2 ≤ 2 * radius ^ 2
  exact (Arithmetic.add_le_add_direct realBound imaginaryBound).trans_eq (by ring1)

/-- Strict containment in the same positive square gives a strict two-square quadrance bound.

Each coordinate square is strictly below the radius squared. Negative
coordinates use their opposite interval bounds before squaring; adding
the two scalar estimates preserves strictness.
-/
private theorem normSq_lt_square {radius : Rational} (positive : 0 < radius) {point : Canonical}
    (inside : (Box.symmetric radius positive.le).StrictContains point) :
    Gaussian.Norm.Basic.normSq point < 2 * radius ^ 2 := by
  have coordinateSquare {coordinate : Rational} (lower : -radius < coordinate) (upper : coordinate < radius) :
      coordinate ^ 2 < radius ^ 2 := by
    by_cases nonnegative : 0 ≤ coordinate
    · exact Fraction.Order.Square.square_lt_square_of_nonneg_of_lt nonnegative upper
    · have negative : coordinate < 0 := Arithmetic.lt_of_not_ge_direct nonnegative
      have oppositePositive : 0 < -coordinate :=
        (by ring1 : (0 : Rational) = -0).trans_lt (Arithmetic.neg_lt_neg_direct negative)
      have oppositeUpper : -coordinate < radius :=
        (Arithmetic.neg_lt_neg_direct lower).trans_eq (by ring1)
      exact (by ring1 : coordinate ^ 2 = (-coordinate) ^ 2).trans_lt
        (Fraction.Order.Square.square_lt_square_of_nonneg_of_lt oppositePositive.le oppositeUpper)
  have realBound := coordinateSquare inside.1 inside.2.1
  have imaginaryBound := coordinateSquare inside.2.2.1 inside.2.2.2
  change point.re ^ 2 + point.im ^ 2 < 2 * radius ^ 2
  exact (Arithmetic.add_lt_add_direct realBound imaginaryBound).trans_eq (by ring1)

/-- The reciprocal radial fan has a centered square neighborhood at half the inverse source radius. -/
@[expose] def reciprocalDomainRadius (radius : Rational) : Rational := 1 / (2 * radius)

/-- The same positive source radius gives a positive reciprocal-neighborhood half-width. -/
theorem reciprocalDomainRadius_positive {radius : Rational} (positive : 0 < radius) :
    0 < reciprocalDomainRadius radius :=
  Field.div_pos_direct (by decide) (Arithmetic.mul_pos_direct (by decide) positive)

/-- A nonzero point in the reciprocal neighborhood has its inverse outside the original open square.

The closed neighborhood gives the first two-square ceiling. An inverse in
the open source square would give the strict second ceiling. Their product
is strictly below one, contradicting the original inverse quadrance identity.
-/
theorem inverse_outside_of_small {radius : Rational} (positive : 0 < radius) (point : Canonical)
    (nonzero : point ≠ 0)
    (inside : (Box.symmetric (reciprocalDomainRadius radius)
      (reciprocalDomainRadius_positive positive).le).Contains point) :
    ¬ (Box.symmetric radius positive.le).StrictContains point⁻¹ := by
  intro inverseInside
  let smallRadius := reciprocalDomainRadius radius
  have smallPositive : 0 < smallRadius := reciprocalDomainRadius_positive positive
  have pointBound : Gaussian.Norm.Basic.normSq point ≤ 2 * smallRadius ^ 2 :=
    normSq_le_square smallPositive.le inside
  have inverseBound : Gaussian.Norm.Basic.normSq point⁻¹ < 2 * radius ^ 2 :=
    normSq_lt_square positive inverseInside
  have scalePositive : 0 < 2 * smallRadius ^ 2 :=
    Arithmetic.mul_pos_direct (by decide) (Arithmetic.pow_pos_direct smallPositive 2)
  have productOne : Gaussian.Norm.Basic.normSq point * Gaussian.Norm.Basic.normSq point⁻¹ = 1 :=
    (Gaussian.Norm.Basic.normSq_mul point point⁻¹).symm.trans
      ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.Canonical.mul_inv_cancel point nonzero)).trans
        Gaussian.Norm.Basic.normSq_one)
  have cancellation : smallRadius * (2 * radius) = 1 :=
    Fraction.Field.div_mul_cancel_of_ne 1 (2 * radius)
      (Arithmetic.mul_pos_direct (by decide) positive).ne'
  have normalization : (2 * smallRadius ^ 2) * (2 * radius ^ 2) = 1 :=
    (by ring1 : (2 * smallRadius ^ 2) * (2 * radius ^ 2) = (smallRadius * (2 * radius)) ^ 2).trans
      ((congrArg (fun value : Rational => value ^ 2) cancellation).trans (by decide : (1 : Rational) ^ 2 = 1))
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct pointBound
    (Gaussian.Norm.Basic.normSq_nonneg point⁻¹)
  have second := Arithmetic.mul_lt_mul_of_pos_left_direct scalePositive inverseBound
  have impossible : (1 : Rational) < 1 := productOne.symm.trans_lt
    ((first.trans_lt second).trans_eq normalization)
  exact impossible.2 (Basic.le_refl 1)

/-- The exact original zero-apex selection view of a saved opposite fan. -/
@[expose] def ApexSelection {count : Nat} (apex : Fin count) (fan : List (Stokes.OrientedTriangle count))
    (sourceCoordinates : Fin count → Canonical) : Type :=
  (position : Fin fan.length) × {times : Rational × Rational // position.val = 0 ∧ times = (0, 0) ∧
    0 ≤ times.1 ∧ times.1 ≤ 1 ∧ 0 ≤ times.2 ∧ times.2 ≤ 1 ∧
      (fan[position.val]'position.isLt).first = apex ∧
      ReciprocalRadial.point (sourceCoordinates (fan[position.val]'position.isLt).second)
        (sourceCoordinates (fan[position.val]'position.isLt).third) ⟨times.1, times.2⟩ = 0}

/-- A reciprocal fan selection retains the original apex or nonzero exterior-selection payload.

The two existing data views keep their same physical bounded occurrences
and clocks. The only extra fields identify the supplied point as zero or
nonzero, so the nonzero inverse law reads back that same actual point.
-/
@[expose] def ReciprocalFanSelection {count : Nat} (radius : Rational) (point : Canonical)
    (labels : Fin 4 → Fin count) (apex : Fin count) (fan : List (Stokes.OrientedTriangle count))
    (sourceCoordinates : Fin count → Canonical) : Type :=
  Sum {_selected : ApexSelection apex fan sourceCoordinates // point = 0}
    {_selected : FanSelection radius point⁻¹ labels apex fan sourceCoordinates // point ≠ 0}

namespace ReciprocalFanSelection

/-- Read the original saved face occurrence from either retained fan-selection payload. -/
@[expose] def position {count : Nat} {radius : Rational} {point : Canonical}
    {labels : Fin 4 → Fin count} {apex : Fin count} {fan : List (Stokes.OrientedTriangle count)}
    {sourceCoordinates : Fin count → Canonical}
    (selected : ReciprocalFanSelection radius point labels apex fan sourceCoordinates) : Fin fan.length :=
  match selected with
  | .inl original => original.val.1
  | .inr original => original.val.1

/-- Read the same actual radial program's two clocks, reversing only the original exterior edge clock. -/
@[expose] def parameters {count : Nat} {radius : Rational} {point : Canonical}
    {labels : Fin 4 → Fin count} {apex : Fin count} {fan : List (Stokes.OrientedTriangle count)}
    {sourceCoordinates : Fin count → Canonical}
    (selected : ReciprocalFanSelection radius point labels apex fan sourceCoordinates) : Rational × Rational :=
  match selected with
  | .inl original => original.val.2.val
  | .inr original => (original.val.2.2.val.1, 1 - original.val.2.2.val.2)

/-- Retain the original selected source-side occurrence when the reciprocal input is nonzero. -/
@[expose] def sourceSide {count : Nat} {radius : Rational} {point : Canonical}
    {labels : Fin 4 → Fin count} {apex : Fin count} {fan : List (Stokes.OrientedTriangle count)}
    {sourceCoordinates : Fin count → Canonical}
    (selected : ReciprocalFanSelection radius point labels apex fan sourceCoordinates) : Option (Fin 4) :=
  match selected with
  | .inl _ => none
  | .inr original => some original.val.2.1

/-- Both returned clocks stay in the original closed unit radial parameter square. -/
theorem parameters_unit {count : Nat} {radius : Rational} {point : Canonical}
    {labels : Fin 4 → Fin count} {apex : Fin count} {fan : List (Stokes.OrientedTriangle count)}
    {sourceCoordinates : Fin count → Canonical}
    (selected : ReciprocalFanSelection radius point labels apex fan sourceCoordinates) :
    (0 ≤ selected.parameters.1 ∧ selected.parameters.1 ≤ 1) ∧
      (0 ≤ selected.parameters.2 ∧ selected.parameters.2 ≤ 1) := by
  cases selected with
  | inl original =>
      exact ⟨⟨original.val.2.property.2.2.1, original.val.2.property.2.2.2.1⟩,
        original.val.2.property.2.2.2.2.1, original.val.2.property.2.2.2.2.2.1⟩
  | inr original =>
      have lower := original.val.2.2.property.2.2.2.1
      have upper := original.val.2.2.property.2.2.2.2.1
      exact ⟨⟨original.val.2.2.property.2.1.le, original.val.2.2.property.2.2.1⟩,
        Arithmetic.sub_nonneg_direct upper,
        (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)⟩

/-- The same selected original radial program recovers the supplied reciprocal-coordinate point. -/
theorem point_read {count : Nat} {radius : Rational} {point : Canonical}
    {labels : Fin 4 → Fin count} {apex : Fin count} {fan : List (Stokes.OrientedTriangle count)}
    {sourceCoordinates : Fin count → Canonical}
    (selected : ReciprocalFanSelection radius point labels apex fan sourceCoordinates) :
    ReciprocalRadial.point
      (sourceCoordinates (fan[selected.position.val]'selected.position.isLt).second)
      (sourceCoordinates (fan[selected.position.val]'selected.position.isLt).third)
      ⟨selected.parameters.1, selected.parameters.2⟩ = point := by
  cases selected with
  | inl original =>
      exact original.val.2.property.2.2.2.2.2.2.2.trans original.property.symm
  | inr original =>
      exact original.val.2.2.property.2.2.2.2.2.2.trans
        (Gaussian.Basic.Canonical.inv_inv_nonzero point original.property)

end ReciprocalFanSelection

/-- A total reciprocal-coordinate selection retains an original affine-cap or reciprocal-fan payload.

The affine branch retains strict containment in the original source square.
The other branch retains exactly the original apex or exterior occurrence;
no replacement face bank, chart owner or correspondence evidence is added.
-/
@[expose] def ReciprocalSelection {count : Nat} (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (labels : Fin 4 → Fin count) (apex : Fin count) (fan : List (Stokes.OrientedTriangle count))
    (sourceCoordinates : Fin count → Canonical) : Type :=
  Sum {_selected : InsideSelection radius point⁻¹ //
      point ≠ 0 ∧ (Box.symmetric radius positive.le).StrictContains point⁻¹}
    (ReciprocalFanSelection radius point labels apex fan sourceCoordinates)

/-- Select an original cap or saved fan occurrence at every rational reciprocal-coordinate input.

The zero branch keeps the original apex selection. The nonzero branch
decides strict containment of the same original reciprocal and selects its
original cap half or saved fan occurrence internally, including boundary ties.
-/
def locateReciprocal {count : Nat} (radius : Rational) (positive : 0 < radius) (point : Canonical)
    (labels : Fin 4 → Fin count) (apex : Fin count)
    (word : List (Stokes.OrientedEdge count))
    (word_eq : word = cap.boundary.map (VertexSewing.OrientedEdge.map labels))
    (fan : List (Stokes.OrientedTriangle count)) (fan_eq : fan = BoundaryCaps.fan apex word)
    (sourceCoordinates : Fin count → Canonical)
    (source_read : ∀ index, sourceCoordinates (labels index) = corner radius index) :
    ReciprocalSelection radius positive point labels apex fan sourceCoordinates := by
  by_cases zero : point = 0
  · let selected : ApexSelection apex fan sourceCoordinates :=
      locateApex labels apex word word_eq fan fan_eq sourceCoordinates
    exact .inr (.inl ⟨selected, zero⟩)
  let inverse := point⁻¹
  letI : Decidable ((Box.symmetric radius positive.le).StrictContains inverse) := by
    unfold Box.StrictContains
    infer_instance
  by_cases inside : (Box.symmetric radius positive.le).StrictContains inverse
  · exact .inl ⟨locateInside radius positive inverse inside.contains, zero, inside⟩
  · exact .inr (.inr ⟨locateFan radius positive inverse inside
      labels apex word word_eq fan fan_eq sourceCoordinates source_read, zero⟩)

/-- Restrict one already selected value to the same paid reciprocal neighborhood without another search.

The supplied small-square bound excludes the finite branch for a nonzero
input. The original apex or exterior payload is returned directly, retaining
the previously selected occurrence and clocks.
-/
def ReciprocalSelection.restrictSmall {count : Nat} {radius : Rational} (positive : 0 < radius) {point : Canonical}
    {labels : Fin 4 → Fin count} {apex : Fin count} {fan : List (Stokes.OrientedTriangle count)}
    {sourceCoordinates : Fin count → Canonical}
    (selected : ReciprocalSelection radius positive point labels apex fan sourceCoordinates)
    (inside : (Box.symmetric (reciprocalDomainRadius radius)
      (reciprocalDomainRadius_positive positive).le).Contains point) :
    ReciprocalFanSelection radius point labels apex fan sourceCoordinates := by
  cases selected with
  | inl original => exact (inverse_outside_of_small positive point original.property.1 inside
      original.property.2).elim
  | inr original => exact original

/-- Original square-cap clocks select an actual saved fan occurrence throughout the paid reciprocal neighborhood.

The supplied point is the retained value of the original small-square face
program at the same unit clocks. Two original box-segment laws derive its
domain internally. One total selector is then restricted without a new search
or a caller containment, matching or gluing premise.
-/
def locateSmallSquare {count : Nat} (radius : Rational) (positive : 0 < radius)
    (half : Fin 2) (times : {value : Rational × Rational //
      (0 ≤ value.1 ∧ value.1 ≤ 1) ∧ (0 ≤ value.2 ∧ value.2 ≤ 1)})
    (point : {value : Canonical // value =
      Triangle.point (corner (reciprocalDomainRadius radius) (face half).first)
        (corner (reciprocalDomainRadius radius) (face half).second)
        (corner (reciprocalDomainRadius radius) (face half).third) times.val.1 times.val.2})
    (labels : Fin 4 → Fin count) (apex : Fin count)
    (word : List (Stokes.OrientedEdge count))
    (word_eq : word = cap.boundary.map (VertexSewing.OrientedEdge.map labels))
    (fan : List (Stokes.OrientedTriangle count)) (fan_eq : fan = BoundaryCaps.fan apex word)
    (sourceCoordinates : Fin count → Canonical)
    (source_read : ∀ index, sourceCoordinates (labels index) = corner radius index) :
    ReciprocalFanSelection radius point.val labels apex fan sourceCoordinates := by
  let smallRadius := reciprocalDomainRadius radius
  have smallPositive : 0 < smallRadius := reciprocalDomainRadius_positive positive
  have secondThird := Box.contains_line
    (corner_inside smallRadius smallPositive.le (face half).second)
    (corner_inside smallRadius smallPositive.le (face half).third) times.property.2
  have originalInside := Box.contains_line
    (corner_inside smallRadius smallPositive.le (face half).first) secondThird times.property.1
  have inside : (Box.symmetric smallRadius smallPositive.le).Contains point.val :=
    Eq.mpr (congrArg (Box.symmetric smallRadius smallPositive.le).Contains point.property) originalInside
  let selected := locateReciprocal radius positive point.val
    labels apex word word_eq fan fan_eq sourceCoordinates source_read
  exact selected.restrictSmall positive inside

/-- The actual reversed side source has the original positive square's lower and upper quadrance bounds.

Reversal changes only the source-side parameter, so the same original
boundary occurrence supplies both bounds, including either endpoint.
-/
theorem fanSource_norm_bounds (radius : Rational) (positive : 0 < radius) (side : Fin 4) (time : Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) :
    radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (ReciprocalRadial.source
      (corner radius (edge side).finish) (corner radius (edge side).start) time) ∧
    Gaussian.Norm.Basic.normSq (ReciprocalRadial.source
      (corner radius (edge side).finish) (corner radius (edge side).start) time) ≤ 2 * radius ^ 2 := by
  have reversedUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have same : ReciprocalRadial.source (corner radius (edge side).finish) (corner radius (edge side).start) time =
      edgePoint radius side (1 - time) :=
    (ReciprocalRadial.source_eq_line _ _ _).trans (Affine.Segment.line_reverse _ _ time).symm
  exact Eq.mpr (congrArg (fun point : Canonical => radius ^ 2 ≤ Gaussian.Norm.Basic.normSq point ∧
    Gaussian.Norm.Basic.normSq point ≤ 2 * radius ^ 2) same)
      (Symmetric.Norm.symmetric_boundary_norm_bounds positive.le (edgePoint_onBoundary positive.le side reversedUnit))

/-- The same reversed square-side endpoints have their exact clockwise determinant about the original center. -/
theorem fanSide_determinant (radius : Rational) (side : Fin 4) :
    Triangle.determinant 0 (corner radius (edge side).finish) (corner radius (edge side).start) =
      -2 * radius ^ 2 := by
  by_cases zero : side.val = 0
  · have same : side = 0 := Fin.ext zero
    subst side
    change Triangle.determinant 0 (⟨radius, -radius⟩ : Canonical) ⟨-radius, -radius⟩ = _
    simp only [-eq_self, -iff_self, Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    ring1
  by_cases one : side.val = 1
  · have same : side = 1 := Fin.ext one
    subst side
    change Triangle.determinant 0 (⟨radius, radius⟩ : Canonical) ⟨radius, -radius⟩ = _
    simp only [-eq_self, -iff_self, Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    ring1
  by_cases two : side.val = 2
  · have same : side = 2 := Fin.ext two
    subst side
    change Triangle.determinant 0 (⟨-radius, radius⟩ : Canonical) ⟨radius, radius⟩ = _
    simp only [-eq_self, -iff_self, Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    ring1
  have same : side = 3 := Fin.ext (by have bounded := side.isLt; omega0)
  subst side
  change Triangle.determinant 0 (⟨-radius, -radius⟩ : Canonical) ⟨-radius, radius⟩ = _
  simp only [-eq_self, -iff_self, Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
  ring1

end Purelib.Geometry.Rational.Box.Square
