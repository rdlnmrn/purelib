module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rational.Box.Rotation
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.RootIsolation.Owner.Local.Basic
public import Purelib.Data.Gaussian.Coordinates.Rotation.Selection
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Tactic.Ring

/-! # A finite separating projection for original winding tracks

A common lower distance bound comes from the original separated boxes.
One paid refinement of every original track makes all candidate rotated
boxes narrow. Finite slope selection then separates the actual refined
winding-one boxes while keeping their original indices and ambients.
-/

namespace Purelib.RootIsolation.Track.Projection

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical)
open Gaussian.Coordinates
open Gaussian.Norm.Basic (normSq)
open Fin.Product
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Owner.Local.Basic (LocalOwner)

set_option genInjectivity false in
/-- One rational chart of a finite family of original winding-one tracks.

Each finite index retains its actual refined state in its original ambient
and the relation to its original initial state. The rotated horizontal
intervals have a uniform positive gap at every distinct original pair.
-/
public structure Selection {polynomial : CoefficientPolynomial} {count : Nat} {ambient : Fin count → Box}
    (tracks : (index : Fin count) → WindingOneTrack polynomial (ambient index)) where
  /-- The selected common rational slope. -/
  slope : Rational
  /-- The computed lower gap for any two rotated horizontal intervals. -/
  margin : Rational
  /-- The displayed gap is strictly positive. -/
  marginPositive : 0 < margin
  /-- The actual refined state at each original index and ambient. -/
  states : DependentVector (fun index : Fin count => WindingOneState polynomial (ambient index))
  /-- Each actual selected box lies inside its original track's initial box. -/
  refines : ∀ index, (states.get index).box.Refines (tracks index).initial.box
  /-- The displayed gap bounds the horizontal separation in its actual direction. -/
  gap : ∀ left right, left ≠ right →
    margin < (Box.Rotation.enclosure slope (states.get right).box).xLower -
      (Box.Rotation.enclosure slope (states.get left).box).xUpper ∨
    margin < (Box.Rotation.enclosure slope (states.get left).box).xLower -
      (Box.Rotation.enclosure slope (states.get right).box).xUpper

/-- Read the existing winding-one state as a local owner at the same refined box. -/
public def Selection.owner {polynomial : CoefficientPolynomial} {count : Nat} {ambient : Fin count → Box}
    {tracks : (index : Fin count) → WindingOneTrack polynomial (ambient index)}
    (selection : Selection tracks) (index : Fin count) : LocalOwner polynomial :=
  let state := selection.states.get index
  ⟨state.box, state.proper, state.clearance, state.rawWindingFour⟩

/-- The local owner preserves the exact box of the retained winding state. -/
public theorem Selection.owner_box {polynomial : CoefficientPolynomial} {count : Nat} {ambient : Fin count → Box}
    {tracks : (index : Fin count) → WindingOneTrack polynomial (ambient index)}
    (selection : Selection tracks) (index : Fin count) :
    (selection.owner index).box = (selection.states.get index).box := by
  unfold Selection.owner
  rfl

/-- Select the original coordinate gap at distinct indices, using one on the diagonal. -/
private def originalGap {count : Nat} (boxes : Fin count → Box)
    (apart : ∀ left right, left ≠ right → (boxes left).Separated (boxes right))
    (left right : Fin count) : Rational :=
  if different : left ≠ right then (Box.separationCertificate (apart left right different)).gap else 1

/-- Every original pair contributes a positive entry to the finite minimum. -/
private theorem originalGap_positive {count : Nat} (boxes : Fin count → Box)
    (apart : ∀ left right, left ≠ right → (boxes left).Separated (boxes right))
    (left right : Fin count) : 0 < originalGap boxes apart left right := by
  unfold originalGap
  split
  · rename_i different
    exact (Box.separationCertificate (apart left right different)).positive
  · decide +kernel

/-- An original diagonal-square payment bounds each ordinary side length. -/
private theorem widths_le {box : Box} {accuracy : Rational} (nonnegative : 0 ≤ accuracy)
    (paid : box.diagonalSq ≤ accuracy ^ 2) :
    box.widthX ≤ accuracy ∧ box.widthY ≤ accuracy := by
  rw [Box.diagonalSq_eq_original] at paid
  have realLower : box.widthX ^ 2 ≤ (box.xUpper - box.xLower) ^ 2 + (box.yUpper - box.yLower) ^ 2 := by
    have bound := Arithmetic.add_le_add_direct (le_refl (box.widthX ^ 2))
      (Arithmetic.sq_nonneg_direct box.widthY)
    rwa [show box.widthX ^ 2 + 0 = box.widthX ^ 2 by ring1] at bound
  have imaginaryLower : box.widthY ^ 2 ≤ (box.xUpper - box.xLower) ^ 2 + (box.yUpper - box.yLower) ^ 2 := by
    have bound := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct box.widthX)
      (le_refl (box.widthY ^ 2))
    rwa [show 0 + box.widthY ^ 2 = box.widthY ^ 2 by ring1] at bound
  exact ⟨Arithmetic.le_of_sq_le_sq_direct nonnegative (realLower.trans paid),
    Arithmetic.le_of_sq_le_sq_direct nonnegative (imaginaryLower.trans paid)⟩

/-- With nonnegative slope the rotated interval's left endpoint is the original rotated anchor. -/
private theorem realLower_eq_anchor (box : Box) {slope : Rational} (nonnegative : 0 ≤ slope) :
    (Box.Rotation.enclosure slope box).xLower = (Rotation.rotate slope box.anchor).re := by
  rw [Rotation.rotate_real]
  change box.xLower + min (slope * box.yLower) (slope * box.yUpper) = box.xLower + slope * box.yLower
  rw [Basic.min_eq_left (Arithmetic.mul_le_mul_of_nonneg_left_direct box.y_valid nonnegative)]

/-- With nonnegative slope the rotated horizontal width adds the two original contributions. -/
public theorem realWidth_eq (box : Box) {slope : Rational} (nonnegative : 0 ≤ slope) :
    (Box.Rotation.enclosure slope box).widthX = box.widthX + slope * box.widthY := by
  change box.xUpper + max (slope * box.yLower) (slope * box.yUpper) -
    (box.xLower + min (slope * box.yLower) (slope * box.yUpper)) =
      box.xUpper - box.xLower + slope * (box.yUpper - box.yLower)
  have order := Arithmetic.mul_le_mul_of_nonneg_left_direct box.y_valid nonnegative
  rw [Basic.max_eq_right order, Basic.min_eq_left order]
  ring1

/-- Convert a strict absolute reading gap into one of its exact ordered differences. -/
private theorem order_of_absolute {left right distance : Rational}
    (apart : distance < Rat.Fraction.abs (left - right)) :
    distance < right - left ∨ distance < left - right := by
  by_cases order : left ≤ right
  · have nonpositive := Arithmetic.sub_le_sub_right_direct order right
    rw [show right - right = (0 : Rational) by ring1] at nonpositive
    rw [Rat.Bounds.Abs.abs_of_nonpositive nonpositive, show -(left - right) = right - left by ring1] at apart
    exact Or.inl apart
  · have nonnegative := Arithmetic.sub_nonneg_direct (Arithmetic.lt_of_not_ge_direct order).le
    rw [Rat.Bounds.Abs.abs_of_nonnegative nonnegative] at apart
    exact Or.inr apart

/-- Half a center gap is retained beyond either rotated interval's upper endpoint. -/
private theorem gap_of_width {left right : Box} {gap : Rational}
    (width : left.widthX ≤ (1 / 2 : Rational) * gap) (apart : gap < right.xLower - left.xLower) :
    (1 / 2 : Rational) * gap < right.xLower - left.xUpper := by
  let half : Rational := 1 / 2
  have halves : half + half = 1 := by decide +kernel
  calc
    half * gap = (half + half) * gap - half * gap := by ring1
    _ = gap - half * gap := by rw [halves]; ring1
    _ < right.xLower - left.xLower - half * gap :=
      Arithmetic.sub_lt_sub_right_direct apart _
    _ ≤ right.xLower - left.xLower - left.widthX :=
      Arithmetic.sub_le_sub_left_direct width _
    _ = right.xLower - left.xUpper := by
      change right.xLower - left.xLower - (left.xUpper - left.xLower) = _
      ring1

/-- Compute a separating chart from an externally paid distance floor on the exact original tracks.

The lower bound applies to every pair of points in distinct original
initial boxes. The result retains the actual finite candidate bound and
the common positive margin computed from that exact distance floor.
-/
public def Selection.ofTracksWithFloor {polynomial : CoefficientPolynomial} {count : Nat} {ambient : Fin count → Box}
    (tracks : (index : Fin count) → WindingOneTrack polynomial (ambient index))
    (distance : Rational) (distancePositive : 0 < distance)
    (apart : ∀ left right : Fin count, left ≠ right → ∀ {leftPoint rightPoint : Canonical},
      (tracks left).initial.box.Contains leftPoint → (tracks right).initial.box.Contains rightPoint →
        distance ^ 2 ≤ normSq (leftPoint - rightPoint)) :
    {selection : Selection tracks // 0 ≤ selection.slope ∧ selection.slope ≤ ((count * count : Nat) : Rational) ∧
      selection.margin = (1 / 2 : Rational) * Rotation.separationAccuracy count distance} := by
  let original := fun index => (tracks index).initial.box
  let centerGap := Rotation.separationAccuracy count distance
  let margin : Rational := (1 / 2 : Rational) * centerGap
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct (by decide +kernel)
    (Rotation.separationAccuracy_positive count distancePositive)
  let limit : Rational := ((count * count : Nat) : Rational)
  have limitNonnegative : 0 ≤ limit := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have denominatorPositive : (0 : Rational) < 1 + limit := by
    have lower := Arithmetic.add_le_add_direct (le_refl (1 : Rational)) limitNonnegative
    rw [show (1 : Rational) + 0 = 1 by ring1] at lower
    exact (by decide +kernel : (0 : Rational) < 1).trans_le lower
  let accuracy : Rational := margin / (1 + limit)
  have accuracyPositive : 0 < accuracy := Field.div_pos_direct marginPositive denominatorPositive
  let states :=
    DependentVector.ofFn (fun index => (tracks index).refine (tracks index).initial accuracy accuracyPositive)
  have refined (index : Fin count) : (states.get index).box.Refines (original index) := by
    unfold states
    rw [DependentVector.ofFn_get]
    exact (tracks index).nested _ _ _
  have accurate (index : Fin count) : (states.get index).box.diagonalSq ≤ accuracy ^ 2 := by
    unfold states
    rw [DependentVector.ofFn_get]
    exact (tracks index).accurate _ _ _
  let points := fun index => (states.get index).box.anchor
  have centerApart (left right : Fin count) (different : left ≠ right) :
      distance ^ 2 ≤ normSq (points left - points right) :=
    apart left right different ((refined left).contains (states.get left).box.contains_anchor)
      ((refined right).contains (states.get right).box.contains_anchor)
  let candidate := Rotation.selectSeparatingSlope points distance distancePositive centerApart
  let slope : Rational := (candidate.val.val : Rational)
  have slopeNonnegative : 0 ≤ slope := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have slopeBound : slope ≤ limit :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.le_of_lt_succ candidate.val.isLt)
  have width (index : Fin count) : (Box.Rotation.enclosure slope (states.get index).box).widthX ≤ margin := by
    let box := (states.get index).box
    have bounds := widths_le accuracyPositive.le (accurate index)
    calc
      (Box.Rotation.enclosure slope box).widthX = box.widthX + slope * box.widthY :=
        realWidth_eq box slopeNonnegative
      _ ≤ accuracy + limit * accuracy := Arithmetic.add_le_add_direct bounds.1
        (Arithmetic.mul_le_mul_direct slopeBound bounds.2 box.widthY_nonneg limitNonnegative)
      _ = accuracy * (1 + limit) := by ring1
      _ = margin := Rat.Fraction.Field.div_mul_cancel_of_ne margin (1 + limit) denominatorPositive.ne'
  refine ⟨⟨slope, margin, marginPositive, states, refined, fun left right different => ?_⟩,
    slopeNonnegative, slopeBound, rfl⟩
  have projected := candidate.property left right different
  rw [Rotation.projectedDifference_eq] at projected
  change centerGap < Rat.Fraction.abs ((Rotation.rotate slope (points left)).re -
    (Rotation.rotate slope (points right)).re) at projected
  unfold points at projected
  rw [← realLower_eq_anchor _ slopeNonnegative, ← realLower_eq_anchor _ slopeNonnegative] at projected
  rcases order_of_absolute projected with forward | backward
  · exact Or.inl (gap_of_width (width left) forward)
  · exact Or.inr (gap_of_width (width right) backward)

/-- Compute a separating rational projection using the given original refiners.

The smallest original pair gap sets the common accuracy before any slope is
chosen. The selector uses the actual anchors of the paid refinements; its
slope bound and the actual diagonal payments guarantee a uniform horizontal
gap between the rotated enclosures of those same winding-one boxes.
-/
public def Selection.ofTracks {polynomial : CoefficientPolynomial} {count : Nat} {ambient : Fin count → Box}
    (tracks : (index : Fin count) → WindingOneTrack polynomial (ambient index))
    (apart : ∀ left right, left ≠ right → (tracks left).initial.box.Separated (tracks right).initial.box) :
    Selection tracks := by
  let original := fun index => (tracks index).initial.box
  let pairGap := fun pair : Fin (count * count) => originalGap original apart (Code.left pair) (Code.right pair)
  let gaps := List.ofFn pairGap
  let distance := Rat.List.Minimum.positiveMinimum gaps
  have distancePositive : 0 < distance := by
    apply Rat.List.Minimum.positiveMinimum_pos
    intro gap member
    obtain ⟨index, rfl⟩ := List.OfFn.Basic.mem_ofFn.mp member
    exact originalGap_positive original apart (Code.left index) (Code.right index)
  refine (ofTracksWithFloor tracks distance distancePositive (fun left right different leftPoint rightPoint
    leftInside rightInside => ?_)).val
  let certificate := Box.separationCertificate (apart left right different)
  have member : pairGap (Code.encodePair (left, right)) ∈ gaps :=
    List.OfFn.Basic.mem_ofFn.mpr ⟨Code.encodePair (left, right), rfl⟩
  have lower := Rat.List.Minimum.positiveMinimum_le_of_mem member
  change distance ≤ originalGap original apart (Code.left (Code.encodePair (left, right)))
    (Code.right (Code.encodePair (left, right))) at lower
  rw [Code.left_encode, Code.right_encode, originalGap, dite_eq_left different] at lower
  exact (Arithmetic.pow_le_pow_direct distancePositive.le lower 2).trans
    (certificate.lower leftInside rightInside)

end Purelib.RootIsolation.Track.Projection
