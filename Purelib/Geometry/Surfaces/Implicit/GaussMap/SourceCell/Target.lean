module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.SourceCell
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Fin.Check
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Tactic.Ring

/-! # Certified assignment of a source-cell image in an original projective atom -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.SourceCell

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph (Patch)

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient} {source : Box}

/-- The original target side widened on both sides by the submitted half-width.

The four sides are left, right, bottom and top in that order. Keeping
the tangential interval unchanged allows a source image to straddle
an actual shared side without identifying its adjacent atoms.
-/
@[expose] public def boundaryBand (target : Box) (width : Rational) (nonnegative : 0 ≤ width)
    (side : Fin 4) : Box := by
  have valid (coordinate : Rational) : coordinate - width ≤ coordinate + width := by
    have sum := Arithmetic.add_le_add_direct (le_rfl : coordinate ≤ coordinate) nonnegative
    have difference := Arithmetic.sub_le_sub_left_direct nonnegative coordinate
    exact (difference.trans_eq (by ring1 : coordinate - 0 = coordinate)).trans
      ((show coordinate = coordinate + 0 by ring1).trans_le sum)
  if side.val < 2 then
    let edge := if side.val = 0 then target.xLower else target.xUpper
    exact ⟨edge - width, edge + width, target.yLower, target.yUpper, valid edge, target.y_valid⟩
  else
    let edge := if side.val = 2 then target.yLower else target.yUpper
    exact ⟨target.xLower, target.xUpper, edge - width, edge + width, target.x_valid, valid edge⟩

/-- The exact strip content is twice the half-width times the original tangential side length. -/
public theorem boundaryBand_content (target : Box) {width : Rational} (nonnegative : 0 ≤ width)
    (side : Fin 4) :
    Box.Content.boxContent (boundaryBand target width nonnegative side) =
      2 * width * (if side.val < 2 then target.widthY else target.widthX) := by
  unfold boundaryBand
  by_cases vertical : side.val < 2
  · rw [dite_eq_left vertical, ite_eq_left vertical]
    unfold Box.Content.boxContent Box.widthX Box.widthY
    ring1
  · rw [dite_eq_right vertical, ite_eq_right vertical]
    unfold Box.Content.boxContent Box.widthX Box.widthY
    ring1

/-- The original target atom is interpreted in the same signed projective chart as the sampled source cell. -/
@[expose] public def SameChart (saved : Attempt patch first source) (axis : Fin 3) (positive : Bool) : Prop :=
  saved.chart.axis = axis ∧ saved.chart.positiveRay = positive

/-- Compare the stored axis and ray sign directly. -/
public instance (saved : Attempt patch first source) (axis : Fin 3) (positive : Bool) :
    Decidable (SameChart saved axis positive) := by
  unfold SameChart
  infer_instance

set_option genInjectivity false in
/-- Inspect one original lifted source cell against one original indexed target atom.

An unresolved enclosure retains the exact computed source observation,
the submitted target index, and the failed tests. A strip result keeps
the original target side even if its source cell image crosses that side.
-/
public inductive Location (saved : Attempt patch first source) (axis : Fin 3) (positiveRay : Bool)
    {count : Nat} (atoms : Fin count → Box) (index : Fin count) (width : Rational) (nonnegative : 0 ≤ width) where
  /-- The requested target chart differs from the source tag's actual chart. -/
  | chartMismatch (different : ¬ SameChart saved axis positiveRay)
  /-- The finite enclosure cannot separate the selected pivot from zero. -/
  | pivotUnresolved (possible : saved.pivotFloor ≤ 0)
  /-- The entire image belongs strictly to the submitted original atom. -/
  | interior (same : SameChart saved axis positiveRay) (positive : 0 < saved.pivotFloor)
      (within : (saved.image positive).StrictInterior (atoms index))
  /-- The entire image belongs to the specified band about one actual side of the original atom. -/
  | boundary (same : SameChart saved axis positiveRay) (positive : 0 < saved.pivotFloor) (side : Fin 4)
      (within : (saved.image positive).Refines (boundaryBand (atoms index) width nonnegative side))
  /-- The computed image fits neither the original interior nor a complete band about any original side. -/
  | unresolved (same : SameChart saved axis positiveRay) (positive : 0 < saved.pivotFloor)
      (notInterior : ¬ (saved.image positive).StrictInterior (atoms index))
      (notBand : ∀ side, ¬ (saved.image positive).Refines (boundaryBand (atoms index) width nonnegative side))

/-- Decide the original atom and its four original side-band tests against the same cached image. -/
public def Attempt.locate (saved : Attempt patch first source) (axis : Fin 3) (positiveRay : Bool)
    {count : Nat} (atoms : Fin count → Box) (index : Fin count) (width : Rational) (nonnegative : 0 ≤ width) :
    Location saved axis positiveRay atoms index width nonnegative :=
  if same : SameChart saved axis positiveRay then
    if positive : 0 < saved.pivotFloor then
      let image := saved.image positive
      let target := atoms index
      if within : image.StrictInterior target then .interior same positive within
      else
        let fits := fun side : Fin 4 => image.Refines (boundaryBand target width nonnegative side)
        let fitsDecidable : DecidablePred fits :=
          fun side => Box.refinesDecidable image (boundaryBand target width nonnegative side)
        letI : DecidablePred fits := fitsDecidable
        match FiniteCheck.check (fun side => ¬ fits side) with
        | .valid all => .unresolved same positive within all
        | .invalid side obstruction =>
          .boundary same positive side (by
            cases fitsDecidable side with
            | isTrue covered => exact covered
            | isFalse missing => exact (obstruction missing).elim)
    else .pivotUnresolved (Arithmetic.le_of_not_gt_direct positive)
  else .chartMismatch same

/-- Strict containment of the saved image places every original matching query strictly in the target atom. -/
public theorem Attempt.strictTarget_contains (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    {target : Box} (within : (saved.image positive).StrictInterior target)
    {point : Fin 3 → Rational} (pointIn : ambient.Contains point)
    (projected : source.Contains ⟨(patch.project point).x, (patch.project point).y⟩)
    (small : ratAbs (equation.eval point) ≤ saved.residual) :
    target.StrictContains ⟨(saved.project point).x, (saved.project point).y⟩ := by
  have inside := saved.image_contains positive pointIn projected small
  exact ⟨within.left.trans_le inside.1, inside.2.1.trans_lt within.right,
    within.bottom.trans_le inside.2.2.1, inside.2.2.2.trans_lt within.top⟩

/-- A complete boundary-band enclosure places every original matching query in the same retained side band. -/
public theorem Attempt.boundary_contains (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    {target : Box} {width : Rational} {nonnegative : 0 ≤ width} {side : Fin 4}
    (within : (saved.image positive).Refines (boundaryBand target width nonnegative side))
    {point : Fin 3 → Rational} (pointIn : ambient.Contains point)
    (projected : source.Contains ⟨(patch.project point).x, (patch.project point).y⟩)
    (small : ratAbs (equation.eval point) ≤ saved.residual) :
    (boundaryBand target width nonnegative side).Contains ⟨(saved.project point).x, (saved.project point).y⟩ :=
  within.contains (saved.image_contains positive pointIn projected small)

/-- The target side pays the area of the whole computed source image enclosure. -/
public theorem Attempt.boundary_content_le (saved : Attempt patch first source) (positive : 0 < saved.pivotFloor)
    {target : Box} {width : Rational} {nonnegative : 0 ≤ width} {side : Fin 4}
    (within : (saved.image positive).Refines (boundaryBand target width nonnegative side)) :
    Box.Content.boxContent (saved.image positive) ≤
      2 * width * (if side.val < 2 then target.widthY else target.widthX) :=
  (Box.Content.boxContent_le_of_refines within).trans_eq (boundaryBand_content target nonnegative side)

end Purelib.Geometry.Surfaces.Implicit.GaussMap.SourceCell
