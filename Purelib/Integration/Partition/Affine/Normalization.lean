module

import Purelib.Integration.Partition.Affine
import Purelib.Integration.Partition.Interval.Chain.Map
public import Purelib.Integration.Partition.Interval.Reflection
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original physical interval coordinates and their retained normalization

The actual parent interval and its supplied reciprocal produce normalized
coordinates and intervals. Signed nonzero spans have exact inverse/affine
laws; zero spans have an explicit stationary reading. The same ordered
physical occurrence chain transports without a new path or interval owner.
-/

public section

namespace Purelib.Integration.Partition.Affine

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat

/-- Adopt the same parent interval's retained reciprocal to read one normalized physical coordinate.

The exact original reciprocal equation is erased. All coordinate readers
consume that supplied value, so a displayed endpoint bank can retain one
reciprocal outside its entry-producing function, including a negative span.
-/
def coordinate (parent : Interval) (reciprocal : Rational)
    (_original : reciprocal = (parent.finish - parent.start)⁻¹) (point : Rational) : Rational :=
  reciprocal * (point - parent.start)

/-- The original coordinate body has its exact scalar multiplication reading. -/
private theorem coordinate_eq_proof (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (point : Rational) :
    coordinate parent reciprocal original point = reciprocal * (point - parent.start) := rfl

/-- The coordinate reader uses exactly the supplied reciprocal and original physical starting endpoint. -/
theorem coordinate_eq (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (point : Rational) :
    coordinate parent reciprocal original point = reciprocal * (point - parent.start) :=
  coordinate_eq_proof parent reciprocal original point

/-- The retained coordinate has the exact original quotient reading without computing a second reciprocal. -/
theorem coordinate_quotient (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (point : Rational) :
    coordinate parent reciprocal original point = (point - parent.start) / (parent.finish - parent.start) := by
  rewrite [coordinate_eq, original, Fraction.Field.div_eq_mul_inv_direct]
  exact Fraction.Field.mul_comm _ _

/-- The original initial endpoint has coordinate zero for every signed or stationary parent interval. -/
theorem coordinate_start (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) :
    coordinate parent reciprocal original parent.start = 0 := by
  rewrite [coordinate_eq, show parent.start - parent.start = 0 by ring1]
  exact Fraction.Field.mul_zero_direct _

/-- A genuine nonzero signed span puts the same original terminal endpoint at coordinate one. -/
theorem coordinate_finish (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) :
    coordinate parent reciprocal original parent.finish = 1 := by
  rewrite [coordinate_eq, original]
  exact Fraction.Field.inv_mul_cancel _ nonzero

/-- Every normalized coordinate of an actual zero-span parent has the explicit stationary reading zero. -/
theorem coordinate_zero_span (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (zero : parent.finish - parent.start = 0)
    (point : Rational) : coordinate parent reciprocal original point = 0 := by
  have reciprocalZero : reciprocal = 0 := original.trans ((congrArg (fun value : Rational => value⁻¹) zero).trans
    Fraction.Field.inv_zero)
  rewrite [coordinate_eq, reciprocalZero]
  exact Fraction.Field.zero_mul_direct _

/-- The same original signed affine parameter recovers the supplied physical point on every nonzero span. -/
theorem source_coordinate (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (point : Rational) :
    sourceParameter parent (coordinate parent reciprocal original point) = point := by
  have cancel : (parent.finish - parent.start) * reciprocal = 1 :=
    original.symm ▸ Fraction.Field.mul_inv_cancel _ nonzero
  rewrite [coordinate_eq]
  dsimp only [sourceParameter]
  calc
    _ = ((parent.finish - parent.start) * reciprocal) * point +
      parent.start * (1 - (parent.finish - parent.start) * reciprocal) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The retained coordinate inverts the same original signed affine parameter on every nonzero span. -/
theorem coordinate_source (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (time : Rational) :
    coordinate parent reciprocal original (sourceParameter parent time) = time := by
  have cancel : reciprocal * (parent.finish - parent.start) = 1 :=
    original.symm ▸ Fraction.Field.inv_mul_cancel _ nonzero
  rewrite [coordinate_eq]
  dsimp only [sourceParameter]
  calc
    _ = (reciprocal * (parent.finish - parent.start)) * time := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- Actual ordered physical endpoints put the same normalized coordinate in the closed unit interval. -/
theorem coordinate_inside (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (ordered : parent.start < parent.finish) (point : Rational)
    (inside : parent.start ≤ point ∧ point ≤ parent.finish) :
    0 ≤ coordinate parent reciprocal original point ∧ coordinate parent reciprocal original point ≤ 1 := by
  have actual := Field.fraction_inside ordered inside
  have reading := coordinate_quotient parent reciprocal original point
  exact ⟨Eq.mp (congrArg (fun value : Rational => 0 ≤ value) reading.symm) actual.1,
    Eq.mp (congrArg (fun value : Rational => value ≤ 1) reading.symm) actual.2⟩

/-- Normalize both endpoints of one actual supplied interval using the same retained parent reciprocal. -/
def normalize (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (child : Interval) : Interval :=
  ⟨coordinate parent reciprocal original child.start, coordinate parent reciprocal original child.finish⟩

/-- The original normalized record retains its actual first coordinate. -/
private theorem normalize_start_proof (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (child : Interval) :
    (normalize parent reciprocal original child).start = coordinate parent reciprocal original child.start := rfl

/-- The normalized interval starts at the actual original child's retained physical start coordinate. -/
theorem normalize_start (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (child : Interval) :
    (normalize parent reciprocal original child).start = coordinate parent reciprocal original child.start :=
  normalize_start_proof parent reciprocal original child

/-- The original normalized record retains its actual final coordinate. -/
private theorem normalize_finish_proof (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (child : Interval) :
    (normalize parent reciprocal original child).finish = coordinate parent reciprocal original child.finish := rfl

/-- The normalized interval finishes at the actual original child's retained physical finish coordinate. -/
theorem normalize_finish (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (child : Interval) :
    (normalize parent reciprocal original child).finish = coordinate parent reciprocal original child.finish :=
  normalize_finish_proof parent reciprocal original child

/-- The true normalized affine interval has the same physical parameter under the original signed parent map. -/
theorem normalize_parameter (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (child : Interval) (time : Rational) :
    sourceParameter parent (sourceParameter (normalize parent reciprocal original child) time) =
      sourceParameter child time := by
  have first := source_coordinate parent reciprocal original nonzero child.start
  have last := source_coordinate parent reciprocal original nonzero child.finish
  dsimp only [sourceParameter] at first last ⊢
  dsimp only [normalize] at *
  calc
    _ = (parent.start + (parent.finish - parent.start) * coordinate parent reciprocal original child.start) *
      (1 - time) +
      (parent.start + (parent.finish - parent.start) * coordinate parent reciprocal original child.finish) * time :=
        by ring1
    _ = _ := by rewrite [first, last]; ring1

/-- Actual normalized displacement has the genuine signed parent Jacobian factor. -/
theorem normalize_width (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (child : Interval) :
    (parent.finish - parent.start) *
      ((normalize parent reciprocal original child).finish - (normalize parent reciprocal original child).start) =
        child.finish - child.start := by
  have first := source_coordinate parent reciprocal original nonzero child.start
  have last := source_coordinate parent reciprocal original nonzero child.finish
  dsimp only [sourceParameter] at first last
  dsimp only [normalize]
  calc
    _ = (parent.start + (parent.finish - parent.start) * coordinate parent reciprocal original child.finish) -
      (parent.start + (parent.finish - parent.start) * coordinate parent reciprocal original child.start) := by ring1
    _ = _ := by rewrite [first, last]; rfl

/-- Original ordered enclosing bounds give the actual normalized child its genuine closed-unit bounds.

The endpoint ranges come from the same positive parent span. Its retained
positive reciprocal preserves the child's actual endpoint order; no unit
bounds are postulated for the normalized occurrence.
-/
theorem normalize_within (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (ordered : parent.start < parent.finish) (child : Interval)
    (within : child.Within parent.start parent.finish) :
    (normalize parent reciprocal original child).Within 0 1 := by
  have first := coordinate_inside parent reciprocal original ordered child.start
    ⟨within.1, within.2.1.trans within.2.2⟩
  have last := coordinate_inside parent reciprocal original ordered child.finish
    ⟨within.1.trans within.2.1, within.2.2⟩
  have nonnegative : 0 ≤ reciprocal := original.symm ▸
    (Field.inv_pos_direct (Arithmetic.sub_pos_direct ordered)).le
  refine ⟨first.1, ?_, last.2⟩
  change reciprocal * (child.start - parent.start) ≤ reciprocal * (child.finish - parent.start)
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.sub_le_sub_right_direct within.2.1 parent.start) nonnegative

/-- Reversing actual physical endpoints gives the complementary coordinate of the same retained point.

Both reciprocal arguments keep their literal signed-span equations. The
original nonzero width, rather than a desired coordinate or source relation,
derives the complement. The stationary case has its separate zero law.
-/
theorem coordinate_reverse (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (reverseReciprocal : Rational) (reverseOriginal : reverseReciprocal = (parent.start - parent.finish)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (point : Rational) :
    coordinate ⟨parent.finish, parent.start⟩ reverseReciprocal reverseOriginal point =
      1 - coordinate parent reciprocal original point := by
  have negative : reverseReciprocal = -reciprocal :=
    reverseOriginal.trans ((congrArg (fun value : Rational => value⁻¹)
      (show parent.start - parent.finish = -(parent.finish - parent.start) by ring1)).trans
        ((Fraction.Field.inv_neg_direct _).trans (congrArg Neg.neg original.symm)))
  have cancel : reciprocal * (parent.finish - parent.start) = 1 :=
    original.symm ▸ Fraction.Field.inv_mul_cancel _ nonzero
  rewrite [coordinate_eq, coordinate_eq, negative]
  change -reciprocal * (point - parent.finish) = 1 - reciprocal * (point - parent.start)
  calc
    _ = reciprocal * (parent.finish - parent.start) - reciprocal * (point - parent.start) := by ring1
    _ = _ := by rewrite [cancel]; rfl

/-- Reversing the same original child and parent normalizes to the genuine reflected original coordinate interval. -/
theorem normalize_reverse (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (reverseReciprocal : Rational) (reverseOriginal : reverseReciprocal = (parent.start - parent.finish)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (child : Interval) :
    normalize ⟨parent.finish, parent.start⟩ reverseReciprocal reverseOriginal ⟨child.finish, child.start⟩ =
      Interval.reflection 1 (normalize parent reciprocal original child) := by
  apply congrArg₂ Interval.mk
  · exact coordinate_reverse parent reciprocal original reverseReciprocal reverseOriginal nonzero child.finish
  · exact coordinate_reverse parent reciprocal original reverseReciprocal reverseOriginal nonzero child.start

/-- The same physical point in a positive parent has a closed-unit coordinate in its actual reversed parent.

Both supplied reciprocals retain their signed-span equations. The original
forward coordinate bounds and complementary-coordinate identity derive
this reverse reading without another inverse or interval owner.
-/
theorem coordinate_inside_reverse (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (reverseReciprocal : Rational) (reverseOriginal : reverseReciprocal = (parent.start - parent.finish)⁻¹)
    (ordered : parent.start < parent.finish) (point : Rational)
    (inside : parent.start ≤ point ∧ point ≤ parent.finish) :
    0 ≤ coordinate ⟨parent.finish, parent.start⟩ reverseReciprocal reverseOriginal point ∧
      coordinate ⟨parent.finish, parent.start⟩ reverseReciprocal reverseOriginal point ≤ 1 := by
  have actual := coordinate_inside parent reciprocal original ordered point inside
  rewrite [coordinate_reverse parent reciprocal original reverseReciprocal reverseOriginal
    (Arithmetic.sub_pos_direct ordered).ne' point]
  exact ⟨Arithmetic.sub_nonneg_direct actual.2,
    (Arithmetic.sub_le_sub_left_direct actual.1 1).trans_eq (by ring1)⟩

/-- Reversing genuine enclosing physical bounds gives the actual normalized reversed interval closed-unit bounds.

Both reciprocal values keep their original signed-span equations. The
positive forward parent and true original child bounds first normalize;
reflection then supplies the reverse branch, including stationary children.
-/
theorem normalize_reverse_within (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (reverseReciprocal : Rational) (reverseOriginal : reverseReciprocal = (parent.start - parent.finish)⁻¹)
    (ordered : parent.start < parent.finish) (child : Interval)
    (within : child.Within parent.start parent.finish) :
    (normalize ⟨parent.finish, parent.start⟩ reverseReciprocal reverseOriginal
      ⟨child.finish, child.start⟩).Within 0 1 := by
  have reflected := (normalize_within parent reciprocal original ordered child within).reflection 1
  rewrite [show (1 : Rational) - 1 = 0 by decide, show (1 : Rational) - 0 = 1 by decide] at reflected
  have actual := normalize_reverse parent reciprocal original reverseReciprocal reverseOriginal
    (Arithmetic.sub_pos_direct ordered).ne' child
  exact Eq.mp (congrArg (fun interval : Interval => interval.Within 0 1) actual.symm) reflected

/-- The original endpoint chain normalizes in the same occurrence order for every nonzero signed span. -/
theorem normalize_chain (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹)
    (nonzero : parent.finish - parent.start ≠ 0) (intervals : List Interval)
    (chain : Interval.Chain parent.start parent.finish intervals) :
    Interval.Chain 0 1 (intervals.map (normalize parent reciprocal original)) := by
  have actual := Interval.Chain.map (coordinate parent reciprocal original) chain
  change Interval.Chain (coordinate parent reciprocal original parent.start)
    (coordinate parent reciprocal original parent.finish)
      (intervals.map (normalize parent reciprocal original)) at actual
  exact Eq.mp (congrArg₂ (fun first last =>
    Interval.Chain first last (intervals.map (normalize parent reciprocal original)))
      (coordinate_start parent reciprocal original) (coordinate_finish parent reciprocal original nonzero)) actual

/-- A genuine zero-span chain has stationary normalized outer endpoints, rather than a false unit endpoint. -/
theorem normalize_chain_zero_span (parent : Interval) (reciprocal : Rational)
    (original : reciprocal = (parent.finish - parent.start)⁻¹) (zero : parent.finish - parent.start = 0)
    (intervals : List Interval) (chain : Interval.Chain parent.start parent.finish intervals) :
    Interval.Chain 0 0 (intervals.map (normalize parent reciprocal original)) := by
  have actual := Interval.Chain.map (coordinate parent reciprocal original) chain
  change Interval.Chain (coordinate parent reciprocal original parent.start)
    (coordinate parent reciprocal original parent.finish)
      (intervals.map (normalize parent reciprocal original)) at actual
  exact Eq.mp (congrArg₂ (fun first last =>
    Interval.Chain first last (intervals.map (normalize parent reciprocal original)))
      (coordinate_zero_span parent reciprocal original zero parent.start)
      (coordinate_zero_span parent reciprocal original zero parent.finish)) actual

end Purelib.Integration.Partition.Affine
