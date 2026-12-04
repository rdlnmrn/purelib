module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Fill
-- The signed sampling proof identifies the physical box of the retained pivot tube.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Partition
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask.Signed
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Signed window fillings on the actual common tagged rectangle -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct)
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- Recover the literal signed transverse time of an original point. -/
@[expose] public def timeAt (tag : Canonical) : Rational :=
  orientedValue piece.forwardClock ((piece.port false).axis.other.read tag)

/-- Recover the literal physical pivot coordinate of an original point. -/
@[expose] public def pivotAt (tag : Canonical) : Rational := (piece.port false).axis.read tag

/-- Signed readback and the original fiber chart give exactly the same physical point. -/
public theorem point_readback (tag : Canonical) : point piece (timeAt piece tag) (pivotAt piece tag) = tag := by
  unfold point timeAt pivotAt coordinate
  cases (piece.port false).axis <;> cases piece.forwardClock <;>
    simp only [-eq_self, fiberPoint, Axis.replace, Axis.other, Axis.read, orientedValue,
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true), neg_neg] <;>
    exact Basic.ext rfl rfl

/-- The signed clock and physical pivot recover the two literal parameters of an original fiber point. -/
public theorem read_point (time pivot : Rational) :
    timeAt piece (point piece time pivot) = time ∧ pivotAt piece (point piece time pivot) = pivot := by
  unfold timeAt pivotAt point coordinate
  cases (piece.port false).axis <;> cases piece.forwardClock <;>
    simp only [-eq_self, fiberPoint, Axis.replace, Axis.other, Axis.read, orientedValue,
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true), neg_neg] <;> exact ⟨rfl, rfl⟩

/-- Physical rectangle membership gives time and pivot membership in the same signed coordinates. -/
private theorem window_coordinates (window pivot : Bounds) {tag : Canonical}
    (inside : (tubeBox piece window pivot).Contains tag) :
    window.Contains (timeAt piece tag) ∧ pivot.Contains (pivotAt piece tag) := by
  let axis := (piece.port false).axis
  let forward := piece.forwardClock
  have read : (orientedRange forward window).Contains (axis.other.read tag) ∧ pivot.Contains (axis.read tag) := by
    unfold tubeBox at inside
    change (match axis with
      | .x => (⟨pivot.lower, pivot.upper, (orientedRange forward window).lower, (orientedRange forward window).upper,
          pivot.valid, (orientedRange forward window).valid⟩ : Box)
      | .y => ⟨(orientedRange forward window).lower, (orientedRange forward window).upper, pivot.lower, pivot.upper,
          (orientedRange forward window).valid, pivot.valid⟩).Contains tag at inside
    cases axisEq : axis <;> rw [axisEq] at inside
    · exact ⟨⟨inside.2.2.1, inside.2.2.2⟩, ⟨inside.1, inside.2.1⟩⟩
    · exact ⟨⟨inside.1, inside.2.1⟩, ⟨inside.2.2.1, inside.2.2.2⟩⟩
  refine ⟨?_, read.2⟩
  change window.Contains (orientedValue forward (axis.other.read tag))
  cases direction : forward <;> rw [direction] at read
  · have lower := Arithmetic.neg_le_neg_direct read.1.2
    have upper := Arithmetic.neg_le_neg_direct read.1.1
    change -(-window.lower) ≤ -(axis.other.read tag) at lower
    change -(axis.other.read tag) ≤ -(-window.upper) at upper
    rw [neg_neg] at lower upper
    exact ⟨lower, upper⟩
  · exact read.1

/-- The directed affine filling of an original clock window by its two retained endpoint pivots. -/
@[expose] public def filled (window : Bounds) (firstPivot lastPivot : Rational) (tag : Canonical) : Prop :=
  let fraction := (timeAt piece tag - window.lower) / window.width
  let crossing := firstPivot + fraction * (lastPivot - firstPivot)
  let fixed := pivotAt piece tag
  if (piece.port false).rising then fixed ≤ crossing else crossing ≤ fixed

/-- The affine filling has the exact two rational comparisons of the retained direction. -/
public instance (window : Bounds) (firstPivot lastPivot : Rational) (tag : Canonical) :
    Decidable (filled piece window firstPivot lastPivot tag) := by
  unfold filled
  infer_instance

/-- A signed sum on its one original occurrence reads that entry. -/
private theorem singleSum (term : Fin 1 → Rational) : sumFin term = term 0 := by
  rw [sumFin_succ]
  change term 0 + 0 = term 0
  ring1

/-- The single original positive occurrence records the indicated membership. -/
private theorem singleMembership (kept : Canonical → Prop) [∀ tag, Decidable (kept tag)] (tag : Canonical) :
    signedMembership (fun _ : Fin 1 => kept) (fun _ => 1) tag = if kept tag then 1 else 0 :=
  singleSum _

/-- A single positive membership lies in the closed unit interval. -/
private theorem unitMembership (kept : Canonical → Prop) [∀ tag, Decidable (kept tag)] (tag : Canonical) :
    (⟨0, 1, by decide +kernel⟩ : Bounds).Contains (if kept tag then 1 else 0) := by
  by_cases found : kept tag
  · rw [ite_eq_left found]
    exact ⟨by decide +kernel, le_rfl⟩
  · rw [ite_eq_right found]
    exact ⟨le_rfl, by decide +kernel⟩

namespace Tube

variable {piece} {window : Bounds} {rootDepth : Nat} (tube : Tube piece window rootDepth)

/-- Clear physical tags have identical original and affine membership throughout a positive-width clock window. -/
public theorem filled_iff_clip (clock : piece.Clock) (positive : 0 < window.width)
    (windowInside : window.Refines (clock.fullSpan piece)) (firstPivot lastPivot : Rational)
    (firstInside : tube.box.Contains (point piece window.lower firstPivot))
    (lastInside : tube.box.Contains (point piece window.upper lastPivot))
    {tag : Canonical} (inside : (tubeBox piece window (pivotSpan piece)).Contains tag)
    (clear : ¬ tube.box.Contains tag) :
    clipValue model tag ≤ 0 ↔ filled piece window firstPivot lastPivot tag := by
  let time := timeAt piece tag
  let pivot := pivotAt piece tag
  let fraction := (time - window.lower) / window.width
  have coordinates := window_coordinates piece window (pivotSpan piece) inside
  have forward : window.lower + fraction * (window.upper - window.lower) = time := by
    change window.lower + ((time - window.lower) / window.width) * window.width = time
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    ring1
  have part : (0 : Rational) ≤ fraction ∧ fraction ≤ 1 := by
    refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct coordinates.1.1) positive.le, ?_⟩
    apply (Field.div_le_iff_pos positive).mpr
    rw [one_mul]
    exact Arithmetic.sub_le_sub_right_direct coordinates.1.2 window.lower
  have outside : pivot < tube.pivot.lower ∨ tube.pivot.upper < pivot := by
    by_cases below : pivot < tube.pivot.lower
    · exact Or.inl below
    by_cases above : tube.pivot.upper < pivot
    · exact Or.inr above
    have within : tube.pivot.Contains pivot :=
      ⟨Arithmetic.le_of_not_gt_direct below, Arithmetic.le_of_not_gt_direct above⟩
    have physical : tube.box.Contains (point piece time pivot) := tubeBox_contains piece coordinates.1 within
    exact False.elim (clear (point_readback piece tag ▸ physical))
  have agreement := tube.affine_kept_iff clock windowInside
    (show window.Contains window.lower from ⟨le_rfl, window.valid⟩)
    (show window.Contains window.upper from ⟨window.valid, le_rfl⟩) firstInside lastInside part coordinates.2 outside
  dsimp only at agreement
  rw [forward, point_readback piece tag] at agreement
  exact agreement

/-- On the same original window tags, clipping and the affine filling differ only by the paid ribbon.

The two signed observations retain the same fine mesh and physical
source. The bound uses the content of this exact tube enlarged by the
mesh margin, with no requirement that a nonrational crossing be a tag.
-/
public theorem mask_sub_filled_le (clock : piece.Clock) (positive : 0 < window.width)
    (windowInside : window.Refines (clock.fullSpan piece)) (firstPivot lastPivot : Rational)
    (firstInside : tube.box.Contains (point piece window.lower firstPivot))
    (lastInside : tube.box.Contains (point piece window.upper lastPivot))
    {mesh : Mesh (tubeBox piece window (pivotSpan piece))} {density : Canonical → Rational}
    (original : Observation mesh density) {margin ceiling : Rational}
    (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (densityPaid : ∀ tag, (tubeBox piece window (pivotSpan piece)).Contains tag →
      Fraction.abs (density tag) ≤ ceiling) :
    Fraction.abs ((original.mask (fun tag => clipValue model tag ≤ 0)).total -
        (original.mask (filled piece window firstPivot lastPivot)).total) ≤
      boxContent (tube.box.enlarge margin marginNonnegative) * ceiling := by
  let actual (tag : Canonical) := clipValue model tag ≤ 0
  let filledSide := filled piece window firstPivot lastPivot
  let originals (_ : Fin 1) := actual
  let chords (_ : Fin 1) := filledSide
  let signs (_ : Fin 1) : Rational := 1
  let cover := [tube.box]
  have tagInside (sample : Sample density) (member : sample ∈ original.samples) :
      (tubeBox piece window (pivotSpan piece)).Contains sample.tag.point :=
    mesh.samples_tag_inside density sample (original.samples_eq ▸ member)
  have paid := original.signedMasks_compare_bounds originals signs chords signs cover marginNonnegative
    ceilingNonnegative fine (by
      intro sample member clear
      have separated := separated_of_meetsCover_false sample.box clear (List.Mem.head [])
      have outside : ¬ tube.box.Contains sample.tag.point := fun there =>
        separated.points_ne sample.tag.inside there rfl
      have same := tube.filled_iff_clip clock positive windowInside firstPivot lastPivot firstInside lastInside
        (tagInside sample member) outside
      change signedMembership (fun _ : Fin 1 => actual) signs sample.tag.point =
        signedMembership (fun _ : Fin 1 => filledSide) signs sample.tag.point
      rw [singleMembership, singleMembership]
      by_cases inOriginal : actual sample.tag.point
      · rw [ite_eq_left inOriginal, ite_eq_left (same.mp inOriginal)]
      · rw [ite_eq_right inOriginal, ite_eq_right (fun kept => inOriginal (same.mpr kept))]) (by
      intro sample member _
      dsimp only
      let delta := signedMembership originals signs sample.tag.point - signedMembership chords signs sample.tag.point
      have unit : Fraction.abs delta ≤ 1 := by
        unfold delta originals chords signs
        rw [singleMembership, singleMembership]
        have inUnit := Interval.Bounds.abs_sub_le_width (unitMembership actual sample.tag.point)
          (unitMembership filledSide sample.tag.point)
        exact inUnit.trans_eq (by decide +kernel)
      have densityBound : Fraction.abs sample.value ≤ ceiling := by
        rw [sample.value_eq]
        exact densityPaid sample.tag.point (tagInside sample member)
      have rect : Fraction.abs (delta * sample.value) ≤ ceiling := by
        rw [abs_mul_direct]
        exact (Arithmetic.mul_le_mul_direct unit densityBound (Arithmetic.abs_nonneg_direct _) zero_le_one).trans_eq
          (by ring1)
      have upper := (Basic.le_max_left _ _).trans rect
      have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans rect)
      rw [neg_neg] at lower
      exact ⟨lower, upper⟩)
  dsimp only at paid
  rw [singleSum (fun index => signs index * (original.mask (originals index)).total),
    singleSum (fun index => signs index * (original.mask (chords index)).total)] at paid
  change -((boxContent (tube.box.enlarge margin marginNonnegative) + 0) * ceiling) ≤
      (1 * (original.mask actual).total - 1 * (original.mask filledSide).total) ∧
    (1 * (original.mask actual).total - 1 * (original.mask filledSide).total) ≤
      (boxContent (tube.box.enlarge margin marginNonnegative) + 0) * ceiling at paid
  rw [one_mul, one_mul, add_zero] at paid
  have reverse := Arithmetic.neg_le_neg_direct paid.1
  rw [neg_neg] at reverse
  exact Basic.max_le paid.2 reverse

end Tube

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
