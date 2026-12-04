module
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Integration.Partition.Interval.Chain
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Cut crossings inside original directed sectors

Strict coordinate cells retain the same original path and normalization
samples. Positive orientation identifies their computed cut crossing with
the branch carry of those actual endpoint rays.
-/

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {parameter : Rational}

/-- A negative imaginary coordinate excludes the first half, including its positive-axis endpoint. -/
private theorem lower_of_im_negative (ray : Direction parameter) (negative : ray.value.im < 0) : ¬ ray.Upper := by
  intro upper
  rcases upper with positive | ⟨zero, _⟩
  · exact negative.not_ge positive.le
  · exact negative.ne zero

/-- A positive real coordinate and nonnegative imaginary coordinate belong to the included first half. -/
private theorem upper_of_real_positive (ray : Direction parameter) (realPositive : 0 < ray.value.re)
    (imaginaryNonnegative : 0 ≤ ray.value.im) : ray.Upper := by
  rcases lt_trichotomy ray.value.im 0 with negative | zero | positive
  · exact False.elim (negative.not_ge imaginaryNonnegative)
  · exact .inr ⟨zero, realPositive⟩
  · exact .inl positive

/-- Positive endpoint orientation rules out reverse cut order except a first-half crossing. -/
private theorem not_before_reverse (first last : Direction parameter) (oriented : 0 < Direction.cross first last)
    (noCrossing : ¬ (last.Upper ∧ ¬ first.Upper)) : ¬ Direction.Before last first := by
  intro reverse
  rcases reverse with crossing | ⟨_, positive⟩
  · exact noCrossing crossing
  · rewrite [Direction.cross_reverse] at positive
    have negative := Arithmetic.neg_lt_neg_direct oriented
    rewrite [show -(0 : Rational) = 0 by decide] at negative
    exact negative.not_ge positive.le

/-- A negative imaginary coordinate has cut indicator one. -/
public theorem indicator_of_negative {coordinate : Rational} (negative : coordinate < 0) :
    Cut.lowerIndicator (Sign.ofCoordinate coordinate) = 1 := by
  rewrite [Sign.ofCoordinate_of_neg negative]
  rfl

/-- A nonnegative imaginary coordinate has cut indicator zero, including the actual axis endpoint. -/
public theorem indicator_of_nonnegative {coordinate : Rational} (nonnegative : 0 ≤ coordinate) :
    Cut.lowerIndicator (Sign.ofCoordinate coordinate) = 0 := by
  unfold Sign.ofCoordinate
  rewrite [ite_eq_right nonnegative.not_gt]
  by_cases zero : coordinate = 0
  · rewrite [ite_eq_left zero]
    rfl
  · rewrite [ite_eq_right zero]
    rfl

/-- A right-half-plane cell with positive orientation reads the actual endpoint branch carry. -/
private theorem right_cell_crossing (first last : Direction parameter) (firstReal : 0 < first.value.re)
    (lastReal : 0 < last.value.re) (oriented : 0 < Direction.cross first last) :
    Cut.crossing .positive .zero (Sign.ofCoordinate first.value.im) (Sign.ofCoordinate last.value.im) =
      Direction.branchCarry first last := by
  change Cut.lowerIndicator (Sign.ofCoordinate first.value.im) -
    Cut.lowerIndicator (Sign.ofCoordinate last.value.im) = Direction.branchCarry first last
  by_cases firstNegative : first.value.im < 0
  · have firstLower := lower_of_im_negative first firstNegative
    by_cases lastNegative : last.value.im < 0
    · have lastLower := lower_of_im_negative last lastNegative
      rewrite [indicator_of_negative firstNegative, indicator_of_negative lastNegative,
        Direction.branchCarry_of_not_before first last
          (not_before_reverse first last oriented (fun crossing => lastLower crossing.1))]
      rfl
    · have lastNonnegative := Arithmetic.le_of_not_gt_direct lastNegative
      have lastUpper := upper_of_real_positive last lastReal lastNonnegative
      rewrite [indicator_of_negative firstNegative, indicator_of_nonnegative lastNonnegative,
        Direction.branchCarry_of_before first last (.inl ⟨lastUpper, firstLower⟩)]
      rfl
  · have firstNonnegative := Arithmetic.le_of_not_gt_direct firstNegative
    have firstUpper := upper_of_real_positive first firstReal firstNonnegative
    by_cases lastNegative : last.value.im < 0
    · have firstProduct := Arithmetic.mul_neg_of_pos_of_neg_direct firstReal lastNegative
      have secondProduct := Arithmetic.mul_nonneg_direct firstNonnegative lastReal.le
      have nonpositive : Direction.cross first last ≤ 0 :=
        Boundary.sub_nonpositive_iff.mpr (firstProduct.le.trans secondProduct)
      exact False.elim (oriented.not_ge nonpositive)
    · have lastNonnegative := Arithmetic.le_of_not_gt_direct lastNegative
      rewrite [indicator_of_nonnegative firstNonnegative, indicator_of_nonnegative lastNonnegative,
        Direction.branchCarry_of_not_before first last
          (not_before_reverse first last oriented (fun crossing => crossing.2 firstUpper))]
      rfl

/-- Positive products of imaginary coordinates keep both original rays in the same cut half. -/
private theorem same_half_of_imaginary_product (first last : Direction parameter)
    (positive : 0 < first.value.im * last.value.im) : first.Upper ↔ last.Upper := by
  have reversed : 0 < last.value.im * first.value.im := by
    rewrite [Fraction.mul_comm]
    exact positive
  rcases lt_trichotomy first.value.im 0 with negative | zero | positiveFirst
  · have lastNegative := Arithmetic.negative_of_mul_pos_right_neg reversed negative
    exact ⟨fun upper => False.elim (lower_of_im_negative first negative upper),
      fun upper => False.elim (lower_of_im_negative last lastNegative upper)⟩
  · rewrite [zero, Fraction.zero_mul] at positive
    exact False.elim (positive.ne rfl)
  · have lastPositive := Arithmetic.positive_of_mul_pos_right_pos reversed positiveFirst
    exact ⟨fun _ => .inl lastPositive, fun _ => .inl positiveFirst⟩

/-- A left-half-plane cell with positive orientation has no positive-axis cut crossing. -/
private theorem left_cell_carry (first last : Direction parameter) (firstReal : first.value.re < 0)
    (lastReal : last.value.re < 0) (oriented : 0 < Direction.cross first last) :
    Direction.branchCarry first last = 0 := by
  apply Direction.branchCarry_of_not_before first last
  apply not_before_reverse first last oriented
  intro crossing
  have firstImaginary := Direction.im_nonpos_of_lower first crossing.2
  have lastImaginary := Direction.im_nonneg_of_upper last crossing.1
  have firstProduct := Arithmetic.mul_le_mul_of_nonneg_right_direct firstReal.le lastImaginary
  rewrite [Fraction.zero_mul] at firstProduct
  have secondProduct := Arithmetic.mul_le_mul_of_nonpositive_right firstImaginary lastReal.le
  rewrite [Fraction.zero_mul] at secondProduct
  have nonpositive : Direction.cross first last ≤ 0 :=
    Boundary.sub_nonpositive_iff.mpr (firstProduct.trans secondProduct)
  exact oriented.not_ge nonpositive

/-- Positive original coordinate products remain positive after both actual positive sample normalizations. -/
private theorem normalized_product_positive {firstNorm lastNorm first last : Rational}
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (product : 0 < (firstNorm * first) * (lastNorm * last)) : 0 < first * last := by
  have regrouped : (firstNorm * first) * (lastNorm * last) = (firstNorm * lastNorm) * (first * last) := by
    ring1
  rewrite [regrouped] at product
  exact Arithmetic.pos_of_mul_pos_right_direct product
    (Arithmetic.mul_pos_direct firstPositive lastPositive).le

public section

namespace HalfPlane

/-- A strict original coordinate cell reads the branch carry of its same positively oriented endpoint samples.

The samples retain the original endpoint values and their positive L1 norms.
Strict whole-cell evidence supplies the endpoint sign agreement; no proposed
crossing count is an input.
-/
theorem crossings_branchCarry {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (first : Sample edge parameter interval.lower)
    (last : Sample edge parameter interval.upper) (oriented : 0 < Direction.cross first.direction last.direction) :
    cell.crossings = Direction.branchCarry first.direction last.direction := by
  cases cell with
  | imaginary certificate | imaginaryBound certificate =>
      have firstReading := congrArg Pair.im first.source_eq
      have lastReading := congrArg Pair.im last.source_eq
      change edge.imagPart.eval interval.lower = first.length * first.direction.value.im at firstReading
      change edge.imagPart.eval interval.upper = last.length * last.direction.value.im at lastReading
      have product := certificate.eval_mul_pos ⟨Basic.le_refl _, interval.valid⟩
        ⟨interval.valid, Basic.le_refl _⟩
      change 0 < edge.imagPart.eval interval.lower * edge.imagPart.eval interval.upper at product
      rewrite [firstReading, lastReading] at product
      have sameHalf := same_half_of_imaginary_product first.direction last.direction
        (normalized_product_positive first.positive last.positive product)
      exact (Direction.branchCarry_of_not_before first.direction last.direction
        (not_before_reverse first.direction last.direction oriented
          (fun crossing => crossing.2 (sameHalf.mpr crossing.1)))).symm
  | real certificate | realBound certificate =>
      have firstReading := congrArg Pair.re first.source_eq
      have lastReading := congrArg Pair.re last.source_eq
      change edge.realPart.eval interval.lower = first.length * first.direction.value.re at firstReading
      change edge.realPart.eval interval.upper = last.length * last.direction.value.re at lastReading
      have product := certificate.eval_mul_pos ⟨Basic.le_refl _, interval.valid⟩
        ⟨interval.valid, Basic.le_refl _⟩
      change 0 < edge.realPart.eval interval.lower * edge.realPart.eval interval.upper at product
      rewrite [firstReading, lastReading] at product
      have normalized := normalized_product_positive first.positive last.positive product
      have reversed : 0 < last.direction.value.re * first.direction.value.re := by
        rewrite [Fraction.mul_comm]
        exact normalized
      change Cut.crossing (Sign.ofCoordinate (edge.realPart.eval interval.lower)) .zero
        (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
        (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) = _
      rewrite [first.real_sign, first.imaginary_sign, last.imaginary_sign]
      rcases lt_trichotomy first.direction.value.re 0 with negative | zero | positive
      · have lastNegative := Arithmetic.negative_of_mul_pos_right_neg reversed negative
        rewrite [Sign.ofCoordinate_of_neg negative, left_cell_carry _ _ negative lastNegative oriented]
        rfl
      · rewrite [zero, Fraction.zero_mul] at normalized
        exact False.elim (normalized.ne rfl)
      · have lastPositive := Arithmetic.positive_of_mul_pos_right_pos reversed positive
        rewrite [Sign.ofCoordinate_of_pos positive]
        exact right_cell_crossing _ _ positive lastPositive oriented

/-- The SAME original strict cell reads the negative branch carry of its reversely oriented endpoint rays.

The actual endpoint normalization caches and whole-cell coordinate sign
are unchanged. Reversing only the geometric sector order derives the
signed crossing, including both axes and the half-open cut endpoints.
-/
theorem crossings_reverse_branchCarry {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval) (first : Sample edge parameter interval.lower)
    (last : Sample edge parameter interval.upper) (oriented : 0 < Direction.cross last.direction first.direction) :
    cell.crossings = -Direction.branchCarry last.direction first.direction := by
  cases cell with
  | imaginary certificate | imaginaryBound certificate =>
      have firstReading := congrArg Pair.im first.source_eq
      have lastReading := congrArg Pair.im last.source_eq
      change edge.imagPart.eval interval.lower = first.length * first.direction.value.im at firstReading
      change edge.imagPart.eval interval.upper = last.length * last.direction.value.im at lastReading
      have product := certificate.eval_mul_pos ⟨Basic.le_refl _, interval.valid⟩
        ⟨interval.valid, Basic.le_refl _⟩
      change 0 < edge.imagPart.eval interval.lower * edge.imagPart.eval interval.upper at product
      rewrite [firstReading, lastReading] at product
      have sameHalf := same_half_of_imaginary_product first.direction last.direction
        (normalized_product_positive first.positive last.positive product)
      have zero := Direction.branchCarry_of_not_before last.direction first.direction
        (not_before_reverse last.direction first.direction oriented
          (fun crossing => crossing.2 (sameHalf.mp crossing.1)))
      change (0 : Int) = -Direction.branchCarry last.direction first.direction
      rewrite [zero]
      rfl
  | real certificate | realBound certificate =>
      have firstReading := congrArg Pair.re first.source_eq
      have lastReading := congrArg Pair.re last.source_eq
      change edge.realPart.eval interval.lower = first.length * first.direction.value.re at firstReading
      change edge.realPart.eval interval.upper = last.length * last.direction.value.re at lastReading
      have product := certificate.eval_mul_pos ⟨Basic.le_refl _, interval.valid⟩
        ⟨interval.valid, Basic.le_refl _⟩
      change 0 < edge.realPart.eval interval.lower * edge.realPart.eval interval.upper at product
      rewrite [firstReading, lastReading] at product
      have normalized := normalized_product_positive first.positive last.positive product
      have reversed : 0 < last.direction.value.re * first.direction.value.re := by
        rewrite [Fraction.mul_comm]
        exact normalized
      change Cut.crossing (Sign.ofCoordinate (edge.realPart.eval interval.lower)) .zero
        (Sign.ofCoordinate (edge.imagPart.eval interval.lower))
        (Sign.ofCoordinate (edge.imagPart.eval interval.upper)) = _
      rewrite [first.real_sign, first.imaginary_sign, last.imaginary_sign]
      rcases lt_trichotomy first.direction.value.re 0 with negative | zero | positive
      · have lastNegative := Arithmetic.negative_of_mul_pos_right_neg reversed negative
        rewrite [Sign.ofCoordinate_of_neg negative,
          left_cell_carry last.direction first.direction lastNegative negative oriented]
        rfl
      · rewrite [zero, Fraction.zero_mul] at normalized
        exact False.elim (normalized.ne rfl)
      · have lastPositive := Arithmetic.positive_of_mul_pos_right_pos reversed positive
        rewrite [Sign.ofCoordinate_of_pos positive]
        have readback := right_cell_crossing last.direction first.direction lastPositive positive oriented
        change Cut.lowerIndicator (Sign.ofCoordinate first.direction.value.im) -
          Cut.lowerIndicator (Sign.ofCoordinate last.direction.value.im) = _
        change Cut.lowerIndicator (Sign.ofCoordinate last.direction.value.im) -
          Cut.lowerIndicator (Sign.ofCoordinate first.direction.value.im) = _ at readback
        omega0

end HalfPlane

/-- Every increasing pair of original path parameters advances in one positive sector based at the same original ray.

The quantification includes the actual normalization samples, whose defining
equations retain the original polynomial values. The first ray may equal the
base; every later pair has the specified positive cyclic orientation.
-/
@[expose] def SectorSteps (edge : PolynomialEdge) (interval : Interval.Bounds) (base : Direction parameter) : Prop :=
  ∀ {firstTime lastTime : Rational} (first : Sample edge parameter firstTime) (last : Sample edge parameter lastTime),
    interval.Contains firstTime → interval.Contains lastTime → firstTime < lastTime →
      0 < Direction.cross first.direction last.direction ∧
        (first.direction = base ∨ Direction.Cyclic base first.direction last.direction)

/-- Every increasing original parameter pair stays in one reversely oriented sector based at its final ray.

The same actual samples retain the original polynomial values. Sector
orientation is read from the later ray to the earlier ray; neither a
crossing count nor a complete winding is supplied as an assumption.
-/
@[expose] def ReverseSectorSteps (edge : PolynomialEdge) (interval : Interval.Bounds)
    (base : Direction parameter) : Prop :=
  ∀ {firstTime lastTime : Rational} (first : Sample edge parameter firstTime) (last : Sample edge parameter lastTime),
    interval.Contains firstTime → interval.Contains lastTime → firstTime < lastTime →
      0 < Direction.cross last.direction first.direction ∧
        (last.direction = base ∨ Direction.Cyclic base last.direction first.direction)

/-- Two actual samples of one oriented affine image inherit its genuine increasing determinant. -/
private theorem segment_sample_cross {firstEdge secondEdge : PolynomialEdge} {firstTime secondTime : Rational}
    (first : Sample firstEdge parameter firstTime) (second : Sample secondEdge parameter secondTime)
    (start finish : Pair Rational parameter) (firstCoordinate secondCoordinate : Rational)
    (firstValue : value firstEdge parameter firstTime =
      ⟨start.re + firstCoordinate * (finish.re - start.re), start.im + firstCoordinate * (finish.im - start.im)⟩)
    (secondValue : value secondEdge parameter secondTime =
      ⟨start.re + secondCoordinate * (finish.re - start.re), start.im + secondCoordinate * (finish.im - start.im)⟩)
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    (ordered : firstCoordinate < secondCoordinate) : 0 < Direction.cross first.direction second.direction := by
  have determinant :
      (value firstEdge parameter firstTime).re * (value secondEdge parameter secondTime).im -
          (value firstEdge parameter firstTime).im * (value secondEdge parameter secondTime).re =
        (secondCoordinate - firstCoordinate) * (start.re * finish.im - start.im * finish.re) := by
    rewrite [firstValue, secondValue]
    ring1
  have positive := (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) oriented).trans_eq
    (determinant.symm.trans (first.cross_source_eq second))
  exact Arithmetic.pos_of_mul_pos_right_direct positive
    (Arithmetic.mul_pos_direct first.positive second.positive).le

/-- The affine segment image at zero is its same supplied initial point. -/
private theorem segment_zero (start finish : Pair Rational parameter) :
    start = ⟨start.re + (0 : Rational) * (finish.re - start.re),
      start.im + (0 : Rational) * (finish.im - start.im)⟩ := by
  have scalar (first last : Rational) : first = first + 0 * (last - first) := by ring1
  exact Pair.ext (scalar _ _) (scalar _ _)

namespace SectorSteps

/-- Actual increasing coordinates on an oriented segment derive a whole-path positive sector.

The supplied base sample retains the true initial segment point. Every
original path value is its stated affine image, with nonnegative and
strictly increasing segment coordinates on the actual interval. These
geometric inequalities imply sector order, including the initial axis.
-/
theorem of_segment {baseEdge edge : PolynomialEdge} {baseTime : Rational} {interval : Interval.Bounds}
    (base : Sample baseEdge parameter baseTime) (start finish : Pair Rational parameter)
    (baseValue : value baseEdge parameter baseTime = start)
    (oriented : 0 < start.re * finish.im - start.im * finish.re) (coordinate : Rational → Rational)
    (values : ∀ time, interval.Contains time → value edge parameter time =
      ⟨start.re + coordinate time * (finish.re - start.re), start.im + coordinate time * (finish.im - start.im)⟩)
    (nonnegative : ∀ time, interval.Contains time → 0 ≤ coordinate time)
    (increasing : ∀ first last, interval.Contains first → interval.Contains last → first < last →
      coordinate first < coordinate last) : SectorSteps edge interval base.direction := by
  intro firstTime lastTime first last firstInside lastInside ordered
  have step := segment_sample_cross first last start finish (coordinate firstTime) (coordinate lastTime)
    (values firstTime firstInside) (values lastTime lastInside) oriented
    (increasing firstTime lastTime firstInside lastInside ordered)
  refine ⟨step, ?_⟩
  have coordinateNonnegative := nonnegative firstTime firstInside
  rcases lt_trichotomy (coordinate firstTime) 0 with negative | zero | positive
  · exact False.elim (negative.not_ge coordinateNonnegative)
  · have firstValue := values firstTime firstInside
    rewrite [zero] at firstValue
    exact .inl (Sample.direction_eq_of_source_eq first base
      (firstValue.trans (baseValue.trans (segment_zero start finish)).symm))
  · exact .inr (.inl ⟨segment_sample_cross base first start finish 0 (coordinate firstTime)
      (baseValue.trans (segment_zero start finish)) (values firstTime firstInside) oriented positive, step⟩)

end SectorSteps

namespace ReverseSectorSteps

/-- Actual decreasing coordinates on the same oriented segment derive a whole-path reverse sector.

The original samples and intervals stay retained. Nonnegative coordinates
and the true strict decrease reverse every determinant while keeping the
same geometric base and its exact endpoint phase.
-/
theorem of_segment {baseEdge edge : PolynomialEdge} {baseTime : Rational} {interval : Interval.Bounds}
    (base : Sample baseEdge parameter baseTime) (start finish : Pair Rational parameter)
    (baseValue : value baseEdge parameter baseTime = start)
    (oriented : 0 < start.re * finish.im - start.im * finish.re) (coordinate : Rational → Rational)
    (values : ∀ time, interval.Contains time → value edge parameter time =
      ⟨start.re + coordinate time * (finish.re - start.re), start.im + coordinate time * (finish.im - start.im)⟩)
    (nonnegative : ∀ time, interval.Contains time → 0 ≤ coordinate time)
    (decreasing : ∀ first last, interval.Contains first → interval.Contains last → first < last →
      coordinate last < coordinate first) : ReverseSectorSteps edge interval base.direction := by
  intro firstTime lastTime first last firstInside lastInside ordered
  have step := segment_sample_cross last first start finish (coordinate lastTime) (coordinate firstTime)
    (values lastTime lastInside) (values firstTime firstInside) oriented
    (decreasing firstTime lastTime firstInside lastInside ordered)
  refine ⟨step, ?_⟩
  have coordinateNonnegative := nonnegative lastTime lastInside
  rcases lt_trichotomy (coordinate lastTime) 0 with negative | zero | positive
  · exact False.elim (negative.not_ge coordinateNonnegative)
  · have lastValue := values lastTime lastInside
    rewrite [zero] at lastValue
    exact .inl (Sample.direction_eq_of_source_eq last base
      (lastValue.trans (baseValue.trans (segment_zero start finish)).symm))
  · exact .inr (.inl ⟨segment_sample_cross base last start finish 0 (coordinate lastTime)
      (baseValue.trans (segment_zero start finish)) (values lastTime lastInside) oriented positive, step⟩)

end ReverseSectorSteps

namespace Cover

/-- A whole original path advancing inside one positive sector telescopes its computed cut crossings.

Every retained cell contributes its actual endpoint branch carry. The same
original midpoint normalization connects both children, so their counts
cancel at each retained split.
-/
theorem crossings_sector {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (first : Sample edge parameter interval.lower)
    (last : Sample edge parameter interval.upper) (base : Direction parameter)
    (proper : interval.lower < interval.upper) (sector : SectorSteps edge interval base) :
    cover.crossings = Direction.branchCarry base last.direction - Direction.branchCarry base first.direction := by
  induction cover with
  | cell cell =>
      have step := sector first last ⟨Basic.le_refl _, proper.le⟩ ⟨proper.le, Basic.le_refl _⟩ proper
      have readback := cell.crossings_branchCarry first last step.1
      rcases step.2 with initial | oriented
      · rewrite [initial] at readback ⊢
        have zero := Direction.branchCarry_of_not_before base base (Direction.before_irrefl base)
        rewrite [zero]
        exact readback.trans (by omega0)
      · exact readback.trans (Direction.branchCarry_telescope base first.direction last.direction oriented)
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      let middle := Sample.ofCover (.split cut afterStart beforeStop left right) parameter cut
        ⟨afterStart.le, beforeStop.le⟩
      have leftSector : SectorSteps edge ⟨interval.lower, cut, afterStart.le⟩ base := by
        intro firstTime lastTime first last firstInside lastInside ordered
        exact sector first last ⟨firstInside.1, firstInside.2.trans beforeStop.le⟩
          ⟨lastInside.1, lastInside.2.trans beforeStop.le⟩ ordered
      have rightSector : SectorSteps edge ⟨cut, interval.upper, beforeStop.le⟩ base := by
        intro firstTime lastTime first last firstInside lastInside ordered
        exact sector first last ⟨afterStart.le.trans firstInside.1, firstInside.2⟩
          ⟨afterStart.le.trans lastInside.1, lastInside.2⟩ ordered
      have leftCount := leftIH first middle afterStart leftSector
      have rightCount := rightIH middle last beforeStop rightSector
      change left.crossings + right.crossings = _
      rewrite [leftCount, rightCount]
      omega0

/-- The SAME original cover telescopes its true reverse-sector crossings through its actual retained cuts.

Every original cell contributes its negative endpoint carry. Structural
induction uses the same midpoint value on both child intervals, so the
signed terms cancel without rebuilding a cover or a scanner.
-/
theorem crossings_reverse_sector {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval) (first : Sample edge parameter interval.lower)
    (last : Sample edge parameter interval.upper) (base : Direction parameter)
    (proper : interval.lower < interval.upper) (sector : ReverseSectorSteps edge interval base) :
    cover.crossings = Direction.branchCarry base last.direction - Direction.branchCarry base first.direction := by
  induction cover with
  | cell cell =>
      change cell.crossings = _
      have step := sector first last ⟨Basic.le_refl _, proper.le⟩ ⟨proper.le, Basic.le_refl _⟩ proper
      have readback := cell.crossings_reverse_branchCarry first last step.1
      rcases step.2 with terminal | oriented
      · rewrite [terminal] at readback ⊢
        have zero := Direction.branchCarry_of_not_before base base (Direction.before_irrefl base)
        rewrite [zero]
        exact readback.trans (by omega0)
      · have telescoped := Direction.branchCarry_telescope base last.direction first.direction oriented
        omega0
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      let middle := Sample.ofCover (.split cut afterStart beforeStop left right) parameter cut
        ⟨afterStart.le, beforeStop.le⟩
      have leftSector : ReverseSectorSteps edge ⟨interval.lower, cut, afterStart.le⟩ base := by
        intro firstTime lastTime first last firstInside lastInside ordered
        exact sector first last ⟨firstInside.1, firstInside.2.trans beforeStop.le⟩
          ⟨lastInside.1, lastInside.2.trans beforeStop.le⟩ ordered
      have rightSector : ReverseSectorSteps edge ⟨cut, interval.upper, beforeStop.le⟩ base := by
        intro firstTime lastTime first last firstInside lastInside ordered
        exact sector first last ⟨afterStart.le.trans firstInside.1, firstInside.2⟩
          ⟨afterStart.le.trans lastInside.1, lastInside.2⟩ ordered
      have leftCount := leftIH first middle afterStart leftSector
      have rightCount := rightIH middle last beforeStop rightSector
      change left.crossings + right.crossings = _
      rewrite [leftCount, rightCount]
      omega0

end Cover

namespace Traversal

/-- The actual original positive-sector path has the canonical positive endpoint turn with no extra complete winding.

The cover's computed crossing sum, actual endpoint normalization caches and
the carry of their retained product all enter the proof. Endpoint direction
agreement alone does not establish the conclusion.
-/
theorem turn_of_sector {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval) (proper : interval.lower < interval.upper)
    (sector : SectorSteps edge interval path.initial.direction) :
    path.turn = Lifted.positiveTurn path.positive
      (Direction.multiply path.positive path.initial.direction.conjugate path.terminal.direction) := by
  let increment := Direction.multiply path.positive path.initial.direction.conjugate path.terminal.direction
  have product_eq : Direction.multiply path.positive path.initial.direction increment = path.terminal.direction := by
    change Direction.multiply path.positive path.initial.direction
      (Direction.multiply path.positive path.initial.direction.conjugate path.terminal.direction) = _
    rewrite [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply]
    rfl
  have count := path.cover.crossings_sector path.initial path.terminal path.initial.direction proper sector
  have zero := Direction.branchCarry_of_not_before path.initial.direction path.initial.direction
    (Direction.before_irrefl path.initial.direction)
  rewrite [zero, ← path.crossings_eq] at count
  have crossings : path.crossings = Direction.branchCarry path.initial.direction path.terminal.direction := by
    omega0
  apply Lifted.compose_left_cancel (Lifted.positiveTurn path.positive path.initial.direction)
  apply path.initial_compose_turn.trans
  apply Lifted.ext
  · change Direction.multiply path.positive path.terminal.direction Direction.one =
      Direction.multiply path.positive path.initial.direction increment
    exact (Direction.multiply_one path.positive _).trans product_eq.symm
  · change 0 + path.crossings + Direction.carry path.positive path.terminal.direction Direction.one =
      0 + 0 + Direction.carry path.positive path.initial.direction increment
    rewrite [Direction.carry_one_right, Direction.carry_of_product path.positive
      path.initial.direction increment path.terminal.direction product_eq.symm, crossings]
    omega0

/-- A genuine reverse-sector original path has the inverse canonical endpoint turn with its full signed winding.

The retained cover derives the negative branch carry, while the actual
endpoint samples retain the original normalization. Their full lifted
equations identify the inverse turn without discarding any cut term.
-/
theorem turn_of_reverse_sector {edge : PolynomialEdge} {interval : Interval.Bounds}
    (path : Traversal edge parameter interval) (proper : interval.lower < interval.upper)
    (sector : ReverseSectorSteps edge interval path.terminal.direction) :
    path.turn = (Lifted.positiveTurn path.positive
      (Direction.multiply path.positive path.terminal.direction.conjugate path.initial.direction)).inverse := by
  let increment := Direction.multiply path.positive path.terminal.direction.conjugate path.initial.direction
  let reverseTurn := Lifted.positiveTurn path.positive increment
  have product_eq : Direction.multiply path.positive path.terminal.direction increment = path.initial.direction := by
    change Direction.multiply path.positive path.terminal.direction
      (Direction.multiply path.positive path.terminal.direction.conjugate path.initial.direction) = _
    rewrite [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply]
    rfl
  have count := path.cover.crossings_reverse_sector path.initial path.terminal path.terminal.direction proper sector
  have zero := Direction.branchCarry_of_not_before path.terminal.direction path.terminal.direction
    (Direction.before_irrefl path.terminal.direction)
  rewrite [zero, ← path.crossings_eq] at count
  have crossings : path.crossings = -Direction.branchCarry path.terminal.direction path.initial.direction := by
    omega0
  apply Lifted.compose_right_cancel _ _ reverseTurn
  rewrite [Lifted.inverse_compose]
  apply Lifted.compose_left_cancel (Lifted.positiveTurn path.positive path.initial.direction)
  rewrite [← Lifted.compose_assoc, path.initial_compose_turn, Lifted.compose_zero]
  rewrite [Lifted.compose_assoc, Lifted.compose_comm (Lifted.integerTurns path.positive path.crossings) reverseTurn,
    ← Lifted.compose_assoc]
  apply Lifted.ext
  · change Direction.multiply path.positive
      (Direction.multiply path.positive path.terminal.direction increment) Direction.one = path.initial.direction
    exact (Direction.multiply_one path.positive _).trans product_eq
  · change (0 + 0 + Direction.carry path.positive path.terminal.direction increment) + path.crossings +
      Direction.carry path.positive (Direction.multiply path.positive path.terminal.direction increment)
        Direction.one = 0
    rewrite [Direction.carry_one_right, Direction.carry_of_product path.positive
      path.terminal.direction increment path.initial.direction product_eq.symm, crossings]
    omega0

end Traversal

namespace Winding.Comparison

/-- True forward or reverse sectors cancel the complete turn of the same signed closed occurrence word. -/
private theorem signed_sector_turns_zero {count : Nat} (positive : 0 < parameter)
    (edges : Fin count → PolynomialEdge) (comparisons : ∀ index, Comparison (edges index) parameter)
    (reversed : Fin count → Bool) (base : Direction parameter)
    (proper : ∀ index, (comparisons index).interval.lower < (comparisons index).interval.upper)
    (geometric : ∀ index,
      SectorSteps (edges index) (comparisons index).interval base ∨
        ReverseSectorSteps (edges index) (comparisons index).interval base)
    (pairing : Bijection count count)
    (endpoints : ∀ index,
      (if reversed index then value (edges index) parameter (comparisons index).interval.upper
        else value (edges index) parameter (comparisons index).interval.lower) =
      (if reversed (pairing.forward index) then
          value (edges (pairing.forward index)) parameter (comparisons (pairing.forward index)).interval.lower
        else value (edges (pairing.forward index)) parameter (comparisons (pairing.forward index)).interval.upper)) :
    Lifted.sum positive (fun index =>
      if reversed index then (comparisons index).traversal.turn.inverse else (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = Lifted.zero positive := by
  let indices := List.ofFn (fun index : Fin count => index)
  let initialDirection := fun index => if reversed index then (comparisons index).traversal.terminal.direction
    else (comparisons index).traversal.initial.direction
  let terminalDirection := fun index => if reversed index then (comparisons index).traversal.initial.direction
    else (comparisons index).traversal.terminal.direction
  let turns := fun index => if reversed index then (comparisons index).traversal.turn.inverse
    else (comparisons index).traversal.turn
  have directions (index : Fin count) : initialDirection index = terminalDirection (pairing.forward index) := by
    dsimp only [initialDirection, terminalDirection]
    have actual := endpoints index
    cases first : reversed index with
    | false =>
        cases last : reversed (pairing.forward index) with
        | false =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.initial
              (comparisons (pairing.forward index)).traversal.terminal actual
        | true =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.initial
              (comparisons (pairing.forward index)).traversal.initial actual
    | true =>
        cases last : reversed (pairing.forward index) with
        | false =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.terminal
              (comparisons (pairing.forward index)).traversal.terminal actual
        | true =>
            rewrite [first, last] at actual
            exact Sample.direction_eq_of_source_eq (comparisons index).traversal.terminal
              (comparisons (pairing.forward index)).traversal.initial actual
  have telescope (selected : Direction parameter → Lifted parameter)
      (reading : ∀ index, (comparisons index).traversal.turn =
        Lifted.compose (selected (comparisons index).traversal.initial.direction).inverse
          (selected (comparisons index).traversal.terminal.direction)) :
      Lifted.sum positive turns indices = Lifted.zero positive := by
    have signedReading (index : Fin count) : turns index =
        Lifted.compose (selected (initialDirection index)).inverse (selected (terminalDirection index)) := by
      dsimp only [turns, initialDirection, terminalDirection]
      cases original : reversed index with
      | false => exact reading index
      | true =>
          exact (congrArg Lifted.inverse (reading index)).trans (by
            rewrite [Lifted.inverse_compose_eq, Lifted.inverse_inverse]
            exact Lifted.compose_comm _ _)
    have observe (values : Fin count → Lifted parameter) :
        Lifted.sum positive id (List.ofFn values) = Lifted.sum positive values indices := by
      have word := OfFn.Basic.map_ofFn (function := fun index : Fin count => index) (transform := values)
      exact (congrArg (Lifted.sum positive id) word.symm).trans (Lifted.sum_map positive id values indices)
    let terminal := fun index => selected (terminalDirection index)
    have ordered := Lifted.sum_permutation positive id (Bijection.ofFn_perm pairing terminal)
    have permuted := (observe (fun index => terminal (pairing.forward index))).symm.trans
      (ordered.trans (observe terminal))
    have initialReading := Lifted.sum_congr positive indices (fun index => selected (initialDirection index))
      (fun index => terminal (pairing.forward index)) (fun index _ => congrArg selected (directions index))
    have same := initialReading.trans permuted
    have all := (Lifted.sum_congr positive indices turns
      (fun index => Lifted.compose (selected (initialDirection index)).inverse (selected (terminalDirection index)))
      (fun index _ => signedReading index)).trans
      (Lifted.sum_compose positive (fun index => (selected (initialDirection index)).inverse) terminal indices)
    have inverse := Lifted.inverse_sum positive (fun index => selected (initialDirection index)) indices
    rewrite [← inverse, same] at all
    exact all.trans (Lifted.inverse_compose _)
  let phase := fun direction : Direction parameter => Direction.branchCarry base direction
  let selected := fun direction => Lifted.compose (Lifted.positiveTurn positive direction)
    (Lifted.integerTurns positive (phase direction))
  apply telescope selected
  intro index
  have count : (comparisons index).traversal.crossings =
      phase (comparisons index).traversal.terminal.direction -
        phase (comparisons index).traversal.initial.direction := by
    rcases geometric index with forward | backward
    · exact (comparisons index).traversal.crossings_eq.trans
        ((comparisons index).traversal.cover.crossings_sector
          (comparisons index).traversal.initial (comparisons index).traversal.terminal base (proper index) forward)
    · exact (comparisons index).traversal.crossings_eq.trans
        ((comparisons index).traversal.cover.crossings_reverse_sector
          (comparisons index).traversal.initial (comparisons index).traversal.terminal base (proper index) backward)
  have countReading : -phase (comparisons index).traversal.initial.direction +
      phase (comparisons index).traversal.terminal.direction = (comparisons index).traversal.crossings := by
    omega0
  symm
  change Lifted.compose
    (Lifted.compose (Lifted.positiveTurn positive (comparisons index).traversal.initial.direction)
      (Lifted.integerTurns positive (phase (comparisons index).traversal.initial.direction))).inverse
    (Lifted.compose (Lifted.positiveTurn positive (comparisons index).traversal.terminal.direction)
      (Lifted.integerTurns positive (phase (comparisons index).traversal.terminal.direction))) = _
  rewrite [Lifted.inverse_compose_eq, Lifted.inverse_integerTurns, Lifted.compose_interchange,
    Lifted.integerTurns_compose, countReading]
  rfl

/-- A signed whole traversal and its original sector word telescope through the same actual endpoint chain.

Every original cover and normalization sample stays supplied. Whole-path
forward or reverse sector inequalities derive the actual cut potentials;
the ordered endpoint chain then cancels them and preserves the full lift,
including axis endpoints and the signed winding.
-/
private theorem sector_chain {count : Nat} {wholeEdge : PolynomialEdge} (positive : 0 < parameter)
    (reversedWhole : Bool) (whole : Comparison wholeEdge parameter) (edges : Fin count → PolynomialEdge)
    (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (List.ofFn intervals))
    (position : Rational → Pair Rational parameter)
    (wholeInitial : (if reversedWhole then value wholeEdge parameter whole.interval.upper
      else value wholeEdge parameter whole.interval.lower) = position start)
    (wholeTerminal : (if reversedWhole then value wholeEdge parameter whole.interval.lower
      else value wholeEdge parameter whole.interval.upper) = position finish)
    (pieceInitial : ∀ index, value (edges index) parameter (comparisons index).interval.lower =
      position (intervals index).start)
    (pieceTerminal : ∀ index, value (edges index) parameter (comparisons index).interval.upper =
      position (intervals index).finish)
    (base : Direction parameter) (wholeProper : whole.interval.lower < whole.interval.upper)
    (pieceProper : ∀ index, (comparisons index).interval.lower < (comparisons index).interval.upper)
    (wholeSector : SectorSteps wholeEdge whole.interval base ∨ ReverseSectorSteps wholeEdge whole.interval base)
    (pieceSector : ∀ index, SectorSteps (edges index) (comparisons index).interval base ∨
      ReverseSectorSteps (edges index) (comparisons index).interval base) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) =
        (if reversedWhole then whole.traversal.turn.inverse else whole.traversal.turn) := by
  let firstValue : Fin (count + 1) → Pair Rational parameter :=
    Fin.cases (if reversedWhole then value wholeEdge parameter whole.interval.lower
      else value wholeEdge parameter whole.interval.upper)
      (fun index => value (edges index) parameter (comparisons index).interval.lower)
  let lastValue : Fin (count + 1) → Pair Rational parameter :=
    Fin.cases (if reversedWhole then value wholeEdge parameter whole.interval.upper
      else value wholeEdge parameter whole.interval.lower)
      (fun index => value (edges index) parameter (comparisons index).interval.upper)
  have firstList : List.ofFn firstValue = position finish ::
      (List.ofFn intervals).map (fun interval => position interval.start) := by
    rewrite [OfFn.Basic.ofFn_succ]
    apply congrArg₂ List.cons wholeTerminal
    exact (OfFn.Basic.ofFn_congr pieceInitial).trans
      (OfFn.Basic.map_ofFn (function := intervals) (transform := fun interval => position interval.start)).symm
  have lastList : List.ofFn lastValue = position start ::
      (List.ofFn intervals).map (fun interval => position interval.finish) := by
    rewrite [OfFn.Basic.ofFn_succ]
    apply congrArg₂ List.cons wholeInitial
    exact (OfFn.Basic.ofFn_congr pieceTerminal).trans
      (OfFn.Basic.map_ofFn (function := intervals) (transform := fun interval => position interval.finish)).symm
  have ordering : List.Perm (List.ofFn firstValue) (List.ofFn lastValue) := by
    rewrite [firstList, lastList]
    exact Permutation.symm (chain.endpoint_permutation position)
  let original := Permutation.bijection (List.ofFn firstValue) (List.ofFn lastValue) ordering
  have firstLength : (List.ofFn firstValue).length = count + 1 := OfFn.Basic.length_ofFn
  have lastLength : (List.ofFn lastValue).length = count + 1 := OfFn.Basic.length_ofFn
  let pairing : Bijection (count + 1) (count + 1) :=
    Bijection.comp (Bijection.cast lastLength) (Bijection.comp original (Bijection.cast firstLength.symm))
  have forward (index : Fin (count + 1)) : pairing.forward index =
      Fin.cast lastLength (original.forward (Fin.cast firstLength.symm index)) := by
    dsimp only [pairing, Bijection.comp]
    rewrite [Bijection.cast_forward, Bijection.cast_forward]
    rfl
  have matching (index : Fin (count + 1)) : firstValue index = lastValue (pairing.forward index) := by
    let source := Fin.cast firstLength.symm index
    let target := original.forward source
    have actual := Permutation.bijection_value (List.ofFn firstValue) (List.ofFn lastValue) ordering source
    have first := OfFn.Basic.getElem_ofFn firstValue index source.isLt
    have last := OfFn.Basic.getElem_ofFn lastValue (Fin.cast lastLength target) target.isLt
    exact first.symm.trans (actual.symm.trans (last.trans (congrArg lastValue (forward index).symm)))
  let allEdges : Fin (count + 1) → PolynomialEdge := Fin.cases wholeEdge edges
  let allComparisons : ∀ index, Comparison (allEdges index) parameter :=
    fun index => Fin.cases (motive := fun index => Comparison (allEdges index) parameter) whole comparisons index
  let reversed : Fin (count + 1) → Bool := Fin.cases (!reversedWhole) (fun _ => false)
  have starts (index : Fin (count + 1)) :
      (if reversed index then value (allEdges index) parameter (allComparisons index).interval.upper
        else value (allEdges index) parameter (allComparisons index).interval.lower) = firstValue index := by
    refine Fin.cases ?_ (fun _ => rfl) index
    cases reversedWhole <;> rfl
  have stops (index : Fin (count + 1)) :
      (if reversed index then value (allEdges index) parameter (allComparisons index).interval.lower
        else value (allEdges index) parameter (allComparisons index).interval.upper) = lastValue index := by
    refine Fin.cases ?_ (fun _ => rfl) index
    cases reversedWhole <;> rfl
  have proper : ∀ index, (allComparisons index).interval.lower < (allComparisons index).interval.upper :=
    fun index => Fin.cases wholeProper pieceProper index
  have geometric : ∀ index,
      SectorSteps (allEdges index) (allComparisons index).interval base ∨
        ReverseSectorSteps (allEdges index) (allComparisons index).interval base :=
    fun index => Fin.cases wholeSector pieceSector index
  have entire := signed_sector_turns_zero positive allEdges allComparisons reversed base proper geometric pairing
    (fun index => (starts index).trans ((matching index).trans (stops (pairing.forward index)).symm))
  let signedTurn := fun index =>
    if reversed index then (allComparisons index).traversal.turn.inverse else (allComparisons index).traversal.turn
  let target := if reversedWhole then whole.traversal.turn.inverse else whole.traversal.turn
  have head : (if (!reversedWhole) then whole.traversal.turn.inverse else whole.traversal.turn) =
      target.inverse := by
    cases reversedWhole with
    | false => rfl
    | true => exact (Lifted.inverse_inverse whole.traversal.turn).symm
  have shape : Lifted.sum positive signedTurn (List.ofFn (fun index : Fin (count + 1) => index)) =
      Lifted.compose target.inverse
        (Lifted.sum positive (fun index => (comparisons index).traversal.turn)
          (List.ofFn (fun index : Fin count => index))) := by
    rewrite [OfFn.Basic.ofFn_succ]
    change Lifted.compose (if (!reversedWhole) then whole.traversal.turn.inverse else whole.traversal.turn)
      (Lifted.sum positive signedTurn (List.ofFn (fun index : Fin count => index.succ))) = _
    apply congrArg₂ Lifted.compose head
    have word := OfFn.Basic.map_ofFn (function := fun index : Fin count => index) (transform := Fin.succ)
    exact (congrArg (Lifted.sum positive signedTurn) word.symm).trans
      (Lifted.sum_map positive signedTurn Fin.succ (List.ofFn (fun index : Fin count => index)))
  apply Lifted.compose_left_cancel target.inverse
  exact (shape.symm.trans entire).trans (Lifted.inverse_compose target).symm

/-- Independent whole and piece scans in one actual sector agree through their genuine endpoint chain.

Every original cover and normalization sample stays supplied. Whole-path
forward or reverse sector inequalities derive the actual cut potentials;
the ordered endpoint chain then cancels them and preserves the full lift,
including axis endpoints and the signed winding.
-/
theorem sum_turns_eq_of_sector_chain {count : Nat} {wholeEdge : PolynomialEdge} (positive : 0 < parameter)
    (whole : Comparison wholeEdge parameter) (edges : Fin count → PolynomialEdge)
    (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (List.ofFn intervals))
    (position : Rational → Pair Rational parameter)
    (wholeInitial : value wholeEdge parameter whole.interval.lower = position start)
    (wholeTerminal : value wholeEdge parameter whole.interval.upper = position finish)
    (pieceInitial : ∀ index, value (edges index) parameter (comparisons index).interval.lower =
      position (intervals index).start)
    (pieceTerminal : ∀ index, value (edges index) parameter (comparisons index).interval.upper =
      position (intervals index).finish)
    (base : Direction parameter) (wholeProper : whole.interval.lower < whole.interval.upper)
    (pieceProper : ∀ index, (comparisons index).interval.lower < (comparisons index).interval.upper)
    (wholeSector : SectorSteps wholeEdge whole.interval base ∨ ReverseSectorSteps wholeEdge whole.interval base)
    (pieceSector : ∀ index, SectorSteps (edges index) (comparisons index).interval base ∨
      ReverseSectorSteps (edges index) (comparisons index).interval base) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = whole.traversal.turn :=
  sector_chain positive false whole edges comparisons intervals start finish chain position
    wholeInitial wholeTerminal pieceInitial pieceTerminal base wholeProper pieceProper wholeSector pieceSector

/-- Independent sector scans on a reversed endpoint chain equal the inverse of the same retained whole traversal.

Every actual cover remains supplied. Reversed endpoint meetings orient the
whole path oppositely; the same geometric sector potentials telescope all
included-cut phases without constructing a reversed scan.
-/
theorem sum_turns_eq_inverse_of_sector_chain {count : Nat} {wholeEdge : PolynomialEdge} (positive : 0 < parameter)
    (whole : Comparison wholeEdge parameter) (edges : Fin count → PolynomialEdge)
    (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (List.ofFn intervals))
    (position : Rational → Pair Rational parameter)
    (wholeInitial : value wholeEdge parameter whole.interval.upper = position start)
    (wholeTerminal : value wholeEdge parameter whole.interval.lower = position finish)
    (pieceInitial : ∀ index, value (edges index) parameter (comparisons index).interval.lower =
      position (intervals index).start)
    (pieceTerminal : ∀ index, value (edges index) parameter (comparisons index).interval.upper =
      position (intervals index).finish)
    (base : Direction parameter) (wholeProper : whole.interval.lower < whole.interval.upper)
    (pieceProper : ∀ index, (comparisons index).interval.lower < (comparisons index).interval.upper)
    (wholeSector : SectorSteps wholeEdge whole.interval base ∨ ReverseSectorSteps wholeEdge whole.interval base)
    (pieceSector : ∀ index, SectorSteps (edges index) (comparisons index).interval base ∨
      ReverseSectorSteps (edges index) (comparisons index).interval base) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = whole.traversal.turn.inverse :=
  sector_chain positive true whole edges comparisons intervals start finish chain position
    wholeInitial wholeTerminal pieceInitial pieceTerminal base wholeProper pieceProper wholeSector pieceSector

end Winding.Comparison

end

end Purelib.Geometry.Rational.Plane.Turn.Path

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Actual positive sample clearings preserve the strict order of two affine ray coordinates. -/
private theorem scaled_segment_sample_cross {parameter : Rational}
    {firstEdge secondEdge : PolynomialEdge} {firstTime secondTime : Rational}
    (first : Sample firstEdge parameter firstTime) (second : Sample secondEdge parameter secondTime)
    (start finish : Pair Rational parameter) (firstCoordinate secondCoordinate firstFactor secondFactor : Rational)
    (firstPositive : 0 < firstFactor) (secondPositive : 0 < secondFactor)
    (firstValue : value firstEdge parameter firstTime = Pair.scale firstFactor
      ⟨start.re + firstCoordinate * (finish.re - start.re), start.im + firstCoordinate * (finish.im - start.im)⟩)
    (secondValue : value secondEdge parameter secondTime = Pair.scale secondFactor
      ⟨start.re + secondCoordinate * (finish.re - start.re), start.im + secondCoordinate * (finish.im - start.im)⟩)
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    (ordered : firstCoordinate < secondCoordinate) : 0 < Direction.cross first.direction second.direction := by
  have determinant :
      (value firstEdge parameter firstTime).re * (value secondEdge parameter secondTime).im -
          (value firstEdge parameter firstTime).im * (value secondEdge parameter secondTime).re =
        (firstFactor * secondFactor) *
          ((secondCoordinate - firstCoordinate) * (start.re * finish.im - start.im * finish.re)) := by
    rewrite [firstValue, secondValue]
    dsimp only [Pair.scale]
    ring1
  have positive := (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct firstPositive secondPositive)
    (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) oriented)).trans_eq
      (determinant.symm.trans (first.cross_source_eq second))
  exact Arithmetic.pos_of_mul_pos_right_direct positive
    (Arithmetic.mul_pos_direct first.positive second.positive).le

namespace SectorSteps

/-- Pointwise positive original clearings preserve a genuinely increasing affine ray sector.

The original samples and their normalizations are retained. The clearing
may vary arbitrarily on the actual interval and needs no uniform floor;
its positivity at each original sample suffices for cyclic order. No new
sample normalization, cover or scan is constructed.
-/
theorem of_scaled_segment {parameter : Rational} {baseEdge edge : PolynomialEdge}
    {baseTime : Rational} {interval : Interval.Bounds}
    (base : Sample baseEdge parameter baseTime) (start finish : Pair Rational parameter)
    (baseFactor : Rational) (basePositive : 0 < baseFactor)
    (baseValue : value baseEdge parameter baseTime = Pair.scale baseFactor start)
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    (coordinate factor : Rational → Rational)
    (positive : ∀ time, interval.Contains time → 0 < factor time)
    (values : ∀ time, interval.Contains time → value edge parameter time = Pair.scale (factor time)
      ⟨start.re + coordinate time * (finish.re - start.re), start.im + coordinate time * (finish.im - start.im)⟩)
    (nonnegative : ∀ time, interval.Contains time → 0 ≤ coordinate time)
    (increasing : ∀ first last, interval.Contains first → interval.Contains last → first < last →
      coordinate first < coordinate last) : SectorSteps edge interval base.direction := by
  intro firstTime lastTime first last firstInside lastInside ordered
  have step := scaled_segment_sample_cross first last start finish (coordinate firstTime) (coordinate lastTime)
    (factor firstTime) (factor lastTime) (positive firstTime firstInside) (positive lastTime lastInside)
    (values firstTime firstInside) (values lastTime lastInside) oriented
    (increasing firstTime lastTime firstInside lastInside ordered)
  refine ⟨step, ?_⟩
  have coordinateNonnegative := nonnegative firstTime firstInside
  rcases lt_trichotomy (coordinate firstTime) 0 with negative | zero | firstPositive
  · exact False.elim (negative.not_ge coordinateNonnegative)
  · have firstValue := values firstTime firstInside
    rewrite [zero] at firstValue
    have atStart : value edge parameter firstTime = Pair.scale (factor firstTime) start :=
      firstValue.trans (by apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
    have ratioPositive := Field.div_pos_direct (positive firstTime firstInside) basePositive
    refine .inl (Sample.direction_eq_of_positive_scale base first (factor firstTime / baseFactor) ratioPositive ?_)
    rewrite [baseValue, Pair.scale_scale, Fraction.Field.div_mul_cancel_of_ne _ _ basePositive.ne']
    exact atStart
  · exact .inr (.inl ⟨scaled_segment_sample_cross base first start finish 0 (coordinate firstTime)
      baseFactor (factor firstTime) basePositive (positive firstTime firstInside)
      (baseValue.trans (congrArg (Pair.scale baseFactor) (segment_zero start finish)))
      (values firstTime firstInside) oriented firstPositive, step⟩)

end SectorSteps

end Purelib.Geometry.Rational.Plane.Turn.Path

end
