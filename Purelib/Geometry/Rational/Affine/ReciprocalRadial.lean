module

import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Geometry.Rational.Affine
public import Purelib.Data.Gaussian.Scale
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Reciprocal radial maps of rational affine source segments

The imaginary parameter selects the actual affine source before inversion.
The real parameter scales that reciprocal toward zero. The scalar readbacks
retain both supplied endpoints and the original two rational parameters.
-/

public section

namespace Purelib.Geometry.Rational.Affine.ReciprocalRadial

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Gaussian.Scale (scale)

/-- The affine source point on the original oriented boundary side. -/
@[expose] def source (first last : Basic.Canonical) (parameter : Rational) : Gaussian :=
  first + scale parameter (last - first)

/-- The radial scaling of the inverse of the actual affine source point.

The imaginary parameter selects the source point before inversion; the real parameter scales its inverse toward zero. -/
@[expose] def point (first last parameter : Basic.Canonical) : Gaussian :=
  scale parameter.re (source first last
    parameter.im)⁻¹

/-- The source parameterization is the affine line from the first endpoint with the original side displacement. -/
theorem source_eq_line (first last : Basic.Canonical) (parameter : Rational) :
    source first last parameter = Affine.line first
      (last - first) parameter := by
  apply Basic.ext
  · simp only [-eq_self, -iff_self, source, Affine.line,
      Basic.add_re, Basic.mul_re, Scale.scale_re,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]; ring1
  · simp only [-eq_self, -iff_self, source, Affine.line,
      Basic.add_im, Basic.mul_im, Scale.scale_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]; ring1

/-- At radial parameter one, the cap point is exactly the inverse of the original source point. -/
theorem outer (first last : Basic.Canonical) (parameter : Rational) :
    point first last ⟨1, parameter⟩ =
      (source first last parameter)⁻¹ := by
  change scale 1 (source first last parameter)⁻¹ =
    _
  apply Basic.ext <;> simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
    Fraction.Field.one_mul] <;> rfl

/-- A nonzero finite query in the reciprocal fan selects the dilated reciprocal fan or the original finite annulus.

The same source chord and radial parameter are retained. The reciprocal
case includes the common boundary. In the finite case the reciprocal of
the original radial factor is between one and the supplied dilation.
The nonzero query excludes radial zero, without replacing it by an apex.
-/
theorem point_dilation_cases (first last query : Gaussian) {factor radial time : Rational}
    (factorOne : 1 ≤ factor) (radialUnit : 0 ≤ radial ∧ radial ≤ 1)
    (queryNonzero : query ≠ 0) (reading : point first last ⟨radial, time⟩ = query⁻¹) :
    0 < radial ∧
      (((0 ≤ factor * radial ∧ factor * radial ≤ 1) ∧
        point (Cast.Path.ofCoordinate factor * first) (Cast.Path.ofCoordinate factor * last)
          ⟨factor * radial, time⟩ = query⁻¹) ∨
      ((1 ≤ 1 / radial ∧ 1 / radial ≤ factor) ∧
        query = Cast.Path.ofCoordinate (1 / radial) * source first last time)) := by
  have queryInverseNonzero : query⁻¹ ≠ 0 := Basic.Canonical.inv_ne_zero queryNonzero
  have zeroScale (value : Gaussian) : scale 0 value = 0 := by
    apply Basic.ext <;>
      simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
        Basic.zero_re, Basic.zero_im] <;> ring1
  have radialNonzero : radial ≠ 0 := by
    intro zero
    have vanished : point first last ⟨radial, time⟩ = 0 :=
      (congrArg (fun value : Rational => scale value (source first last time)⁻¹) zero).trans
        (zeroScale _)
    exact queryInverseNonzero (reading.symm.trans vanished)
  have radialPositive : 0 < radial :=
    ⟨radialUnit.1, fun reverse => radialNonzero
      (Fraction.Order.Basic.le_antisymm radial 0 reverse radialUnit.1)⟩
  have sourceNonzero : source first last time ≠ 0 := by
    intro zero
    have inverseZero : (source first last time)⁻¹ = 0 :=
      (congrArg (fun value : Gaussian => value⁻¹) zero).trans
        ((Data.Gaussian.Field.inv_eq 0).trans Data.Gaussian.Field.inv_zero)
    have vanished : point first last ⟨radial, time⟩ = 0 := by
      change scale radial (source first last time)⁻¹ = 0
      exact (congrArg (scale radial) inverseZero).trans (by
        apply Basic.ext <;>
          simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
            Basic.zero_re, Basic.zero_im] <;> ring1)
    exact queryInverseNonzero (reading.symm.trans vanished)
  have factorPositive : 0 < factor := (by decide : (0 : Rational) < 1).trans_le factorOne
  refine ⟨radialPositive, ?_⟩
  by_cases within : factor * radial ≤ 1
  · have sourceRead : source (Cast.Path.ofCoordinate factor * first)
        (Cast.Path.ofCoordinate factor * last) time = scale factor (source first last time) := by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, source, Basic.add_re, Basic.add_im,
          Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
          Cast.ofCoordinate_re, Cast.ofCoordinate_im, Scale.scale_re, Scale.scale_im] <;> ring1
    have inverseRead := (congrArg (fun value : Gaussian => value⁻¹) sourceRead).trans
      (Scale.inv_scale factor (source first last time) factorPositive.ne' sourceNonzero)
    have coefficient : (factor * radial) * factor⁻¹ = radial :=
      (show (factor * radial) * factor⁻¹ = radial * (factor * factor⁻¹) by ring1).trans
        ((congrArg (radial * ·) (Fraction.Field.mul_inv_cancel factor factorPositive.ne')).trans
          (Fraction.Field.mul_one_direct radial))
    have restored : point (Cast.Path.ofCoordinate factor * first) (Cast.Path.ofCoordinate factor * last)
        ⟨factor * radial, time⟩ = point first last ⟨radial, time⟩ :=
      (congrArg (scale (factor * radial)) inverseRead).trans
        ((Scale.scale_scale (factor * radial) factor⁻¹ (source first last time)⁻¹).trans
          (congrArg (fun value : Rational => scale value (source first last time)⁻¹) coefficient))
    exact Or.inl ⟨⟨Fraction.Order.Arithmetic.mul_nonneg_direct factorPositive.le radialUnit.1, within⟩,
      restored.trans reading⟩
  · have beyond : 1 < factor * radial := Fraction.Order.Arithmetic.lt_of_not_ge_direct within
    have lower : 1 ≤ 1 / radial := (Fraction.Order.Field.le_div_iff_pos radialPositive).mpr
      ((Fraction.Field.one_mul radial).trans_le radialUnit.2)
    have upper : 1 / radial ≤ factor := (Fraction.Order.Field.div_le_iff_pos radialPositive).mpr beyond.le
    have division : 1 / radial = radial⁻¹ :=
      (Fraction.Field.div_eq_mul_inv_direct 1 radial).trans (Fraction.Field.one_mul radial⁻¹)
    have inverseRead : (point first last ⟨radial, time⟩)⁻¹ =
        scale radial⁻¹ (source first last time) :=
      (Scale.inv_scale radial (source first last time)⁻¹ radialNonzero
        (Basic.Canonical.inv_ne_zero sourceNonzero)).trans
          (congrArg (scale radial⁻¹) (Basic.Canonical.inv_inv_nonzero _ sourceNonzero))
    have queryRead : query = scale (1 / radial) (source first last time) :=
      ((Basic.Canonical.inv_inv_nonzero query queryNonzero).symm.trans
        ((congrArg (fun value : Gaussian => value⁻¹) reading).symm.trans inverseRead)).trans
          (congrArg (fun value : Rational => scale value (source first last time)) division.symm)
    have embedded : scale (1 / radial) (source first last time) =
        Cast.Path.ofCoordinate (1 / radial) * source first last time := by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
          Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
    exact Or.inr ⟨⟨lower, upper⟩, queryRead.trans embedded⟩

/-- A zero-origin line is coordinate scaling of its same supplied direction. -/
private theorem line_from_zero (direction : Gaussian) (time : Rational) :
    Affine.line 0 direction time = scale time direction := by
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, Affine.line, Basic.add_re, Basic.add_im,
      Basic.zero_re, Basic.zero_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im, Scale.scale_re, Scale.scale_im] <;> ring1

/-- Dividing by a positive ray parameter rescales its original point to the requested ray parameter. -/
private theorem scale_ray (direction : Gaussian) {hitTime : Rational} (positive : 0 < hitTime)
    (time : Rational) :
    scale (time / hitTime) (Affine.line 0 direction hitTime) = Affine.line 0 direction time :=
  (congrArg (scale (time / hitTime)) (line_from_zero direction hitTime)).trans
    ((Scale.scale_scale (time / hitTime) hitTime direction).trans
      ((congrArg (fun value => scale value direction)
        (Fraction.Field.div_mul_cancel_of_ne time hitTime positive.ne')).trans
          (line_from_zero direction time).symm))

/-- A positive boundary-ray meeting covers that ray by the original finite fan and reciprocal radial fan.

The retained edge clock is unchanged. Before the meeting, division by its
positive ray parameter gives the finite radial clock. After the meeting,
the reciprocal ratio gives a unit inverse radial clock on the same true
reciprocal source. The zero ray point belongs to the finite branch.
-/
theorem cover_ray (first last direction : Gaussian) (directionNonzero : direction ≠ 0)
    {edgeTime hitTime time : Rational} (edgeUnit : 0 ≤ edgeTime ∧ edgeTime ≤ 1)
    (hitPositive : 0 < hitTime) (timeNonnegative : 0 ≤ time)
    (meeting : source first last edgeTime = Affine.line 0 direction hitTime) :
    ∃ radial : Rational, (0 ≤ radial ∧ radial ≤ 1) ∧ (0 ≤ edgeTime ∧ edgeTime ≤ 1) ∧
      ((time ≤ hitTime ∧ Affine.Triangle.point 0 first last radial edgeTime =
          Affine.line 0 direction time) ∨
        (hitTime < time ∧ point first last ⟨radial, edgeTime⟩ =
          (Affine.line 0 direction time)⁻¹)) := by
  have finiteRead : Affine.line first (last - first) edgeTime = Affine.line 0 direction hitTime :=
    (source_eq_line first last edgeTime).symm.trans meeting
  by_cases before : time ≤ hitTime
  · have unit : 0 ≤ time / hitTime ∧ time / hitTime ≤ 1 :=
      ⟨Fraction.Order.Field.div_nonneg_direct timeNonnegative hitPositive.le,
        (Fraction.Order.Field.div_le_iff_pos hitPositive).mpr
          (before.trans_eq (Fraction.Field.one_mul _).symm)⟩
    refine ⟨time / hitTime, unit, edgeUnit, .inl ⟨before, ?_⟩⟩
    change Affine.line 0 (Affine.line first (last - first) edgeTime - 0) (time / hitTime) = _
    have displacement : Affine.line first (last - first) edgeTime - 0 =
        Affine.line 0 direction hitTime :=
      (by ring1 : Affine.line first (last - first) edgeTime - 0 =
        Affine.line first (last - first) edgeTime).trans finiteRead
    exact (congrArg (fun value => Affine.line 0 value (time / hitTime)) displacement).trans
      ((line_from_zero _ _).trans (scale_ray direction hitPositive time))
  · have after := Fraction.Order.Arithmetic.lt_of_not_ge_direct before
    have timePositive := hitPositive.trans after
    have unit : 0 ≤ hitTime / time ∧ hitTime / time ≤ 1 :=
      ⟨Fraction.Order.Field.div_nonneg_direct hitPositive.le timePositive.le,
        (Fraction.Order.Field.div_le_iff_pos timePositive).mpr
          (after.le.trans_eq (Fraction.Field.one_mul _).symm)⟩
    have hitNonzero : Affine.line 0 direction hitTime ≠ 0 := by
      intro zero
      exact hitPositive.ne' (Affine.line_injective 0 direction directionNonzero
        (zero.trans (Affine.line_zero 0 direction).symm))
    have timeNonzero : Affine.line 0 direction time ≠ 0 := by
      intro zero
      exact timePositive.ne' (Affine.line_injective 0 direction directionNonzero
        (zero.trans (Affine.line_zero 0 direction).symm))
    have ratios : (hitTime / time) * (time / hitTime) = 1 := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = (hitTime * hitTime⁻¹) * (time * time⁻¹) := by ring1
        _ = 1 := by
          rewrite [Fraction.Field.mul_inv_cancel _ hitPositive.ne',
            Fraction.Field.mul_inv_cancel _ timePositive.ne']
          rfl
    have product : scale (hitTime / time) (Affine.line 0 direction hitTime)⁻¹ *
        Affine.line 0 direction time = 1 := by
      have actual := scale_ray direction hitPositive time
      rewrite [← actual, Scale.scale_mul_scale, ratios,
        Basic.Canonical.inv_mul_cancel _ hitNonzero]
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
          Basic.one_re, Basic.one_im, Fraction.Field.one_mul] <;> rfl
    have inverse : scale (hitTime / time) (Affine.line 0 direction hitTime)⁻¹ =
        (Affine.line 0 direction time)⁻¹ :=
      Field.mul_right_cancel_of_ne timeNonzero
        (product.trans (Basic.Canonical.inv_mul_cancel _ timeNonzero).symm)
    exact ⟨hitTime / time, unit, edgeUnit, .inr ⟨after,
      (congrArg (fun value : Gaussian => scale (hitTime / time) value⁻¹) meeting).trans inverse⟩⟩

/-- The source displacement is the original side displacement scaled by the difference of parameters. -/
theorem source_difference (first last : Basic.Canonical) (left right : Rational) :
    source first last left -
      source first last right = scale (left -
      right) (last - first) := by
  apply Basic.ext
  · simp only [-eq_self, -iff_self, source,
      Basic.add_re, Basic.sub_re, Scale.scale_re]; ring1
  · simp only [-eq_self, -iff_self, source,
      Basic.add_im, Basic.sub_im, Scale.scale_im]; ring1

open Purelib.Data.Rat.Fraction.Order

/-- The positive radial interpolation factor between an inverse quadrance and a retained scaling factor. -/
@[expose] def reflectionCoefficient (sourcePoint : Gaussian) (reflectedScale mix : Rational) : Rational :=
  (1 - mix) * (Norm.Basic.normSq sourcePoint)⁻¹ + mix * reflectedScale

/-- The radial affine comparison from a reciprocal point to its scaled original conjugate.

The source point and positive scaling factor are supplied values. The
same source point is retained on both sides. The factor can be read from
a cached reciprocal, without recomputing its original normalizer.
-/
@[expose] def reflection (sourcePoint : Gaussian) (reflectedScale mix : Rational) : Gaussian :=
  let inverse := sourcePoint⁻¹
  let reflected := scale reflectedScale (Basic.conj sourcePoint)
  Affine.line inverse (reflected - inverse) mix

/-- The zero comparison clock is the same original reciprocal point. -/
theorem reflection_zero (sourcePoint : Gaussian) (reflectedScale : Rational) :
    reflection sourcePoint reflectedScale 0 = sourcePoint⁻¹ :=
  Affine.line_zero _ _

/-- The final comparison clock is the same original conjugate scaled by the retained scaling factor. -/
theorem reflection_one (sourcePoint : Gaussian) (reflectedScale : Rational) :
    reflection sourcePoint reflectedScale 1 = scale reflectedScale (Basic.conj sourcePoint) :=
  Affine.line_one _ _

/-- The affine comparison is a scalar multiple of the same original conjugate at every clock. -/
theorem reflection_eq_scale (sourcePoint : Gaussian) (reflectedScale mix : Rational) :
    reflection sourcePoint reflectedScale mix =
      scale (reflectionCoefficient sourcePoint reflectedScale mix) (Basic.conj sourcePoint) := by
  have inverseReal : (sourcePoint⁻¹).re = sourcePoint.re * (Norm.Basic.normSq sourcePoint)⁻¹ :=
    (congrArg (fun value : Gaussian => value.re) (Data.Gaussian.Field.inv_eq sourcePoint)).trans
      (Fraction.Field.div_eq_mul_inv_direct _ _)
  have inverseImaginary : (sourcePoint⁻¹).im = -sourcePoint.im * (Norm.Basic.normSq sourcePoint)⁻¹ :=
    (congrArg (fun value : Gaussian => value.im) (Data.Gaussian.Field.inv_eq sourcePoint)).trans
      (Fraction.Field.div_eq_mul_inv_direct _ _)
  apply Basic.ext
  · simp only [-eq_self, -iff_self, reflection, reflectionCoefficient, Affine.line,
      Basic.add_re, Basic.sub_re, Basic.mul_re, Scale.scale_re, Basic.conj,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im, inverseReal]
    ring1
  · simp only [-eq_self, -iff_self, reflection, reflectionCoefficient, Affine.line,
      Basic.add_im, Basic.sub_im, Basic.mul_im, Scale.scale_im, Basic.conj,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im, inverseImaginary]
    ring1

/-- The reciprocal of the original source quadrance fixes that point throughout the comparison. -/
theorem reflection_fixed (sourcePoint : Gaussian) (reflectedScale mix : Rational)
    (same : reflectedScale = (Norm.Basic.normSq sourcePoint)⁻¹) :
    reflection sourcePoint reflectedScale mix = sourcePoint⁻¹ := by
  have scalar : reflectionCoefficient sourcePoint reflectedScale mix =
      reflectionCoefficient sourcePoint reflectedScale 0 := by
    change (1 - mix) * (Norm.Basic.normSq sourcePoint)⁻¹ + mix * reflectedScale =
      (1 - 0) * (Norm.Basic.normSq sourcePoint)⁻¹ + 0 * reflectedScale
    rewrite [same]
    ring1
  exact (reflection_eq_scale sourcePoint reflectedScale mix).trans
    ((congrArg (fun value : Rational => scale value (Basic.conj sourcePoint)) scalar).trans
      ((reflection_eq_scale sourcePoint reflectedScale 0).symm.trans (reflection_zero sourcePoint reflectedScale)))

/-- Quadrance of the same radial comparison reads its actual scalar factor and original source quadrance. -/
theorem reflection_normSq (sourcePoint : Gaussian) (reflectedScale mix : Rational) :
    Norm.Basic.normSq (reflection sourcePoint reflectedScale mix) =
      (reflectionCoefficient sourcePoint reflectedScale mix) ^ 2 * Norm.Basic.normSq sourcePoint :=
  (congrArg Norm.Basic.normSq (reflection_eq_scale sourcePoint reflectedScale mix)).trans
    ((Scale.normSq_scale _ _).trans
      (congrArg (fun value : Rational => (reflectionCoefficient sourcePoint reflectedScale mix) ^ 2 * value)
        (Norm.Basic.normSq_conj sourcePoint)))

/-- Positive source and retained-scalar bounds bound the actual interpolation factor at every unit clock. -/
theorem reflection_coefficient_bounds (sourcePoint : Gaussian) {reflectedScale lower upper mix : Rational}
    (lowerPositive : 0 < lower) (sourceLower : lower ≤ Norm.Basic.normSq sourcePoint)
    (sourceUpper : Norm.Basic.normSq sourcePoint ≤ upper) (scaleLower : upper⁻¹ ≤ reflectedScale)
    (scaleUpper : reflectedScale ≤ lower⁻¹) (unit : 0 ≤ mix ∧ mix ≤ 1) :
    upper⁻¹ ≤ reflectionCoefficient sourcePoint reflectedScale mix ∧
      reflectionCoefficient sourcePoint reflectedScale mix ≤ lower⁻¹ := by
  have sourcePositive := lowerPositive.trans_le sourceLower
  have sourceLowerInv := Field.inv_le_inv_of_pos_direct sourcePositive sourceUpper
  have sourceUpperInv := Field.inv_le_inv_of_pos_direct lowerPositive sourceLower
  have complement := Arithmetic.sub_nonneg_direct unit.2
  have lowerBound := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceLowerInv complement)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct scaleLower unit.1)
  have upperBound := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceUpperInv complement)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct scaleUpper unit.1)
  refine ⟨?_, ?_⟩
  · exact (show upper⁻¹ = (1 - mix) * upper⁻¹ + mix * upper⁻¹ by ring1).trans_le lowerBound
  · exact upperBound.trans_eq (show (1 - mix) * lower⁻¹ + mix * lower⁻¹ = lower⁻¹ by ring1)

/-- The complete comparison has an explicit uniform positive quadrance floor and finite ceiling.

The original source and supplied scale meet their displayed bounds.
Convexity of the actual scaling factors gives the estimates without
identifying the two endpoints or changing the retained scale.
-/
theorem reflection_bounds (sourcePoint : Gaussian) {reflectedScale lower upper mix : Rational}
    (lowerPositive : 0 < lower) (sourceLower : lower ≤ Norm.Basic.normSq sourcePoint)
    (sourceUpper : Norm.Basic.normSq sourcePoint ≤ upper) (scaleLower : upper⁻¹ ≤ reflectedScale)
    (scaleUpper : reflectedScale ≤ lower⁻¹) (unit : 0 ≤ mix ∧ mix ≤ 1) :
    upper⁻¹ ^ 2 * lower ≤ Norm.Basic.normSq (reflection sourcePoint reflectedScale mix) ∧
      Norm.Basic.normSq (reflection sourcePoint reflectedScale mix) ≤ lower⁻¹ ^ 2 * upper := by
  have upperPositive := (lowerPositive.trans_le sourceLower).trans_le sourceUpper
  have upperInversePositive := Field.inv_pos_direct upperPositive
  have coefficient := reflection_coefficient_bounds sourcePoint lowerPositive sourceLower sourceUpper
    scaleLower scaleUpper unit
  have coefficientPositive := upperInversePositive.trans_le coefficient.1
  have lowerSquare := Arithmetic.pow_le_pow_direct upperInversePositive.le coefficient.1 2
  have upperSquare := Arithmetic.pow_le_pow_direct coefficientPositive.le coefficient.2 2
  have squaredNonnegative := Arithmetic.sq_nonneg_direct (reflectionCoefficient sourcePoint reflectedScale mix)
  have lowerInverseSquare := Arithmetic.sq_nonneg_direct lower⁻¹
  refine ⟨?_, ?_⟩
  · exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct lowerSquare lowerPositive.le).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceLower squaredNonnegative)).trans_eq
        (reflection_normSq sourcePoint reflectedScale mix).symm
  · exact (reflection_normSq sourcePoint reflectedScale mix).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct upperSquare (Norm.Basic.normSq_nonneg sourcePoint)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceUpper lowerInverseSquare))

/-- The same positive floor proves every point of the actual radial comparison is nonzero. -/
theorem reflection_nonzero (sourcePoint : Gaussian) {reflectedScale lower upper mix : Rational}
    (lowerPositive : 0 < lower) (sourceLower : lower ≤ Norm.Basic.normSq sourcePoint)
    (sourceUpper : Norm.Basic.normSq sourcePoint ≤ upper) (scaleLower : upper⁻¹ ≤ reflectedScale)
    (scaleUpper : reflectedScale ≤ lower⁻¹) (unit : 0 ≤ mix ∧ mix ≤ 1) :
    reflection sourcePoint reflectedScale mix ≠ 0 := by
  have upperPositive := (lowerPositive.trans_le sourceLower).trans_le sourceUpper
  have floorPositive := Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct (Field.inv_pos_direct upperPositive) 2) lowerPositive
  have positive := floorPositive.trans_le
    (reflection_bounds sourcePoint lowerPositive sourceLower sourceUpper scaleLower scaleUpper unit).1
  intro zero
  exact positive.ne' ((congrArg Norm.Basic.normSq zero).trans Norm.Basic.normSq_zero)

/-- The final reflected image of an affine source is the affine line through its actual reflected endpoints. -/
theorem reflection_line_target (first last : Gaussian) (reflectedScale time : Rational) :
    reflection (source first last time) reflectedScale 1 =
      Affine.line (scale reflectedScale (Basic.conj first))
        (scale reflectedScale (Basic.conj last) - scale reflectedScale (Basic.conj first)) time := by
  rewrite [reflection_one]
  apply Basic.ext
  · simp only [-eq_self, -iff_self, source, Affine.line, Basic.conj,
      Basic.add_re, Basic.sub_re, Basic.mul_re, Scale.scale_re,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  · simp only [-eq_self, -iff_self, source, Affine.line, Basic.conj,
      Basic.add_im, Basic.sub_im, Basic.mul_im, Scale.scale_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1

/-- A common original endpoint-distance bound controls one synchronized radial comparison row. -/
theorem reflection_variation (first last : Gaussian) (reflectedScale mix : Rational) {bound : Rational}
    (sourceBound : Norm.Basic.normSq (first⁻¹ - last⁻¹) ≤ bound)
    (targetBound : Norm.Basic.normSq (scale reflectedScale (Basic.conj first) -
      scale reflectedScale (Basic.conj last)) ≤ bound) (unit : 0 ≤ mix ∧ mix ≤ 1) :
    Norm.Basic.normSq (reflection first reflectedScale mix - reflection last reflectedScale mix) ≤ bound :=
  Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds first⁻¹
    (scale reflectedScale (Basic.conj first)) last⁻¹ (scale reflectedScale (Basic.conj last))
    sourceBound targetBound unit

/-- The supplied reciprocal value and cached reflected endpoint/direction of the same scalar comparison.

This is an exact tuple of Gaussian values. The supplied original inverse
is stored directly, while the reflected endpoint and direction are
materialized once before any mixing-clock query.
-/
@[expose] def Reflection (sourcePoint : Gaussian) (reflectedScale : Rational) : Type :=
  (inverse : {value : Gaussian // value = sourcePoint⁻¹}) ×
    (target : {value : Gaussian // value = scale reflectedScale (Basic.conj sourcePoint)}) ×
      {direction : Gaussian // direction = target.val - inverse.val}

namespace Reflection

variable {sourcePoint : Gaussian} {reflectedScale : Rational}

/-- Retain an actual supplied inverse and compute the same reflected endpoint and direction once. -/
def ofInverse (sourcePoint inverse : Gaussian) (inverse_eq : inverse = sourcePoint⁻¹)
    (reflectedScale : Rational) : Reflection sourcePoint reflectedScale :=
  let target := scale reflectedScale (Basic.conj sourcePoint)
  let direction := target - inverse
  ⟨⟨inverse, inverse_eq⟩, ⟨target, rfl⟩, direction, rfl⟩

/-- Evaluate the original affine line from its same retained Gaussian values. -/
def point (entry : Reflection sourcePoint reflectedScale) (mix : Rational) : Gaussian :=
  Affine.line entry.1.val entry.2.2.val mix

/-- The cached line evaluates the same scalar radial comparison at every mixing clock. -/
theorem point_eq (entry : Reflection sourcePoint reflectedScale) (mix : Rational) :
    entry.point mix = reflection sourcePoint reflectedScale mix := by
  have direction := entry.2.2.property.trans
    (congrArg₂ (fun target inverse : Gaussian => target - inverse) entry.2.1.property entry.1.property)
  exact congrArg₂ (fun inverse direction : Gaussian => Affine.line inverse direction mix)
    entry.1.property direction

/-- The actual inverse value passed to the constructor is retained unchanged. -/
theorem ofInverse_source (sourcePoint inverse : Gaussian) (inverse_eq : inverse = sourcePoint⁻¹)
    (reflectedScale : Rational) : (ofInverse sourcePoint inverse inverse_eq reflectedScale).1.val = inverse := by
  rfl

/-- Both boundary readings use the original source and retained reflected endpoint. -/
theorem endpoints (entry : Reflection sourcePoint reflectedScale) :
    entry.point 0 = sourcePoint⁻¹ ∧ entry.point 1 = scale reflectedScale (Basic.conj sourcePoint) :=
  ⟨(entry.point_eq 0).trans (reflection_zero sourcePoint reflectedScale),
    (entry.point_eq 1).trans (reflection_one sourcePoint reflectedScale)⟩

/-- A supplied actual cached line inherits the scalar comparison's uniform source bounds. -/
theorem bounds (entry : Reflection sourcePoint reflectedScale) {lower upper mix : Rational}
    (lowerPositive : 0 < lower) (sourceLower : lower ≤ Norm.Basic.normSq sourcePoint)
    (sourceUpper : Norm.Basic.normSq sourcePoint ≤ upper) (scaleLower : upper⁻¹ ≤ reflectedScale)
    (scaleUpper : reflectedScale ≤ lower⁻¹) (unit : 0 ≤ mix ∧ mix ≤ 1) :
    upper⁻¹ ^ 2 * lower ≤ Norm.Basic.normSq (entry.point mix) ∧
      Norm.Basic.normSq (entry.point mix) ≤ lower⁻¹ ^ 2 * upper := by
  have reading := congrArg Norm.Basic.normSq (entry.point_eq mix)
  have original := reflection_bounds sourcePoint lowerPositive sourceLower sourceUpper scaleLower scaleUpper unit
  exact ⟨original.1.trans_eq reading.symm, reading.trans_le original.2⟩

end Reflection

end Purelib.Geometry.Rational.Affine.ReciprocalRadial
