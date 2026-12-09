module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Variation
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.SmallWidth
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Uniform inverse names near an original certified projective normal ray -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.NamedPreimage

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Square.Centered (centeredSquare_contains_center centeredSquare_proper)
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate jacobian)
open PolynomialSystem.Contraction (Certificate MapCertificate step)
open NormalEquations (rayOffset determinantSlope determinantSlope_nonneg)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

local notation "pair" => SecantRanges.coordinatePairing

/-- The three fixed original pivot ranges pay a common coordinate displacement. -/
private def pivotSlope (saved : SecantRanges system.pivot box) : Rational :=
  pair (fun _ => 1) fun axis => (saved axis).range.magnitude

private theorem pivotSlope_nonneg (saved : SecantRanges system.pivot box) : 0 ≤ pivotSlope saved := by
  have positive (axis : Fin 3) := (saved axis).range.magnitude_nonneg
  unfold pivotSlope SecantRanges.coordinatePairing
  rw [Fraction.Field.one_mul, Fraction.Field.one_mul, Fraction.Field.one_mul]
  exact (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (positive 0) (positive 1)) (positive 2))

/-- The size of an offset is multiplied by this original bound on the change in the correction's output. -/
public def imageSlope (saved : NamedPreimage system box) : Rational :=
  Certificate.correctionMagnitude saved.attempt * saved.pivot.range.magnitude

/-- The absolute correction norm times the original pivot slope bounds the change in its contraction rate. -/
public def rateSlope (saved : NamedPreimage system box) (pivot : SecantRanges system.pivot box) : Rational :=
  Certificate.correctionMagnitude saved.attempt * pivotSlope pivot

private theorem imageSlope_nonneg (saved : NamedPreimage system box) : 0 ≤ imageSlope saved :=
  Arithmetic.mul_nonneg_direct (Certificate.correctionMagnitude_nonneg saved.attempt) saved.pivot.range.magnitude_nonneg

private theorem rateSlope_nonneg (saved : NamedPreimage system box)
    (pivot : SecantRanges system.pivot box) : 0 ≤ rateSlope saved pivot :=
  Arithmetic.mul_nonneg_direct (Certificate.correctionMagnitude_nonneg saved.attempt) (pivotSlope_nonneg pivot)

/-- One retained original root box provides a uniform inverse name on a positive rational ray square.

The continuation keeps the original correction, inward image and signed
Jacobian observation. Three explicit budgets control image motion,
contraction drift and determinant drift over the same unchanged source.
-/
public structure Continuation (saved : NamedPreimage system box) where
  /-- The original derivative polynomials shared by all queried ray systems. -/
  derivatives : DerivativeRanges equation box
  /-- The original pivot polynomial's finite secants on the same box. -/
  pivotSecants : SecantRanges system.pivot box
  /-- The common positive target half-width. -/
  radius : Rational
  /-- Every admitted original name yields a genuine two-dimensional target neighbourhood. -/
  radius_pos : 0 < radius
  /-- The exact step perturbation stays inside the original inward image gap. -/
  imagePaid : imageSlope saved * radius < saved.clearance
  /-- The original contraction rate plus its maximum drift stays below one. -/
  contractionPaid : saved.attempt.rate + rateSlope saved pivotSecants * radius < 1
  /-- The original Jacobian determinant drift stays within its strict original sign margin. -/
  determinantPaid : determinantSlope saved.secants pivotSecants * radius < saved.determinantSign.margin

namespace Continuation

variable {saved : NamedPreimage system box}

/-- Compute the three rational cutoffs once from the original checked root box. -/
public def prepare (saved : NamedPreimage system box) : Continuation saved := by
  let pivot := SecantRanges.ofEquation system.pivot box
  let first := SmallWidth.shrinkingWidth (imageSlope saved) saved.clearance
  let second := SmallWidth.shrinkingWidth (rateSlope saved pivot) (1 - saved.attempt.rate)
  let third := SmallWidth.shrinkingWidth (determinantSlope saved.secants pivot) saved.determinantSign.margin
  let radius := min first (min second third)
  have gap := Arithmetic.sub_pos_direct saved.certificate.contracts
  have firstPos := SmallWidth.shrinkingWidth_pos (imageSlope_nonneg saved) saved.clearance_pos
  have secondPos := SmallWidth.shrinkingWidth_pos (rateSlope_nonneg saved pivot) gap
  have thirdPos := SmallWidth.shrinkingWidth_pos (determinantSlope_nonneg saved.secants pivot)
    saved.determinantSign.margin_pos
  refine ⟨DerivativeRanges.ofEquation equation box, pivot, radius, Basic.lt_min firstPos
    (Basic.lt_min secondPos thirdPos), ?_, ?_, ?_⟩
  · exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) (imageSlope_nonneg saved)).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt (imageSlope_nonneg saved) saved.clearance_pos)
  · have less : radius ≤ second := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct less (rateSlope_nonneg saved pivot)).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt (rateSlope_nonneg saved pivot) gap)
    exact (Arithmetic.add_lt_add_left_direct paid saved.attempt.rate).trans_eq (by ring1)
  · have less : radius ≤ third := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct less (determinantSlope_nonneg saved.secants pivot)).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt (determinantSlope_nonneg saved.secants pivot)
        saved.determinantSign.margin_pos)

/-- The whole closed original projective target square, centered at the retained original ray. -/
public def target (continuation : Continuation saved) : RayBox :=
  centeredSquare ⟨ray.x, ray.y⟩ continuation.radius continuation.radius_pos.le

/-- The common contraction rate for every target member. -/
public def rate (continuation : Continuation saved) : Rational :=
  saved.attempt.rate + rateSlope saved continuation.pivotSecants * continuation.radius

/-- The certified common rate is nonnegative. -/
public theorem rate_nonneg (continuation : Continuation saved) : 0 ≤ continuation.rate :=
  (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct saved.attempt.rate_nonneg
      (Arithmetic.mul_nonneg_direct (rateSlope_nonneg saved continuation.pivotSecants) continuation.radius_pos.le))

/-- The certified common rate is strictly smaller than one. -/
public theorem rate_lt_one (continuation : Continuation saved) : continuation.rate < 1 :=
  continuation.contractionPaid

/-- Every target uses the original surface polynomial, original pivot and cached original derivative polynomials. -/
public def equations (continuation : Continuation saved) (next : Point Rational) : NormalEquations equation next :=
  let first := continuation.derivatives.polynomials.get 0
  let second := continuation.derivatives.polynomials.get 1
  let pivot := system.pivot
  ⟨pivot, system.pivot_eq, ⟨equation, first.sub ((Sparse.constant next.x).mul pivot),
    second.sub ((Sparse.constant next.y).mul pivot)⟩, rfl,
    by dsimp only [first]; rw [continuation.derivatives.polynomials_eq],
    by dsimp only [second]; rw [continuation.derivatives.polynomials_eq]⟩

/-- The target equations use the same original pivot polynomial. -/
public theorem equations_pivot (continuation : Continuation saved) (next : Point Rational) :
    (continuation.equations next).pivot = system.pivot := (rfl)

/-- On the original target, the continued reader uses exactly the same three original equations. -/
public theorem equations_center_rows (continuation : Continuation saved) :
    (continuation.equations ray).rows = system.rows :=
  (continuation.equations ray).rows_eq system

/-- The signed coordinate offsets of a point of the same centered interval pay its absolute displacement. -/
public theorem offset_le {center point radius : Rational} (left : center - radius ≤ point)
    (right : point ≤ center + radius) : Fraction.abs (point - center) ≤ radius := by
  apply Basic.max_le
  · exact Arithmetic.sub_le_iff_le_add_direct.mpr (right.trans_eq (by ring1))
  · rw [show -(point - center) = center - point by ring1]
    exact Arithmetic.sub_le_iff_le_add_direct.mpr
      ((show center = (center - radius) + radius by ring1).trans_le
        ((Arithmetic.add_le_add_right_direct left radius).trans_eq (by ring1)))

/-- The actual rectangular target membership gives both original offset bounds. -/
public theorem offsets_le (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) :
    Fraction.abs (next.x - ray.x) ≤ continuation.radius ∧
      Fraction.abs (next.y - ray.y) ≤ continuation.radius :=
  ⟨offset_le member.1 member.2.1, offset_le member.2.2.1 member.2.2.2⟩

/-- The two exact absolute coordinate offsets characterize containment in the retained square. -/
public theorem member_of_offsets (continuation : Continuation saved) {next : Point Rational}
    (horizontal : Fraction.abs (next.x - ray.x) ≤ continuation.radius)
    (vertical : Fraction.abs (next.y - ray.y) ≤ continuation.radius) :
    continuation.target.Contains ⟨next.x, next.y⟩ := by
  have bounds {point center : Rational} (paid : Fraction.abs (point - center) ≤ continuation.radius) :
      center - continuation.radius ≤ point ∧ point ≤ center + continuation.radius := by
    have first := (Basic.le_max_left (point - center) _).trans paid
    have last := (Basic.le_max_right (point - center) _).trans paid
    have reversed : center - point ≤ continuation.radius :=
      (show center - point = -(point - center) by ring1).trans_le last
    exact ⟨Arithmetic.sub_le_iff_le_add_direct.mpr
      ((Arithmetic.sub_le_iff_le_add_direct.mp reversed).trans_eq (by ring1)),
      (Arithmetic.sub_le_iff_le_add_direct.mp first).trans_eq (by ring1)⟩
  exact ⟨(bounds horizontal).1, (bounds horizontal).2, (bounds vertical).1, (bounds vertical).2⟩

/-- The original target square has positive side lengths. -/
public theorem target_proper (continuation : Continuation saved) : continuation.target.Proper :=
  centeredSquare_proper _ continuation.radius_pos

/-- The original centered target contains its original query. -/
public theorem center_inside (continuation : Continuation saved) : continuation.target.Contains ⟨ray.x, ray.y⟩ :=
  centeredSquare_contains_center _ _ continuation.radius_pos.le

private theorem rawOffset_le {first last : Point Rational} {distance : Rational} (nonnegative : 0 ≤ distance)
    (horizontal : Fraction.abs (last.x - first.x) ≤ distance)
    (vertical : Fraction.abs (last.y - first.y) ≤ distance) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (rayOffset first last) axis) ≤ distance := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · rw [NormalEquations.rayOffset_surface, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
    exact nonnegative
  · rw [NormalEquations.rayOffset_first]
    exact horizontal
  · rw [NormalEquations.rayOffset_second]
    exact vertical

/-- The shifted correction's vector factor is bounded by the original matrix and exact target offsets. -/
private theorem correctedOffset_le (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (saved.attempt.correction.rowMul (rayOffset ray next)) axis) ≤
      Certificate.correctionMagnitude saved.attempt * continuation.radius := by
  have offsets := continuation.offsets_le member
  exact Certificate.correction_apply_le saved.attempt _ continuation.radius_pos.le
    (rawOffset_le continuation.radius_pos.le offsets.1 offsets.2) axis

private theorem coordinate_add_scale (base shift : Vector3 Rational) (scalar : Rational) (axis : Fin 3) :
    spatialCoordinate (base.add (shift.scale scalar)) axis =
      spatialCoordinate base axis + scalar * spatialCoordinate shift axis := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl

/-- Every continued correction step belongs to the strict interior of the original source box. -/
public theorem step_strictInside (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    box.StrictContains
      (spatialCoordinate (step (continuation.equations next).rows saved.attempt.correction point)) := by
  let base := step system.rows saved.attempt.correction point
  let shift := saved.attempt.correction.rowMul (rayOffset ray next)
  let pivot := system.pivot.eval (spatialCoordinate point)
  apply saved.strict_of_close_to_image (saved.attempt.image_contains inside)
  intro axis
  rw [system.step_eq_rayChange (continuation.equations next), coordinate_add_scale]
  change Fraction.abs (spatialCoordinate base axis + pivot * spatialCoordinate shift axis -
    spatialCoordinate base axis) < saved.clearance
  rw [show spatialCoordinate base axis + pivot * spatialCoordinate shift axis -
    spatialCoordinate base axis = pivot * spatialCoordinate shift axis by ring1, abs_mul_direct]
  have pivotBound := saved.pivot.range.abs_le_magnitude (saved.pivot.contains inside)
  have shiftBound := continuation.correctedOffset_le member axis
  have product := Arithmetic.mul_le_mul_direct pivotBound shiftBound
    (Arithmetic.abs_nonneg_direct _) saved.pivot.range.magnitude_nonneg
  exact product.trans_lt ((show saved.pivot.range.magnitude *
    (Certificate.correctionMagnitude saved.attempt * continuation.radius) =
    imageSlope saved * continuation.radius by unfold imageSlope; ring1).trans_lt continuation.imagePaid)

private theorem pivot_difference_le (pivot : SecantRanges system.pivot box) {first last : Vector3 Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    {distance : Rational}
    (bound : ∀ axis, Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis) ≤ distance) :
    Fraction.abs (system.pivot.eval (spatialCoordinate last) - system.pivot.eval (spatialCoordinate first)) ≤
      distance * pivotSlope pivot := by
  have product (axis : Fin 3) := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (bound axis) (pivot axis).range.magnitude_nonneg
  calc
    _ ≤ pair (fun axis => Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis))
      (fun axis => (pivot axis).range.magnitude) := pivot.abs_eval_sub_le firstIn lastIn
    _ ≤ pair (fun _ => distance) (fun axis => (pivot axis).range.magnitude) :=
      Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (product 0) (product 1)) (product 2)
    _ = _ := by dsimp only [SecantRanges.coordinatePairing, pivotSlope]; ring1

/-- The retained common rate bounds the exact continued correction throughout the same source box. -/
public theorem step_contracts (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) {first last : Vector3 Rational} {distance : Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    (nonnegative : 0 ≤ distance)
    (bound : ∀ axis, Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis) ≤ distance)
    (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (step (continuation.equations next).rows saved.attempt.correction last) axis -
      spatialCoordinate (step (continuation.equations next).rows saved.attempt.correction first) axis) ≤
      continuation.rate * distance := by
  let firstStep := spatialCoordinate (step system.rows saved.attempt.correction first) axis
  let lastStep := spatialCoordinate (step system.rows saved.attempt.correction last) axis
  let shift := spatialCoordinate (saved.attempt.correction.rowMul (rayOffset ray next)) axis
  let pFirst := system.pivot.eval (spatialCoordinate first)
  let pLast := system.pivot.eval (spatialCoordinate last)
  rw [system.step_eq_rayChange (continuation.equations next), system.step_eq_rayChange (continuation.equations next),
    coordinate_add_scale, coordinate_add_scale]
  change Fraction.abs (lastStep + pLast * shift - (firstStep + pFirst * shift)) ≤ continuation.rate * distance
  rw [show lastStep + pLast * shift - (firstStep + pFirst * shift) =
    (lastStep - firstStep) + (pLast - pFirst) * shift by ring1]
  have base := saved.attempt.step_contracts firstIn lastIn nonnegative bound axis
  have drift := pivot_difference_le continuation.pivotSecants firstIn lastIn bound
  have offset := continuation.correctedOffset_le member axis
  have product : Fraction.abs ((pLast - pFirst) * shift) ≤ (distance * pivotSlope continuation.pivotSecants) *
      (Certificate.correctionMagnitude saved.attempt * continuation.radius) := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct drift offset (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct nonnegative (pivotSlope_nonneg _))
  exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct base product).trans_eq (by
    unfold rate rateSlope
    ring1))

/-- Apply the same finite correction program to any ray in the retained projective target square. -/
public def certify (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) :
    MapCertificate (continuation.equations next).rows box saved.attempt.correction :=
  ⟨saved.certificate.correctionNonzero, continuation.rate, continuation.rate_nonneg, continuation.rate_lt_one,
    fun inside => (continuation.step_strictInside member inside).contains, continuation.step_contracts member⟩

/-- Every ray in the admitted target square pays a positive residual request at the same finite depth. -/
public theorem requestDepth_eq (continuation : Continuation saved) {first last : Point Rational}
    (firstIn : continuation.target.Contains ⟨first.x, first.y⟩)
    (lastIn : continuation.target.Contains ⟨last.x, last.y⟩) (tolerance : Rational) :
    (continuation.certify firstIn).requestDepth tolerance = (continuation.certify lastIn).requestDepth tolerance :=
  (continuation.certify firstIn).requestDepth_eq_of_rate (continuation.certify lastIn) rfl tolerance

/-- Read the original implicit normal preimage at the requested rational residual accuracy. -/
@[expose] public def reading (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) (tolerance : Rational) :
    (continuation.certify member).Reading :=
  let map := continuation.certify member
  (map.start saved.attempt.seed).advance (map.requestDepth tolerance + 1)

/-- Read the retained point of the continued normal system at the supplied tolerance. -/
public def read (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) (tolerance : Rational) :
    {point : Vector3 Rational // box.Contains (spatialCoordinate point)} :=
  (continuation.reading member tolerance).point

/-- Every continued reading is the original correction of its actual selected previous iterate. -/
public theorem read_step (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) (tolerance : Rational) :
    let map := continuation.certify member
    (continuation.read member tolerance).val = step (continuation.equations next).rows saved.attempt.correction
      (map.iterate saved.attempt.seed (map.requestDepth tolerance)).val :=
  let map := continuation.certify member
  map.iterate_next saved.attempt.seed (map.requestDepth tolerance)

/-- The continued rational reading belongs to the strict interior of the original source box. -/
public theorem read_strictInside (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) (tolerance : Rational) :
    box.StrictContains (spatialCoordinate (continuation.read member tolerance).val) := by
  let map := continuation.certify member
  change box.StrictContains (spatialCoordinate (map.iterate saved.attempt.seed (map.requestDepth tolerance + 1)).val)
  rw [map.iterate_next]
  exact continuation.step_strictInside member (map.iterate saved.attempt.seed (map.requestDepth tolerance)).property

/-- All three original equations of the queried projective normal ray satisfy the same request. -/
public theorem read_residual (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) {tolerance : Rational} (positive : 0 < tolerance) :
    (continuation.equations next).ResidualWithin (continuation.read member tolerance).val tolerance := by
  intro axis
  apply (continuation.reading member tolerance).residual positive _ axis
  change _ ≤ 0 + ((continuation.certify member).requestDepth tolerance + 1)
  rw [Nat.zero_add]
  exact Nat.le_succ _

/-- Every continued exact cleared Jacobian has the same strict determinant sign as the original one. -/
public theorem determinant_sameSign (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    let original := (jacobian system.rows point).determinant
    let moved := (jacobian (continuation.equations next).rows point).determinant
    (0 < original ∧ 0 < moved) ∨ (original < 0 ∧ moved < 0) := by
  let original := (jacobian system.rows point).determinant
  let moved := (jacobian (continuation.equations next).rows point).determinant
  have offsets := continuation.offsets_le member
  have raw := system.abs_det_sub_le (continuation.equations next) saved.secants continuation.pivotSecants
    inside offsets.1 offsets.2
  have close : Fraction.abs (moved - original) < saved.determinantSign.margin :=
    raw.trans_lt ((show continuation.radius * determinantSlope saved.secants continuation.pivotSecants =
      determinantSlope saved.secants continuation.pivotSecants * continuation.radius by ring1).trans_lt
        continuation.determinantPaid)
  have determinantInside := saved.secants.jacobian_mem inside
  change (0 < original ∧ 0 < moved) ∨ (original < 0 ∧ moved < 0)
  cases determinantSign : saved.determinantSign with
  | positive positive =>
    rw [determinantSign, StrictSign.margin_positive] at close
    have shift : original - moved < original :=
      (show original - moved = -(moved - original) by ring1).trans_lt
        (((Basic.le_max_right (moved - original) _).trans_lt close).trans_le determinantInside.1)
    exact .inl ⟨positive.trans_le determinantInside.1,
      (Arithmetic.sub_pos_direct shift).trans_eq (by ring1)⟩
  | negative negative =>
    rw [determinantSign, StrictSign.margin_negative] at close
    have shift : moved - original < -original := ((Basic.le_max_left (moved - original) _).trans_lt close).trans_le
      (Arithmetic.neg_le_neg_direct determinantInside.2)
    have translated := Arithmetic.add_lt_add_right_direct shift original
    exact .inr ⟨determinantInside.2.trans_lt negative,
      (show moved = moved - original + original by ring1).trans_lt (translated.trans_eq (by ring1))⟩

/-- The target ray uses the original strict hemisphere sign at every point of the source box. -/
public theorem positiveRay_eq (continuation : Continuation saved) (next : Point Rational)
    {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point)) :
    saved.positiveRay = decide (0 < (continuation.equations next).pivot.eval (spatialCoordinate point)) := by
  rw [continuation.equations_pivot next]
  exact saved.positiveRay_eq inside

/-- The continued exact pivot times the cleared Jacobian retains the original local orientation. -/
public theorem orientationPositive_eq (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    saved.orientationPositive = decide (0 < (continuation.equations next).pivot.eval (spatialCoordinate point) *
      (jacobian (continuation.equations next).rows point).determinant) := by
  rw [continuation.equations_pivot next, saved.orientationPositive_eq inside]
  have pivotInside := saved.pivot.contains inside
  cases saved.pivotSign with
  | positive positive =>
    have pivot := positive.trans_le pivotInside.1
    rcases continuation.determinant_sameSign member inside with ⟨old, new⟩ | ⟨old, new⟩
    · rw [decide_eq_true (Arithmetic.mul_pos_direct pivot old), decide_eq_true (Arithmetic.mul_pos_direct pivot new)]
    · rw [decide_eq_false (not_lt_of_ge (Arithmetic.mul_neg_of_pos_of_neg_direct pivot old).le),
        decide_eq_false (not_lt_of_ge (Arithmetic.mul_neg_of_pos_of_neg_direct pivot new).le)]
  | negative negative =>
    have pivot := pivotInside.2.trans_lt negative
    rcases continuation.determinant_sameSign member inside with ⟨old, new⟩ | ⟨old, new⟩
    · rw [decide_eq_false (not_lt_of_ge (Arithmetic.mul_neg_of_neg_of_pos_direct pivot old).le),
        decide_eq_false (not_lt_of_ge (Arithmetic.mul_neg_of_neg_of_pos_direct pivot new).le)]
    · rw [decide_eq_true (Arithmetic.mul_pos_of_neg_of_neg_direct pivot old),
        decide_eq_true (Arithmetic.mul_pos_of_neg_of_neg_direct pivot new)]

/-- At an exact representative, the original implicit Gaussian numerator keeps its signed sheet orientation. -/
public theorem orientationPositive_eq_cofactor (continuation : Continuation saved) {next : Point Rational}
    (member : continuation.target.Contains ⟨next.x, next.y⟩) {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point))
    (zero : evaluate (continuation.equations next).rows point = Vector3.zero) :
    saved.orientationPositive = decide (0 < NormalEquations.cofactor jet point) := by
  rw [(continuation.equations next).cofactor_eq_pivot_mul_jacobian jet zero]
  exact continuation.orientationPositive_eq member inside

private theorem coordinate_sub_scale (base shift : Vector3 Rational) (scalar : Rational) (axis : Fin 3) :
    spatialCoordinate (base.sub (shift.scale scalar)) axis =
      spatialCoordinate base axis - scalar * spatialCoordinate shift axis := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl

/-- Two named readings approach the same sheet, with explicit payment for their projective displacement.

The bound applies to any sufficiently accurate original observations inside
this box. At the same target ray it pays their two residual errors. For two
different rays it also pays the actual original pivot times their offset.
-/
public theorem abs_sub_le_of_residuals (continuation : Continuation saved) {first last : Point Rational}
    (firstIn : continuation.target.Contains ⟨first.x, first.y⟩)
    {sourceFirst sourceLast : Vector3 Rational} (firstSource : box.Contains (spatialCoordinate sourceFirst))
    (lastSource : box.Contains (spatialCoordinate sourceLast)) {firstBudget lastBudget distance : Rational}
    (firstNonneg : 0 ≤ firstBudget) (lastNonneg : 0 ≤ lastBudget) (distanceNonneg : 0 ≤ distance)
    (horizontal : Fraction.abs (last.x - first.x) ≤ distance)
    (vertical : Fraction.abs (last.y - first.y) ≤ distance)
    (firstResidual : (continuation.equations first).ResidualWithin sourceFirst firstBudget)
    (lastResidual : (continuation.equations last).ResidualWithin sourceLast lastBudget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate sourceLast axis - spatialCoordinate sourceFirst axis) ≤
      (continuation.certify firstIn).correctionMagnitude *
        (firstBudget + lastBudget + saved.pivot.range.magnitude * distance) / (1 - continuation.rate) := by
  let a := continuation.equations first
  let b := continuation.equations last
  let p := system.pivot.eval (spatialCoordinate sourceLast)
  let cost := firstBudget + lastBudget + saved.pivot.range.magnitude * distance
  have costNonnegative : 0 ≤ cost :=
    (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstNonneg lastNonneg)
        (Arithmetic.mul_nonneg_direct saved.pivot.range.magnitude_nonneg distanceNonneg))
  apply (continuation.certify firstIn).abs_sub_le_of_residuals firstSource lastSource costNonnegative _ axis
  intro index
  have move := congrArg (fun value => spatialCoordinate value index) (a.evaluate_eq_rayChange b sourceLast)
  rw [coordinate_sub_scale, continuation.equations_pivot first] at move
  let endFirst := spatialCoordinate (evaluate a.rows sourceFirst) index
  let endLast := spatialCoordinate (evaluate b.rows sourceLast) index
  let offset := spatialCoordinate (rayOffset first last) index
  change endLast = spatialCoordinate (evaluate a.rows sourceLast) index - p * offset at move
  have originalDifference :
      spatialCoordinate (evaluate a.rows sourceLast) index - endFirst = (endLast - endFirst) + p * offset := by
    rw [move]
    ring1
  change Fraction.abs (spatialCoordinate (evaluate a.rows sourceLast) index - endFirst) ≤ cost
  rw [originalDifference]
  have ends : Fraction.abs (endLast - endFirst) ≤ firstBudget + lastBudget := by
    rw [show endLast - endFirst = endLast + (-endFirst) by ring1]
    exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct (lastResidual index)
      ((Purelib.Data.Rat.Bounds.Abs.abs_neg_direct endFirst).trans_le (firstResidual index))).trans_eq (by ring1))
  have drift : Fraction.abs (p * offset) ≤ saved.pivot.range.magnitude * distance := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_direct (saved.pivot.range.abs_le_magnitude (saved.pivot.contains lastSource))
      (rawOffset_le distanceNonneg horizontal vertical index) (Arithmetic.abs_nonneg_direct _)
      saved.pivot.range.magnitude_nonneg
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ends drift)

private theorem ratio_residual_le {component pivot direction budget margin : Rational} (nonzero : pivot ≠ 0)
    (positive : 0 < margin) (pivotLower : margin ≤ Fraction.abs pivot)
    (cleared : Fraction.abs (component - direction * pivot) ≤ budget) :
    Fraction.abs (component / pivot - direction) ≤ budget / margin := by
  have clear : (component / pivot - direction) * pivot = component - direction * pivot := by
    calc
      _ = component / pivot * pivot - direction * pivot := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne component pivot nonzero]
  have scaled : Fraction.abs (component / pivot - direction) * Fraction.abs pivot ≤ budget := by
    rw [← abs_mul_direct, clear]
    exact cleared
  exact (Field.le_div_iff_pos positive).mpr
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct pivotLower (Arithmetic.abs_nonneg_direct _)).trans scaled)

/-- The original surface residual and both genuine projective normal coordinates approach the queried target.

The original strict pivot margin converts the two cleared residual
coordinates to bounds in the target plane.
-/
public theorem normalResidual_le (continuation : Continuation saved) (next : Point Rational)
    {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point)) {budget : Rational}
    (residual : (continuation.equations next).ResidualWithin point budget) :
    let ambient := spatialCoordinate point
    let gradient := PolynomialJet.gradient continuation.derivatives 2 ambient
    Fraction.abs (equation.eval ambient) ≤ budget ∧
      Fraction.abs (gradient.t / gradient.s - next.x) ≤ budget / saved.pivotSign.margin ∧
      Fraction.abs (gradient.r / gradient.s - next.y) ≤ budget / saved.pivotSign.margin := by
  let equations := continuation.equations next
  let ambient := spatialCoordinate point
  let p := system.pivot.eval ambient
  have pivotInside := saved.pivot.contains inside
  have lower := saved.pivotSign.margin_le_abs pivotInside
  have nonzero := saved.pivotSign.ne_zero pivotInside
  have p_eq : (equation.coordinateDerivative 2).eval ambient = p := by
    change _ = system.pivot.eval _
    rw [system.pivot_eq]
  have first := residual 0
  have second := residual 1
  have third := residual 2
  rw [PolynomialSystem.evaluate_eq] at first second third
  change Fraction.abs (equations.rows.t.eval ambient) ≤ budget at first
  change Fraction.abs (equations.rows.r.eval ambient) ≤ budget at second
  change Fraction.abs (equations.rows.s.eval ambient) ≤ budget at third
  rw [equations.surface_eq] at first
  rw [equations.first_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant,
    continuation.equations_pivot next] at second
  rw [equations.second_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant,
    continuation.equations_pivot next] at third
  dsimp only
  rw [PolynomialJet.gradient_original]
  change Fraction.abs (equation.eval ambient) ≤ budget ∧
    Fraction.abs ((equation.coordinateDerivative 0).eval ambient / (equation.coordinateDerivative 2).eval ambient -
      next.x) ≤ budget / saved.pivotSign.margin ∧
    Fraction.abs ((equation.coordinateDerivative 1).eval ambient / (equation.coordinateDerivative 2).eval ambient -
      next.y) ≤ budget / saved.pivotSign.margin
  rw [p_eq]
  exact ⟨first, ratio_residual_le nonzero saved.pivotSign.margin_pos lower second,
    ratio_residual_le nonzero saved.pivotSign.margin_pos lower third⟩

end Continuation

end Purelib.Geometry.Surfaces.Implicit.GaussMap.NamedPreimage
