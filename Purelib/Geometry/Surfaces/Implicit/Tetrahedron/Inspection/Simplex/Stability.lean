module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex.Fiber.Stability
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Tactic.Ring

/-! # Sign-separated crossings and a two-sided original fiber modulus -/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Polynomial.Multivariate
open Sparse.CoefficientPartition (Checked)
open FaceValueRange.Simplex (Tables RowSigned)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
variable {readings : VertexReadings equation box index} {attempt : MixedAttempt readings}

set_option genInjectivity false in
/-- The original mixed tetrahedron with strict face ranges and a checked grouped clock.

The grouped rows certify the normalized clock. The mixed attempt retains
the separate two-sided directional range of the original polynomial.
-/
public structure BernsteinCrossing (attempt : MixedAttempt readings) where
  /-- The checked table belongs to the same original equation and tetrahedron. -/
  tables : Tables equation box index
  /-- The retained row partition of the original normalized homogeneous table. -/
  rows : Checked tables.polynomial tables.basis
  /-- The power used for the sign-preserving clock normalization. -/
  pivot : Fin (equation.totalDegree + 1)
  /-- Every original row satisfies the group sign condition. -/
  signed : ∀ row, RowSigned readings.label equation.totalDegree pivot.val (rows.candidate.rows.get row)
  /-- The retained range on the original first face is strictly negative. -/
  negative : attempt.firstRange.range.upper < 0
  /-- The retained range on the original last face is strictly positive. -/
  positive : 0 < attempt.lastRange.range.lower

namespace BernsteinCrossing

/-- The original face signs initialize the ordinary bracket of the original polynomial. -/
public theorem faces (crossing : BernsteinCrossing attempt) :
    FaceSigns (box.tetrahedronVertices index) readings.label (spatialEval equation) :=
  attempt.faceSignsOfRanges crossing.negative crossing.positive

/-- The minimum clearance from zero in both original retained face ranges. -/
public def clearance (attempt : MixedAttempt readings) : Rational :=
  min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower

/-- Both original strict face ranges have positive clearance. -/
public theorem clearance_positive (crossing : BernsteinCrossing attempt) : 0 < clearance attempt :=
  by
  apply Basic.lt_min _ crossing.positive
  have strict := Arithmetic.sub_pos_direct crossing.negative
  rwa [show (0 : Rational) - attempt.firstRange.range.upper = -attempt.firstRange.range.upper by ring1] at strict

/-- Half the retained face clearance leaves strict room for clipping near-root points. -/
public def halfClearance (attempt : MixedAttempt readings) : Rational :=
  clearance attempt / 2

/-- Half the original face clearance is strictly positive. -/
public theorem halfClearance_pos (crossing : BernsteinCrossing attempt) : 0 < halfClearance attempt :=
  Field.div_pos_direct crossing.clearance_positive (by decide)

private theorem twiceHalf (attempt : MixedAttempt readings) :
    halfClearance attempt + halfClearance attempt = clearance attempt := by
  unfold halfClearance
  rw [Fraction.Field.div_eq_mul_inv_direct, show (2 : Rational)⁻¹ = 1 / 2 by decide,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  rw [show clearance attempt * 2⁻¹ + clearance attempt * 2⁻¹ =
    clearance attempt * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) by ring1,
    show (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 by decide]
  ring1

private abbrev read (_attempt : MixedAttempt readings) (fiber : TetraFiber readings.label) : Rational → Rational :=
  fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)

/-- The original face clearances bound the exact endpoint values of each original fiber. -/
public theorem endpoints (attempt : MixedAttempt readings) (fiber : TetraFiber readings.label) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) 0 ≤ -clearance attempt ∧
      clearance attempt ≤ fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) 1 := by
  have first := (attempt.firstRange.contains fiber.first
    (fun vertex outside => fiber.first_off vertex (complementaryLabel outside))).2
  have last := (attempt.lastRange.contains fiber.last
    (fun vertex outside => fiber.last_off vertex (complementaryLabel outside))).1
  constructor
  · rw [fiber.restrict_zero]
    apply first.trans
    have bound := Arithmetic.neg_le_neg_direct
      (Basic.min_le_left (-attempt.firstRange.range.upper) attempt.lastRange.range.lower)
    rwa [show -(-attempt.firstRange.range.upper) = attempt.firstRange.range.upper by ring1] at bound
  · rw [fiber.restrict_one]
    exact (Basic.min_le_right _ _).trans last

/-- The ordinary original value change requires at least twice the retained face clearance. -/
public theorem clearance_add_le_magnitude (_crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label) : clearance attempt + clearance attempt ≤ attempt.slopeMagnitude := by
  have ends := endpoints attempt fiber
  have step := attempt.restrict_abs_sub_le fiber (first := 0) (last := 1) (by decide) (by decide)
  rw [show Fraction.abs ((1 : Rational) - 0) = 1 by decide, Fraction.Field.one_mul] at step
  have gap := Arithmetic.sub_le_sub_direct ends.2 ends.1
  rw [show clearance attempt - -clearance attempt = clearance attempt + clearance attempt by ring1] at gap
  exact gap.trans ((Basic.le_max_left _ _).trans step)

private theorem magnitude_pos (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label) :
    0 < attempt.slopeMagnitude :=
  (Arithmetic.add_pos_of_pos_of_nonneg_direct crossing.clearance_positive crossing.clearance_positive.le).trans_le
    (crossing.clearance_add_le_magnitude fiber)

/-- The uniform endpoint trim is half the strict face clearance divided by the original value modulus. -/
public def trim (attempt : MixedAttempt readings) : Rational :=
  halfClearance attempt / attempt.slopeMagnitude

private theorem trim_pos (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label) :
    0 < trim attempt :=
  Field.div_pos_direct crossing.halfClearance_pos (crossing.magnitude_pos fiber)

private theorem trim_mul_magnitude (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label) :
    trim attempt * attempt.slopeMagnitude = halfClearance attempt :=
  Fraction.Field.div_mul_cancel_of_ne _ _ (crossing.magnitude_pos fiber).ne'

private theorem trim_le_complement (crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label) : trim attempt ≤ 1 - trim attempt := by
  have magnitude := crossing.magnitude_pos fiber
  have clearanceBound := crossing.clearance_add_le_magnitude fiber
  have clearNonnegative : 0 ≤ clearance attempt := crossing.clearance_positive.le
  have oneClear := (Arithmetic.add_le_add_direct (Basic.le_refl (clearance attempt)) clearNonnegative).trans
    clearanceBound
  rw [show clearance attempt + 0 = clearance attempt by ring1] at oneClear
  apply (Field.div_le_iff_pos magnitude).2
  rw [show (1 - trim attempt) * attempt.slopeMagnitude =
    attempt.slopeMagnitude - trim attempt * attempt.slopeMagnitude by ring1, crossing.trim_mul_magnitude fiber]
  have shifted := Arithmetic.sub_le_sub_right_direct oneClear (halfClearance attempt)
  rw [← twiceHalf attempt, show halfClearance attempt + halfClearance attempt - halfClearance attempt =
    halfClearance attempt by ring1] at shifted
  exact shifted

/-- The retained original seed vertices determine one actual complementary-face fiber. -/
private def seedFiber (attempt : MixedAttempt readings) : TetraFiber readings.label :=
  TetraFiber.ofEdge attempt.first.val attempt.last.val attempt.first.property attempt.last.property

/-- A uniform inner window where the sign-separated normalization has positive floors.

Both endpoints depend on the original retained face ranges and
two-sided slope range. The retained seed edge justifies validity.
-/
public def window (crossing : BernsteinCrossing attempt) : Bounds :=
  ⟨trim attempt, 1 - trim attempt, crossing.trim_le_complement (seedFiber attempt)⟩

/-- The retained inner window has positive lower endpoint. -/
public theorem window_positive (crossing : BernsteinCrossing attempt) : 0 < crossing.window.lower :=
  crossing.trim_pos (seedFiber attempt)

/-- The retained inner window stays strictly below the last original face. -/
public theorem window_before_one (crossing : BernsteinCrossing attempt) : crossing.window.upper < 1 := by
  have bound := Arithmetic.sub_lt_sub_left_direct (crossing.trim_pos (seedFiber attempt)) (1 : Rational)
  rwa [show (1 : Rational) - 0 = 1 by decide] at bound

/-- Bounds from the two original strict face ranges, measured with the original value modulus. -/
public theorem value_bounds (_crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    let value := fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time
    clearance attempt - (1 - time) * attempt.slopeMagnitude ≤ value ∧
      value ≤ -clearance attempt + time * attempt.slopeMagnitude := by
  have ends := endpoints attempt fiber
  have fromFirst := attempt.restrict_abs_sub_le fiber (first := 0) (last := time) (by decide) inside
  rw [show time - 0 = time by ring1, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative inside.1] at fromFirst
  have toLast := attempt.restrict_abs_sub_le fiber (first := time) (last := 1) inside (by decide)
  rw [Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative
    (Arithmetic.sub_nonneg_direct inside.2)] at toLast
  have left := (Basic.le_max_left _ _).trans toLast
  have right := (Basic.le_max_left _ _).trans fromFirst
  change clearance attempt - (1 - time) * attempt.slopeMagnitude ≤ read attempt fiber time ∧
    read attempt fiber time ≤ -clearance attempt + time * attempt.slopeMagnitude
  constructor
  · have move := Arithmetic.add_le_add_direct left (Basic.le_refl (read attempt fiber time))
    rw [show read attempt fiber 1 - read attempt fiber time + read attempt fiber time =
      read attempt fiber 1 by ring1] at move
    have pay := Arithmetic.sub_le_sub_right_direct (ends.2.trans move) ((1 - time) * attempt.slopeMagnitude)
    rwa [show (1 - time) * attempt.slopeMagnitude + read attempt fiber time - (1 - time) * attempt.slopeMagnitude =
      read attempt fiber time by ring1] at pay
  · have move := Arithmetic.add_le_add_direct right ends.1
    rw [show read attempt fiber time - read attempt fiber 0 + read attempt fiber 0 = read attempt fiber time by ring1,
      Fraction.Field.add_comm (time * attempt.slopeMagnitude) (-clearance attempt)] at move
    exact move

private theorem first_fence (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (before : time ≤ trim attempt) :
    read attempt fiber time ≤ -halfClearance attempt := by
  have bounded := Arithmetic.mul_le_mul_of_nonneg_right_direct before attempt.slopeMagnitude_nonnegative
  rw [crossing.trim_mul_magnitude fiber] at bounded
  have paid := Arithmetic.add_le_add_direct (Basic.le_refl (-clearance attempt)) bounded
  rw [show -clearance attempt + halfClearance attempt = -halfClearance attempt by
    rw [← twiceHalf attempt]
    ring1] at paid
  exact (crossing.value_bounds fiber unit).2.trans paid

private theorem last_fence (crossing : BernsteinCrossing attempt) (fiber : TetraFiber readings.label)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (after : 1 - trim attempt ≤ time) :
    halfClearance attempt ≤ read attempt fiber time := by
  have bounded := Arithmetic.sub_le_sub_left_direct after (1 : Rational)
  rw [show 1 - (1 - trim attempt) = trim attempt by ring1] at bounded
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct bounded attempt.slopeMagnitude_nonnegative
  rw [crossing.trim_mul_magnitude fiber] at scaled
  have paid := Arithmetic.sub_le_sub_left_direct scaled (clearance attempt)
  rw [show clearance attempt - halfClearance attempt = halfClearance attempt by
    rw [← twiceHalf attempt]
    ring1] at paid
  exact paid.trans (crossing.value_bounds fiber unit).1

/-- Any original point with residual strictly below half the face clearance belongs to the inner window. -/
public theorem window_contains_of_residual (crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label) {time residual : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤ residual)
    (near : residual < halfClearance attempt) : crossing.window.Contains time := by
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro before
    have fence := crossing.first_fence fiber unit before.le
    have clear := Arithmetic.neg_le_neg_direct fence
    rw [show -(-halfClearance attempt) = halfClearance attempt by ring1] at clear
    exact near.not_ge (clear.trans ((Basic.le_max_right _ _).trans small))
  · apply Arithmetic.le_of_not_gt_direct
    intro after
    have fence := crossing.last_fence fiber unit after.le
    exact near.not_ge (fence.trans ((Basic.le_max_left _ _).trans small))

/-- Half the endpoint trim leaves uniform room for forward original secants near a crossing. -/
public def headroom (attempt : MixedAttempt readings) : Rational :=
  trim attempt / 2

/-- The forward room is strictly positive for each original admissible fiber. -/
public theorem headroom_pos (crossing : BernsteinCrossing attempt) :
    0 < headroom attempt :=
  Field.div_pos_direct (crossing.trim_pos (seedFiber attempt)) (by decide)

/-- A residual at most one quarter of the original face clearance pays a positive right margin.

The actual clock belongs to the inner interval and admits a forward step
of the same size at every clock satisfying the residual bound.
-/
public theorem window_forward_room (crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label) {time residual : Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤ residual)
    (near : residual ≤ halfClearance attempt / 2) :
    crossing.window.Contains time ∧ time + headroom attempt ≤ crossing.window.upper := by
  have halfLe : halfClearance attempt / 2 < halfClearance attempt := by
    apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).2
    have raised := Arithmetic.add_lt_add_left_direct crossing.halfClearance_pos (halfClearance attempt)
    rwa [show halfClearance attempt + 0 = halfClearance attempt by ring1,
      show halfClearance attempt + halfClearance attempt = halfClearance attempt * 2 by ring1] at raised
  refine ⟨crossing.window_contains_of_residual fiber unit small (near.trans_lt halfLe), ?_⟩
  have upperRead := (Basic.le_max_left _ _).trans small
  have lowerRead := (crossing.value_bounds fiber unit).1
  have raw := lowerRead.trans upperRead
  have base := Arithmetic.add_le_add_direct raw (Basic.le_refl ((1 - time) * attempt.slopeMagnitude))
  rw [show clearance attempt - (1 - time) * attempt.slopeMagnitude + (1 - time) * attempt.slopeMagnitude =
    clearance attempt by ring1] at base
  have shifted := Arithmetic.sub_le_sub_right_direct base residual
  rw [show residual + (1 - time) * attempt.slopeMagnitude - residual =
    (1 - time) * attempt.slopeMagnitude by ring1] at shifted
  have part : headroom attempt * attempt.slopeMagnitude = halfClearance attempt / 2 := by
    unfold headroom
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      ← crossing.trim_mul_magnitude fiber]
    ring1
  have paid : (trim attempt + headroom attempt) * attempt.slopeMagnitude ≤ (1 - time) * attempt.slopeMagnitude := by
    have halfTwice : halfClearance attempt / 2 + halfClearance attempt / 2 = halfClearance attempt := by
      have sum : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
      rw [Fraction.Field.div_eq_mul_inv_direct]
      rw [show halfClearance attempt * 2⁻¹ + halfClearance attempt * 2⁻¹ =
        halfClearance attempt * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) by ring1, sum]
      ring1
    have scaled := Arithmetic.sub_le_sub_left_direct near (clearance attempt)
    rw [show clearance attempt - halfClearance attempt / 2 =
      halfClearance attempt + halfClearance attempt / 2 by
        rw [← twiceHalf attempt]
        have middle := congrArg (fun x : Rational => halfClearance attempt + x - halfClearance attempt / 2) halfTwice
        rw [← middle]
        ring1] at scaled
    rw [show (trim attempt + headroom attempt) * attempt.slopeMagnitude =
        trim attempt * attempt.slopeMagnitude + headroom attempt * attempt.slopeMagnitude by ring1,
      crossing.trim_mul_magnitude fiber, part]
    exact scaled.trans shifted
  have clock := Arithmetic.le_of_mul_le_mul_right_direct paid (crossing.magnitude_pos fiber)
  have moved := Arithmetic.add_le_add_direct clock (Basic.le_refl (time - trim attempt))
  rw [show trim attempt + headroom attempt + (time - trim attempt) = time + headroom attempt by ring1,
    show 1 - time + (time - trim attempt) = 1 - trim attempt by ring1] at moved
  exact moved

/-- A rational padding for any original residual, measured in the same affine clock.

The normalized bound applies inside the inner window. A residual at least
half the original face clearance pays one full unit of clock length.
-/
public def padding (crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label) (residual : Rational) : Rational :=
  max (RowSigned.residualPad crossing.tables crossing.rows fiber crossing.pivot crossing.window
    crossing.window_positive crossing.window_before_one residual)
    (residual / halfClearance attempt)

/-- The retained padding selects the larger of its two original residual payments. -/
public theorem padding_eq (crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label) (residual : Rational) :
    crossing.padding fiber residual =
      max (RowSigned.residualPad crossing.tables crossing.rows fiber crossing.pivot crossing.window
        crossing.window_positive crossing.window_before_one residual) (residual / halfClearance attempt) := (rfl)

/-- An original residual bounds distance to an original retained bracket at every depth.

Intersect the bracket with the certified inner window for the proof.
The input bracket and its endpoint observations stay on the original
equation and continue to be the values used by the section sample.
-/
public theorem bracket_contains_of_residual (crossing : BernsteinCrossing attempt)
    (fiber : TetraFiber readings.label)
    (retained : Bracket (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)) 0)
    (unit : 0 ≤ retained.interval.lower ∧ retained.interval.upper ≤ 1) {time residual : Rational}
    (inside : 0 ≤ time ∧ time ≤ 1)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤ residual) :
    let pad := crossing.padding fiber residual
    retained.interval.lower - pad ≤ time ∧ time ≤ retained.interval.upper + pad := by
  let window := crossing.window
  change _ - crossing.padding fiber residual ≤ time ∧ time ≤ _ + crossing.padding fiber residual
  have loUnit : 0 ≤ retained.interval.lower ∧ retained.interval.lower ≤ 1 :=
    ⟨unit.1, retained.interval.valid.trans unit.2⟩
  have hiUnit : 0 ≤ retained.interval.upper ∧ retained.interval.upper ≤ 1 :=
    ⟨unit.1.trans retained.interval.valid, unit.2⟩
  by_cases near : residual < halfClearance attempt
  · have loBelow : retained.interval.lower ≤ window.upper := by
      apply Arithmetic.le_of_not_gt_direct
      intro outside
      have fence := crossing.last_fence fiber loUnit outside.le
      have below := retained.below
      rw [retained.lower_eq] at below
      exact crossing.halfClearance_pos.not_ge (fence.trans below)
    have hiAbove : window.lower ≤ retained.interval.upper := by
      apply Arithmetic.le_of_not_gt_direct
      intro outside
      have fence := crossing.first_fence fiber hiUnit outside.le
      have above := retained.above
      rw [retained.upper_eq] at above
      have nonpositive := Arithmetic.neg_le_neg_direct (above.trans fence)
      rw [show -(-halfClearance attempt) = halfClearance attempt by ring1,
        show -(0 : Rational) = 0 by decide] at nonpositive
      exact crossing.halfClearance_pos.not_ge nonpositive
    let clipped : Bounds :=
      ⟨max retained.interval.lower window.lower, min retained.interval.upper window.upper,
        Basic.max_le (Basic.le_min retained.interval.valid loBelow) (Basic.le_min hiAbove window.valid)⟩
    have windowInside : 0 ≤ window.lower ∧ window.upper ≤ 1 :=
      ⟨crossing.window_positive.le, crossing.window_before_one.le⟩
    have clippedBelow : read attempt fiber clipped.lower ≤ 0 := by
      change read attempt fiber (max retained.interval.lower window.lower) ≤ 0
      rcases Basic.le_total window.lower retained.interval.lower with first | second
      · rw [Basic.max_eq_left first]
        have below := retained.below
        rw [retained.lower_eq] at below
        exact below
      · rw [Basic.max_eq_right second]
        have fence := crossing.first_fence fiber (time := window.lower)
          ⟨windowInside.1, window.valid.trans windowInside.2⟩ (Basic.le_refl _)
        have neg := Arithmetic.neg_le_neg_direct crossing.halfClearance_pos.le
        rw [show -(0 : Rational) = 0 by decide] at neg
        exact fence.trans neg
    have clippedAbove : 0 ≤ read attempt fiber clipped.upper := by
      change 0 ≤ read attempt fiber (min retained.interval.upper window.upper)
      rcases Basic.le_total retained.interval.upper window.upper with first | second
      · rw [Basic.min_eq_left first]
        have above := retained.above
        rw [retained.upper_eq] at above
        exact above
      · rw [Basic.min_eq_right second]
        exact crossing.halfClearance_pos.le.trans
          (crossing.last_fence fiber (time := window.upper)
            ⟨windowInside.1.trans window.valid, windowInside.2⟩ (Basic.le_refl _))
    let view := Bracket.ofInterval (read attempt fiber) 0 clipped clippedBelow clippedAbove
    have refined : view.interval.Refines window := ⟨Basic.le_max_right _ _, Basic.min_le_right _ _⟩
    have nearRead := RowSigned.bracket_contains_of_residual crossing.signed fiber crossing.faces window
      crossing.window_positive crossing.window_before_one view refined
      (crossing.window_contains_of_residual fiber inside small near) small
    let paid := RowSigned.residualPad crossing.tables crossing.rows fiber crossing.pivot window
      crossing.window_positive crossing.window_before_one residual
    change clipped.lower - paid ≤ time ∧ time ≤ clipped.upper + paid at nearRead
    have pad : paid ≤ crossing.padding fiber residual := Basic.le_max_left _ _
    exact ⟨(Arithmetic.sub_le_sub_direct (Basic.le_max_left _ _) pad).trans nearRead.1,
      nearRead.2.trans (Arithmetic.add_le_add_direct (Basic.min_le_left _ _) pad)⟩
  · have enough : halfClearance attempt ≤ residual := Arithmetic.le_of_not_gt_direct near
    have ratio : 1 ≤ residual / halfClearance attempt :=
      (Field.le_div_iff_pos crossing.halfClearance_pos).2 (by rwa [Fraction.Field.one_mul])
    have paid : 1 ≤ crossing.padding fiber residual := ratio.trans (Basic.le_max_right _ _)
    have lo := Arithmetic.sub_le_sub_direct loUnit.2 paid
    have hi := Arithmetic.add_le_add_direct hiUnit.1 paid
    rw [show (1 : Rational) - 1 = 0 by decide] at lo
    rw [show (0 : Rational) + 1 = 1 by decide] at hi
    exact ⟨lo.trans inside.1, inside.2.trans hi⟩

end BernsteinCrossing

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt
