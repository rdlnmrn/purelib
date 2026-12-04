module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# First-order error of finite implicit graph samples

The original polynomial's secant intervals bound its affine remainder.
On a signed normal axis the same remainder bounds the graph's height
prediction, with the actual endpoint residuals paid separately.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The pairing in graph order is the same pairing in the original ambient order. -/
public theorem pairing_graph (normal : Fin 3) (left right : Fin 3 → Rational) :
    let axes := graphAxes normal
    SecantRanges.coordinatePairing left right =
      left axes.t * right axes.t + left axes.r * right axes.r + left normal * right normal := by
  revert normal
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun tail =>
    Fin.cases ?_ (fun impossible => Fin.elim0 impossible) tail) rest)
  · change left 0 * right 0 + left 1 * right 1 + left 2 * right 2 =
      left 1 * right 1 + left 2 * right 2 + left 0 * right 0
    ring1
  · change left 0 * right 0 + left 1 * right 1 + left 2 * right 2 =
      left 2 * right 2 + left 0 * right 0 + left 1 * right 1
    ring1
  · rfl

/-- The actual height increment minus the graph slope prediction at the first point. -/
@[expose] public def sampleError {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (normal : Fin 3) (first last : Fin 3 → Rational) :
    Rational :=
  let axes := graphAxes normal
  let firstSlope := slope (PolynomialJet.gradient derivatives normal first)
  last normal - first normal -
    (firstSlope.x * (last axes.t - first axes.t) + firstSlope.y * (last axes.r - first axes.r))

/-- The predicted height difference reads the original two clocks and both original transverse bases. -/
public theorem sampleError_fibers {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (first last : Fiber box)
    (sameAxis : last.direction = first.direction) (firstClock lastClock : Rational) :
    let axes := graphAxes first.direction
    let firstSlope := slope (PolynomialJet.gradient derivatives first.direction (first.point firstClock))
    sampleError derivatives first.direction (first.point firstClock) (last.point lastClock) =
      lastClock - firstClock -
        (firstSlope.x * (last.base axes.t - first.base axes.t) +
          firstSlope.y * (last.base axes.r - first.base axes.r)) := by
  let axes := graphAxes first.direction
  have distinct := graphAxes_distinct first.direction
  have lastNormal : last.point lastClock first.direction = lastClock := by
    rw [← sameAxis, last.point_direction]
  have lastX : axes.t ≠ last.direction := by
    rw [sameAxis]
    exact distinct.2.1
  have lastY : axes.r ≠ last.direction := by
    rw [sameAxis]
    exact distinct.2.2
  dsimp only [sampleError]
  rw [lastNormal, first.point_direction, first.point_transverse firstClock _ distinct.2.1,
    first.point_transverse firstClock _ distinct.2.2, last.point_transverse lastClock _ lastX,
    last.point_transverse lastClock _ lastY]

/-- The exact graph prediction error is the polynomial's remaining error divided by its original pivot.

The statement uses two points with arbitrary residuals. Multiplication by
the actual normal derivative yields the equation increment minus its
ambient affine error.
-/
public theorem sampleError_mul {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (normal : Fin 3) (first last : Fin 3 → Rational)
    (nonzero : (PolynomialJet.gradient derivatives normal first).s ≠ 0) :
    sampleError derivatives normal first last * (PolynomialJet.gradient derivatives normal first).s =
      (equation.eval last - equation.eval first) - SecantRanges.affineError equation first last := by
  let axes := graphAxes normal
  let gradient := PolynomialJet.gradient derivatives normal first
  let u := last axes.t - first axes.t
  let v := last axes.r - first axes.r
  let w := last normal - first normal
  have normalX := (slope_mul gradient nonzero).1
  have normalY := (slope_mul gradient nonzero).2
  have partials := PolynomialJet.gradient_original derivatives normal first
  have firstRead : gradient.t = (equation.coordinateDerivative axes.t).eval first :=
    congrArg (fun value => value.t) partials
  have lastRead : gradient.r = (equation.coordinateDerivative axes.r).eval first :=
    congrArg (fun value => value.r) partials
  have pivotRead : gradient.s = (equation.coordinateDerivative normal).eval first :=
    PolynomialJet.gradient_pivot derivatives normal first
  calc
    _ = w * gradient.s - ((slope gradient).x * gradient.s) * u -
          ((slope gradient).y * gradient.s) * v := by
      change (w - ((slope gradient).x * u + (slope gradient).y * v)) * gradient.s = _
      ring1
    _ = u * gradient.t + v * gradient.r + w * gradient.s := by
      rw [normalX, normalY]
      ring1
    _ = _ := by
      rw [SecantRanges.affineError, pairing_graph normal, firstRead, lastRead, pivotRead]
      dsimp only [u, v, w, axes]
      ring1

/-- Both original residuals bound the absolute equation difference. -/
private theorem abs_eval_gap_of_residuals {equation : Sparse Rational 3}
    {first last : Fin 3 → Rational} {firstResidual lastResidual : Rational}
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual) :
    Fraction.abs (equation.eval last - equation.eval first) ≤ lastResidual + firstResidual := by
  rw [sub_eq_add_neg]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct lastSmall ((abs_neg_direct _).le.trans firstSmall))

/-- A signed original secant bounds the height gap by the transverse displacement and both residuals.

The intermediate point lies on the last fiber at the first point's
height. Its equation change from the first point uses only the two
transverse coordinates. The height change to the last point uses the
signed secant in that same fiber.
-/
public theorem abs_normalGap_le {equation : Sparse Rational 3} {box : Box}
    (secants : SecantRanges equation box) {lastFiber : Fiber box}
    (sign : StrictSign (secants lastFiber.direction).range)
    {first : Fin 3 → Rational} (firstInside : box.Contains first)
    {lastClock : Rational} (lastInside : (box.axis lastFiber.direction).Contains lastClock)
    {firstResidual lastResidual : Rational}
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval (lastFiber.point lastClock)) ≤ lastResidual) :
    let axes := graphAxes lastFiber.direction
    let magnitude := fun axis => (secants axis).range.magnitude
    Fraction.abs (lastClock - first lastFiber.direction) ≤
      (lastResidual + firstResidual +
        (Fraction.abs (lastFiber.base axes.t - first axes.t) * magnitude axes.t +
          Fraction.abs (lastFiber.base axes.r - first axes.r) * magnitude axes.r)) / sign.margin := by
  dsimp only
  let normal := lastFiber.direction
  let axes := graphAxes normal
  let last := lastFiber.point lastClock
  let middle := lastFiber.point (first normal)
  let magnitude := fun axis => (secants axis).range.magnitude
  have middleInside : box.Contains middle := lastFiber.point_inside (firstInside normal)
  have transverse := secants.abs_eval_sub_le firstInside middleInside
  have distinct := graphAxes_distinct normal
  change Fraction.abs (equation.eval middle - equation.eval first) ≤
    SecantRanges.coordinatePairing (fun coordinate => Fraction.abs (middle coordinate - first coordinate))
      magnitude at transverse
  have x : middle axes.t = lastFiber.base axes.t :=
    lastFiber.point_transverse _ _ distinct.2.1
  have y : middle axes.r = lastFiber.base axes.r :=
    lastFiber.point_transverse _ _ distinct.2.2
  have z : middle normal = first normal := lastFiber.point_direction _
  have zeroAbs : Fraction.abs (0 : Rational) = 0 := by decide
  rw [pairing_graph normal, x, y, z, sub_self, zeroAbs, zero_mul, add_zero] at transverse
  rcases (secants normal).factor (fiber := lastFiber) (firstInside normal) lastInside with
    ⟨factor, factorInside, exactFactor⟩
  have factorPay := sign.margin_le_abs factorInside
  have residuals := abs_eval_gap_of_residuals firstSmall lastSmall
  apply (Field.le_div_iff_pos sign.margin_pos).mpr
  calc
    Fraction.abs (lastClock - first normal) * sign.margin ≤
        Fraction.abs (lastClock - first normal) * Fraction.abs factor :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct factorPay (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs (equation.eval last - equation.eval middle) := by
      rw [exactFactor, abs_mul_direct]
    _ = Fraction.abs ((equation.eval last - equation.eval first) +
        -(equation.eval middle - equation.eval first)) := by
      congr 1
      ring1
    _ ≤ _ := (abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct residuals ((abs_neg_direct _).le.trans transverse))

/-- The original pivot transfers the supplied affine remainder and endpoint residuals to the graph remainder. -/
private theorem abs_sampleError_le_of_remainder {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (normal : Fin 3) {first last : Fin 3 → Rational}
    {floor firstResidual lastResidual remainder : Rational} (positive : 0 < floor)
    (pivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives normal first).s)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual)
    (paid : Fraction.abs (SecantRanges.affineError equation first last) ≤ remainder) :
    Fraction.abs (sampleError derivatives normal first last) ≤
      (lastResidual + firstResidual + remainder) / floor := by
  let derivative := (PolynomialJet.gradient derivatives normal first).s
  let sample := sampleError derivatives normal first last
  have nonzero : derivative ≠ 0 := by
    intro zero
    have impossible := positive.trans_le pivot
    rw [show (PolynomialJet.gradient derivatives normal first).s = 0 from zero] at impossible
    have absZero : Fraction.abs (0 : Rational) = 0 := by decide
    rw [absZero] at impossible
    exact impossible.2 (Basic.le_refl 0)
  have residuals := abs_eval_gap_of_residuals firstSmall lastSmall
  apply (Field.le_div_iff_pos positive).mpr
  calc
    Fraction.abs sample * floor ≤ Fraction.abs sample * Fraction.abs derivative :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct pivot (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs (sample * derivative) := (abs_mul_direct _ _).symm
    _ ≤ _ := by
      rw [sampleError_mul derivatives normal first last nonzero, sub_eq_add_neg]
      exact (abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct residuals ((abs_neg_direct _).le.trans paid))

/-- The graph slope predicts the height difference up to finite ambient widths and both original residuals.

The pivot floor is a positive lower bound on the absolute value of the
first point's original derivative. The secants can use any common box
containing the points, including their coordinate hull. A zero residual
can be supplied for any exact endpoint.
-/
public theorem abs_sampleError_le {equation : Sparse Rational 3} {box localBox : Box}
    (derivatives : DerivativeRanges equation box) (normal : Fin 3)
    (secants : SecantRanges equation localBox) {first last : Fin 3 → Rational}
    (firstInside : localBox.Contains first) (lastInside : localBox.Contains last)
    {floor firstResidual lastResidual : Rational} (positive : 0 < floor)
    (pivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives normal first).s)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual) :
    Fraction.abs (sampleError derivatives normal first last) ≤
      (lastResidual + firstResidual +
        SecantRanges.coordinatePairing (fun coordinate => Fraction.abs (last coordinate - first coordinate))
          (fun coordinate => (secants coordinate).range.width)) / floor := by
  exact abs_sampleError_le_of_remainder derivatives normal positive pivot firstSmall lastSmall
    (secants.abs_affineError_le firstInside lastInside)

/-- A coefficient-computed quadratic remainder bounds the original graph's first-order prediction.

The same original signed pivot pays the two residuals and the
coefficient-computed quadratic term. The diameter is any common
upper bound for the three rational ambient coordinate differences.
-/
public theorem abs_sampleError_le_quadratic {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (normal : Fin 3) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    {radius diameter floor firstResidual lastResidual : Rational}
    (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (last axis - first axis) ≤ diameter)
    (positive : 0 < floor) (pivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives normal first).s)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual) :
    let coefficient := equation.secantWidthCoefficient radius
    Fraction.abs (sampleError derivatives normal first last) ≤
      (lastResidual + firstResidual + (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2) / floor := by
  dsimp only
  exact abs_sampleError_le_of_remainder derivatives normal positive pivot firstSmall lastSmall
    (SecantRanges.abs_affineError_le_of_gaps equation firstInside lastInside magnitudes gaps)

/-- A finite graph Taylor bound using the original transverse coordinates and both residuals.

The signed secant bounds the change in height and also bounds the
original pivot from zero. The ambient diameter used in the quadratic
remainder is computed from the two transverse gaps, their secant
magnitudes, and the original residuals.
-/
public theorem abs_sampleError_le_transverse {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (secants : SecantRanges equation box)
    {lastFiber : Fiber box} (sign : StrictSign (secants lastFiber.direction).range)
    {first : Fin 3 → Rational} (firstInside : box.Contains first)
    {lastClock : Rational} (lastInside : (box.axis lastFiber.direction).Contains lastClock)
    {radius firstResidual lastResidual : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval (lastFiber.point lastClock)) ≤ lastResidual) :
    let normal := lastFiber.direction
    let axes := graphAxes normal
    let xGap := Fraction.abs (lastFiber.base axes.t - first axes.t)
    let yGap := Fraction.abs (lastFiber.base axes.r - first axes.r)
    let transverse := xGap * (secants axes.t).range.magnitude + yGap * (secants axes.r).range.magnitude
    let height := (lastResidual + firstResidual + transverse) / sign.margin
    let diameter := max xGap (max yGap height)
    let coefficient := equation.secantWidthCoefficient radius
    Fraction.abs (sampleError derivatives normal first (lastFiber.point lastClock)) ≤
      (lastResidual + firstResidual + (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2) /
        sign.margin := by
  dsimp only
  let normal := lastFiber.direction
  let axes := graphAxes normal
  let last := lastFiber.point lastClock
  let xGap := Fraction.abs (lastFiber.base axes.t - first axes.t)
  let yGap := Fraction.abs (lastFiber.base axes.r - first axes.r)
  let transverse := xGap * (secants axes.t).range.magnitude + yGap * (secants axes.r).range.magnitude
  let height := (lastResidual + firstResidual + transverse) / sign.margin
  let diameter := max xGap (max yGap height)
  have heightPay : Fraction.abs (lastClock - first normal) ≤ height :=
    abs_normalGap_le secants sign firstInside lastInside firstSmall lastSmall
  have pivot : sign.margin ≤ Fraction.abs (PolynomialJet.gradient derivatives normal first).s := by
    rw [PolynomialJet.gradient_pivot]
    apply sign.margin_le_abs
    rw [(secants normal).range_eq]
    exact equation.derivative_mem_encloseSecant box.axis normal first firstInside
  have distinct := graphAxes_distinct normal
  have gaps (axis : Fin 3) : Fraction.abs (last axis - first axis) ≤ diameter := by
    change Fraction.abs (lastFiber.point lastClock axis - first axis) ≤ diameter
    rcases graphAxes_complete normal axis with same | same | same
    · rw [same, lastFiber.point_transverse lastClock _ distinct.2.1]
      exact Basic.le_max_left _ _
    · rw [same, lastFiber.point_transverse lastClock _ distinct.2.2]
      exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
    · rw [same]
      change Fraction.abs (lastFiber.point lastClock lastFiber.direction - first normal) ≤ diameter
      rw [lastFiber.point_direction]
      exact heightPay.trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))
  exact abs_sampleError_le_quadratic derivatives normal firstInside (lastFiber.point_inside lastInside)
    magnitudes gaps sign.margin_pos pivot firstSmall lastSmall

/-- Two retained lower bracket readings give a finite graph-slope prediction.

Both samples are the actual points on the original fibers. The image
widths come from the same cached endpoint values for those brackets.
The secant intervals use the sample hull, and the positive pivot margin
comes from the accepted original derivative interval.
-/
public theorem lowerBracketSampleError_le {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) {firstFiber lastFiber : Fiber box}
    (firstSecants : AxisSecants equation box firstFiber.direction)
    (lastSecants : AxisSecants equation box lastFiber.direction)
    (firstSign : StrictSign firstSecants.range) (lastSign : StrictSign lastSecants.range)
    (pivot : StrictSign (derivatives.bounds.get firstFiber.direction))
    (firstBracket : Bracket (firstSecants.orientedEval (fiber := firstFiber) firstSign) 0)
    (lastBracket : Bracket (lastSecants.orientedEval (fiber := lastFiber) lastSign) 0)
    (firstNested : firstBracket.interval.Refines (box.axis firstFiber.direction)) :
    let first := firstFiber.point firstBracket.interval.lower
    let last := lastFiber.point lastBracket.interval.lower
    let secants := SecantRanges.ofEquation equation (Box.between first last)
    Fraction.abs (sampleError derivatives firstFiber.direction first last) ≤
      (lastBracket.image.width + firstBracket.image.width +
        SecantRanges.coordinatePairing (fun coordinate => Fraction.abs (last coordinate - first coordinate))
          (fun coordinate => (secants coordinate).range.width)) / pivot.margin := by
  dsimp only
  let first := firstFiber.point firstBracket.interval.lower
  let last := lastFiber.point lastBracket.interval.lower
  have firstInside : box.Contains first :=
    firstFiber.point_inside ⟨firstNested.1, firstBracket.interval.valid.trans firstNested.2⟩
  have firstPivot : pivot.margin ≤ Fraction.abs (PolynomialJet.gradient derivatives firstFiber.direction first).s := by
    rw [PolynomialJet.gradient_pivot]
    exact pivot.margin_le_abs (derivatives.contains firstFiber.direction firstInside)
  exact abs_sampleError_le derivatives firstFiber.direction _ (Box.between_contains_first first last)
    (Box.between_contains_last first last) pivot.margin_pos firstPivot
    (firstSecants.lower_residual_le firstSign firstBracket) (lastSecants.lower_residual_le lastSign lastBracket)

/-- The transverse Taylor estimate for two actual bracket readings of the original polynomial.

Each residual is the corresponding cached image width. These widths
shrink with the original parameter brackets by
`AxisSecants.image_width_le`.
-/
public theorem lowerBracketSampleError_le_transverse {equation : Sparse Rational 3} {box : Box}
    (derivatives : DerivativeRanges equation box) (secants : SecantRanges equation box)
    {firstFiber lastFiber : Fiber box}
    (firstSign : StrictSign (secants firstFiber.direction).range)
    (lastSign : StrictSign (secants lastFiber.direction).range)
    (firstBracket : Bracket ((secants firstFiber.direction).orientedEval (fiber := firstFiber) firstSign) 0)
    (lastBracket : Bracket ((secants lastFiber.direction).orientedEval (fiber := lastFiber) lastSign) 0)
    (firstNested : firstBracket.interval.Refines (box.axis firstFiber.direction))
    (lastNested : lastBracket.interval.Refines (box.axis lastFiber.direction))
    {radius : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius) :
    let normal := lastFiber.direction
    let axes := graphAxes normal
    let first := firstFiber.point firstBracket.interval.lower
    let last := lastFiber.point lastBracket.interval.lower
    let residual := lastBracket.image.width + firstBracket.image.width
    let xGap := Fraction.abs (lastFiber.base axes.t - first axes.t)
    let yGap := Fraction.abs (lastFiber.base axes.r - first axes.r)
    let transverse := xGap * (secants axes.t).range.magnitude + yGap * (secants axes.r).range.magnitude
    let diameter := max xGap (max yGap ((residual + transverse) / lastSign.margin))
    let coefficient := equation.secantWidthCoefficient radius
    Fraction.abs (sampleError derivatives normal first last) ≤
      (residual + (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2) / lastSign.margin := by
  dsimp only
  have firstInside := firstFiber.point_inside
    (parameter := firstBracket.interval.lower) ⟨firstNested.1, firstBracket.interval.valid.trans firstNested.2⟩
  have lastInside : (box.axis lastFiber.direction).Contains lastBracket.interval.lower :=
    ⟨lastNested.1, lastBracket.interval.valid.trans lastNested.2⟩
  exact abs_sampleError_le_transverse derivatives secants lastSign firstInside lastInside magnitudes
    ((secants firstFiber.direction).lower_residual_le firstSign firstBracket)
    ((secants lastFiber.direction).lower_residual_le lastSign lastBracket)

end Purelib.Geometry.Surfaces.Implicit.Graph
