module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# The graph Hessian at finite implicit samples

The dependent derivative at the second sample pays the change in the
graph slope. The exact quotient expansion uses the original first
partial polynomials and the first sample's retained second partials.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- Apply the existing graph Hessian to a transverse displacement. -/
@[expose] public def hessianPrediction (hessian : Matrix Rational) (x y : Rational) : Point Rational :=
  ⟨hessian.a * x + hessian.b * y, hessian.c * x + hessian.d * y⟩

/-- Read the two slope changes left after subtracting the graph Hessian's prediction. -/
@[expose] public def slopeSampleError {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3) (first last : Fin 3 → Rational) : Point Rational :=
  let axes := graphAxes normal
  let initial := PolynomialJet.gradient firstDerivatives normal first
  let firstSlope := slope initial
  let lastSlope := slope (PolynomialJet.gradient firstDerivatives normal last)
  let prediction := hessianPrediction (hessian initial.s (jet.hessian normal first) firstSlope)
    (last axes.t - first axes.t) (last axes.r - first axes.r)
  ⟨lastSlope.x - firstSlope.x - prediction.x, lastSlope.y - firstSlope.y - prediction.y⟩

/-- The original retained first partial has the affine expansion using its own coordinate derivative. -/
private theorem partial_increment {equation : Sparse Rational 3} {box : Box}
    (firstDerivatives : DerivativeRanges equation box) (normal row : Fin 3) (first last : Fin 3 → Rational) :
    let derivative := firstDerivatives.polynomials.get row
    let axes := graphAxes normal
    let entries := fun column => (derivative.coordinateDerivative column).eval first
    derivative.eval last - derivative.eval first =
      SecantRanges.affineError derivative first last +
        ((last axes.t - first axes.t) * entries axes.t +
          (last axes.r - first axes.r) * entries axes.r +
          (last normal - first normal) * entries normal) := by
  dsimp only
  rw [SecantRanges.affineError, pairing_graph normal]
  ring1

/-- The selected Hessian prediction is the original two tangent pairings after multiplication by the first pivot. -/
private theorem prediction_component_mul (pivot : Rational) (nonzero : pivot ≠ 0)
    (ambient : Matrix3 Rational) (initial : Point Rational) (x y : Rational)
    (row : Vector3 Rational) :
    (-pairing ambient row (tangentX initial) / pivot * x +
      -pairing ambient row (tangentY initial) / pivot * y) * pivot =
      -(pairing ambient row ⟨x, y, initial.x * x + initial.y * y⟩) := by
  calc
    _ = (-pairing ambient row (tangentX initial) / pivot * pivot) * x +
        (-pairing ambient row (tangentY initial) / pivot * pivot) * y := by ring1
    _ = _ := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      dsimp only [pairing, tangentX, tangentY, Vector3.dot]
      ring1

/-- The slope quotient's remainder uses the last pivot and the actual height remainder. -/
private theorem quotient_residual {p0 p1 g0 g1 a0 a1 prediction remainderF remainderG w e x y : Rational}
    (rowF rowG : Vector3 Rational) (slope0 : Point Rational)
    (firstSlope : a0 * g0 = -p0) (lastSlope : a1 * g1 = -p1)
    (f : p1 - p0 = remainderF + (x * rowF.t + y * rowF.r + w * rowF.s))
    (g : g1 - g0 = remainderG + (x * rowG.t + y * rowG.r + w * rowG.s))
    (prediction_eq : prediction * g0 = -(x * (rowF.t + a0 * rowG.t) +
      y * (rowF.r + a0 * rowG.r) + (slope0.x * x + slope0.y * y) * (rowF.s + a0 * rowG.s)))
    (height : e = w - (slope0.x * x + slope0.y * y)) :
    (a1 - a0 - prediction) * g1 =
      -remainderF - a0 * remainderG - (rowF.s + a0 * rowG.s) * e - prediction * (g1 - g0) := by
  calc
    _ = (a1 * g1 - a0 * g0) - a0 * (g1 - g0) -
          prediction * g0 - prediction * (g1 - g0) := by ring1
    _ = -(p1 - p0) - a0 * (g1 - g0) - prediction * g0 -
          prediction * (g1 - g0) := by rw [firstSlope, lastSlope]; ring1
    _ = _ := by
      rw [f, g, prediction_eq, height]
      ring1

/-- The actual slope errors multiply by the last pivot to give four explicit residual terms.

These are the two affine errors of the original first partials, the
first-order height error, and the difference between the original pivot
readings. The predicted slopes use the same cached graph Hessian.
-/
public theorem slopeSampleError_mul {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3) (first last : Fin 3 → Rational)
    (firstNonzero : (PolynomialJet.gradient firstDerivatives normal first).s ≠ 0)
    (lastNonzero : (PolynomialJet.gradient firstDerivatives normal last).s ≠ 0) :
    let axes := graphAxes normal
    let initial := PolynomialJet.gradient firstDerivatives normal first
    let final := PolynomialJet.gradient firstDerivatives normal last
    let firstSlope := slope initial
    let ambient := jet.hessian normal first
    let prediction := hessianPrediction (hessian initial.s ambient firstSlope)
      (last axes.t - first axes.t) (last axes.r - first axes.r)
    let height := sampleError firstDerivatives normal first last
    let r := fun axis => SecantRanges.affineError (firstDerivatives.polynomials.get axis) first last
    let error := slopeSampleError jet normal first last
    error.x * final.s = -r axes.t - firstSlope.x * r normal -
        (ambient.ts + firstSlope.x * ambient.ss) * height - prediction.x * (final.s - initial.s) ∧
      error.y * final.s = -r axes.r - firstSlope.y * r normal -
        (ambient.rs + firstSlope.y * ambient.ss) * height - prediction.y * (final.s - initial.s) := by
  dsimp only
  let axes := graphAxes normal
  let initial := PolynomialJet.gradient firstDerivatives normal first
  let final := PolynomialJet.gradient firstDerivatives normal last
  let firstSlope := slope initial
  let lastSlope := slope final
  let ambient := jet.hessian normal first
  let x := last axes.t - first axes.t
  let y := last axes.r - first axes.r
  let w := last normal - first normal
  let r := fun axis => SecantRanges.affineError (firstDerivatives.polynomials.get axis) first last
  let prediction := hessianPrediction (hessian initial.s ambient firstSlope) x y
  let height := sampleError firstDerivatives normal first last
  have initialMultiplier := slope_mul initial firstNonzero
  have finalMultiplier := slope_mul final lastNonzero
  have heightRead : height = w - (firstSlope.x * x + firstSlope.y * y) := rfl
  let rowX : Vector3 Rational := ⟨ambient.tt, ambient.tr, ambient.ts⟩
  let rowY : Vector3 Rational := ⟨ambient.rt, ambient.rr, ambient.rs⟩
  let rowZ : Vector3 Rational := ⟨ambient.st, ambient.sr, ambient.ss⟩
  have pX : final.t - initial.t = r axes.t + (x * rowX.t + y * rowX.r + w * rowX.s) := by
    have position := partial_increment firstDerivatives normal axes.t first last
    change (PolynomialJet.gradient firstDerivatives normal last).t -
      (PolynomialJet.gradient firstDerivatives normal first).t =
        SecantRanges.affineError (firstDerivatives.polynomials.get axes.t) first last +
          (x * (jet.hessian normal first).tt + y * (jet.hessian normal first).tr +
            w * (jet.hessian normal first).ts)
    rw [PolynomialJet.gradient_original firstDerivatives normal last,
      PolynomialJet.gradient_original firstDerivatives normal first, jet.hessian_original,
      firstDerivatives.polynomials_eq]
    dsimp only at position ⊢
    rw [firstDerivatives.polynomials_eq] at position
    exact position
  have pY : final.r - initial.r = r axes.r + (x * rowY.t + y * rowY.r + w * rowY.s) := by
    have position := partial_increment firstDerivatives normal axes.r first last
    change (PolynomialJet.gradient firstDerivatives normal last).r -
      (PolynomialJet.gradient firstDerivatives normal first).r =
        SecantRanges.affineError (firstDerivatives.polynomials.get axes.r) first last +
          (x * (jet.hessian normal first).rt + y * (jet.hessian normal first).rr +
            w * (jet.hessian normal first).rs)
    rw [PolynomialJet.gradient_original firstDerivatives normal last,
      PolynomialJet.gradient_original firstDerivatives normal first, jet.hessian_original,
      firstDerivatives.polynomials_eq]
    dsimp only at position ⊢
    rw [firstDerivatives.polynomials_eq] at position
    exact position
  have pZ : final.s - initial.s = r normal + (x * rowZ.t + y * rowZ.r + w * rowZ.s) := by
    have position := partial_increment firstDerivatives normal normal first last
    change (PolynomialJet.gradient firstDerivatives normal last).s -
      (PolynomialJet.gradient firstDerivatives normal first).s =
        SecantRanges.affineError (firstDerivatives.polynomials.get normal) first last +
          (x * (jet.hessian normal first).st + y * (jet.hessian normal first).sr +
            w * (jet.hessian normal first).ss)
    rw [PolynomialJet.gradient_original firstDerivatives normal last,
      PolynomialJet.gradient_original firstDerivatives normal first, jet.hessian_original,
      firstDerivatives.polynomials_eq]
    dsimp only at position ⊢
    rw [firstDerivatives.polynomials_eq] at position
    exact position
  have predictionX : prediction.x * initial.s =
      -(x * (rowX.t + firstSlope.x * rowZ.t) + y * (rowX.r + firstSlope.x * rowZ.r) +
        (firstSlope.x * x + firstSlope.y * y) * (rowX.s + firstSlope.x * rowZ.s)) := by
    change (-pairing ambient (tangentX firstSlope) (tangentX firstSlope) / initial.s * x +
      -pairing ambient (tangentX firstSlope) (tangentY firstSlope) / initial.s * y) * initial.s = _
    rw [prediction_component_mul _ firstNonzero]
    dsimp only [pairing, tangentX, Matrix3.rowMul, Vector3.dot, rowX, rowZ]
    ring1
  have predictionY : prediction.y * initial.s =
      -(x * (rowY.t + firstSlope.y * rowZ.t) + y * (rowY.r + firstSlope.y * rowZ.r) +
        (firstSlope.x * x + firstSlope.y * y) * (rowY.s + firstSlope.y * rowZ.s)) := by
    change (-pairing ambient (tangentY firstSlope) (tangentX firstSlope) / initial.s * x +
      -pairing ambient (tangentY firstSlope) (tangentY firstSlope) / initial.s * y) * initial.s = _
    rw [prediction_component_mul _ firstNonzero]
    dsimp only [pairing, tangentY, Matrix3.rowMul, Vector3.dot, rowY, rowZ]
    ring1
  constructor
  · exact quotient_residual rowX rowZ firstSlope initialMultiplier.1 finalMultiplier.1 pX pZ
      predictionX heightRead
  · exact quotient_residual rowY rowZ firstSlope initialMultiplier.2 finalMultiplier.2 pY pZ
      predictionY heightRead

/-- Sum the original coordinate secant width coefficients. -/
@[expose] public def affineCoefficient (polynomial : Sparse Rational 3) (radius : Rational) : Rational :=
  let coefficient := polynomial.secantWidthCoefficient radius
  coefficient 0 + coefficient 1 + coefficient 2

/-- The original whole-box secants supply a linear increment coefficient. -/
@[expose] public def incrementCoefficient (polynomial : Sparse Rational 3) (box : Box) : Rational :=
  let axis := SecantRanges.ofEquation polynomial box
  (axis 0).range.magnitude + (axis 1).range.magnitude + (axis 2).range.magnitude

/-- Sum two absolute products using a common bound on the input magnitudes. -/
private theorem abs_pair_le {a b x y diameter : Rational}
    (xSmall : Fraction.abs x ≤ diameter) (ySmall : Fraction.abs y ≤ diameter) :
    Fraction.abs (a * x + b * y) ≤ (Fraction.abs a + Fraction.abs b) * diameter := by
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, add_mul]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct xSmall (Arithmetic.abs_nonneg_direct a))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ySmall (Arithmetic.abs_nonneg_direct b))

/-- The original coordinate gap bounds control the polynomial's full increment. -/
private theorem abs_increment_le (polynomial : Sparse Rational 3) {box : Box}
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    {diameter : Rational} (gaps : ∀ axis, Fraction.abs (last axis - first axis) ≤ diameter) :
    Fraction.abs (polynomial.eval last - polynomial.eval first) ≤
      incrementCoefficient polynomial box * diameter := by
  let axis := SecantRanges.ofEquation polynomial box
  have bounds (i : Fin 3) : Fraction.abs (last i - first i) * (axis i).range.magnitude ≤
      diameter * (axis i).range.magnitude :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (gaps i) (axis i).range.magnitude_nonneg
  exact (axis.abs_eval_sub_le firstInside lastInside).trans
    ((Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (bounds 0) (bounds 1)) (bounds 2)).trans_eq
      (by dsimp only [incrementCoefficient, axis]; ring1))

/-- A scalar upper bound for the exact quotient residual, using the last pivot floor. -/
private theorem abs_quotient_residual_le
    {error pivot remainderF remainderG slope0 vertical height prediction gap : Rational}
    {floor boundF boundG heightBound predictionBound gapBound : Rational}
    (positive : 0 < floor) (pivotFloor : floor ≤ Fraction.abs pivot)
    (identity : error * pivot = -remainderF - slope0 * remainderG - vertical * height - prediction * gap)
    (payF : Fraction.abs remainderF ≤ boundF) (payG : Fraction.abs remainderG ≤ boundG)
    (payHeight : Fraction.abs height ≤ heightBound) (payPrediction : Fraction.abs prediction ≤ predictionBound)
    (payGap : Fraction.abs gap ≤ gapBound) :
    Fraction.abs error ≤
      (boundF + Fraction.abs slope0 * boundG +
        Fraction.abs vertical * heightBound + predictionBound * gapBound) / floor := by
  apply (Field.le_div_iff_pos positive).mpr
  calc
    _ ≤ Fraction.abs error * Fraction.abs pivot :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct pivotFloor (Arithmetic.abs_nonneg_direct error)
    _ = Fraction.abs (error * pivot) := (abs_mul_direct _ _).symm
    _ = Fraction.abs (-remainderF + -(slope0 * remainderG) + -(vertical * height) + -(prediction * gap)) := by
      rw [identity]
      rfl
    _ ≤ _ := by
      apply (abs_add_le_direct _ _).trans
      rw [abs_neg_direct, abs_mul_direct]
      apply Arithmetic.add_le_add_direct
      · apply (abs_add_le_direct _ _).trans
        rw [abs_neg_direct, abs_mul_direct]
        apply Arithmetic.add_le_add_direct
        · apply (abs_add_le_direct _ _).trans
          rw [abs_neg_direct, abs_neg_direct, abs_mul_direct]
          exact Arithmetic.add_le_add_direct payF
            (Arithmetic.mul_le_mul_of_nonneg_left_direct payG (Arithmetic.abs_nonneg_direct slope0))
        · exact Arithmetic.mul_le_mul_of_nonneg_left_direct payHeight (Arithmetic.abs_nonneg_direct vertical)
      · exact Arithmetic.mul_le_mul_direct payPrediction payGap (Arithmetic.abs_nonneg_direct gap)
          ((Arithmetic.abs_nonneg_direct prediction).trans payPrediction)

/-- Bounds for both slope prediction errors from the original retained data.

The quadratic coefficient uses the original first partial polynomials and
the two Hessian rows. The height error is paid by the same two residuals
and the original equation's quadratic coefficient.
-/
@[expose] public def slopeSampleBudget {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3) (first : Fin 3 → Rational) (radius diameter floor residual : Rational) : Point Rational :=
  let axes := graphAxes normal
  let gradient := PolynomialJet.gradient firstDerivatives normal first
  let firstSlope := slope gradient
  let ambient := jet.hessian normal first
  let second := hessian gradient.s ambient firstSlope
  let pivot := firstDerivatives.polynomials.get normal
  let pivotWidth := incrementCoefficient pivot box
  let pivotAffine := affineCoefficient pivot radius
  let square := diameter ^ 2
  let height := (residual + affineCoefficient equation radius * square) / floor
  let bound := fun axis slopeValue vertical firstEntry lastEntry =>
    let rate := Fraction.abs firstEntry + Fraction.abs lastEntry
    let transverse := affineCoefficient (firstDerivatives.polynomials.get axis) radius
    ((transverse + Fraction.abs slopeValue * pivotAffine + rate * pivotWidth) * square +
      Fraction.abs vertical * height) / floor
  ⟨bound axes.t firstSlope.x (ambient.ts + firstSlope.x * ambient.ss) second.a second.b,
    bound axes.r firstSlope.y (ambient.rs + firstSlope.y * ambient.ss) second.c second.d⟩

/-- The graph Hessian budget scales quadratically when width and residual use the same dyadic rate. -/
public theorem slopeSampleBudget_scale {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3) (first : Fin 3 → Rational) (radius diameter floor residual scale : Rational) :
    let coarse := slopeSampleBudget jet normal first radius diameter floor residual
    slopeSampleBudget jet normal first radius (diameter * scale) floor (residual * scale ^ 2) =
      ⟨coarse.x * scale ^ 2, coarse.y * scale ^ 2⟩ := by
  dsimp only [slopeSampleBudget]
  apply Point.ext
  all_goals
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Increasing the residual bound enlarges each original graph Hessian component budget. -/
public theorem slopeSampleBudget_mono_residual {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3) (first : Fin 3 → Rational) (radius diameter floor : Rational)
    (positive : 0 < floor) {residual ceiling : Rational} (bounded : residual ≤ ceiling) :
    let lower := slopeSampleBudget jet normal first radius diameter floor residual
    let upper := slopeSampleBudget jet normal first radius diameter floor ceiling
    lower.x ≤ upper.x ∧ lower.y ≤ upper.y := by
  dsimp only [slopeSampleBudget]
  constructor
  all_goals
    apply Field.divide_mono _ positive
    apply Arithmetic.add_le_add_direct (Basic.le_refl _)
    apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Arithmetic.abs_nonneg_direct _)
    exact Field.divide_mono (Arithmetic.add_le_add_direct bounded (Basic.le_refl _)) positive

/-- The existing graph Hessian predicts the changes of the two actual graph slopes.

The same positive floor bounds both sampled pivot derivatives.
The remainder is quadratic in the common ambient displacement bound,
with the original level residuals paid separately by the same floor.
-/
public theorem abs_slopeSampleError_le_of_pivots {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3)
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    {radius diameter firstResidual lastResidual : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (last axis - first axis) ≤ diameter)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual) {floor : Rational} (positive : 0 < floor)
    (firstPivot : floor ≤ Fraction.abs (PolynomialJet.gradient firstDerivatives normal first).s)
    (lastPivot : floor ≤ Fraction.abs (PolynomialJet.gradient firstDerivatives normal last).s) :
    let error := slopeSampleError jet normal first last
    let budget := slopeSampleBudget jet normal first radius diameter floor (lastResidual + firstResidual)
    Fraction.abs error.x ≤ budget.x ∧ Fraction.abs error.y ≤ budget.y := by
  dsimp only
  let axes := graphAxes normal
  let initial := PolynomialJet.gradient firstDerivatives normal first
  let final := PolynomialJet.gradient firstDerivatives normal last
  let firstSlope := slope initial
  let ambient := jet.hessian normal first
  let second := hessian initial.s ambient firstSlope
  let pivot := firstDerivatives.polynomials.get normal
  let x := last axes.t - first axes.t
  let y := last axes.r - first axes.r
  let height := sampleError firstDerivatives normal first last
  let square := diameter ^ 2
  let heightBound := (lastResidual + firstResidual + affineCoefficient equation radius * square) / floor
  let affine := fun axis => affineCoefficient (firstDerivatives.polynomials.get axis) radius * square
  let pivotRate := incrementCoefficient pivot box
  have regular {value : Rational} (below : floor ≤ Fraction.abs value) : value ≠ 0 := by
    intro zero
    rw [zero, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)] at below
    exact positive.2 below
  have identities := slopeSampleError_mul jet normal first last (regular firstPivot) (regular lastPivot)
  have payHeight : Fraction.abs height ≤ heightBound :=
    abs_sampleError_le_quadratic firstDerivatives normal firstInside lastInside magnitudes gaps positive
      firstPivot firstSmall lastSmall
  have payRemainder (axis : Fin 3) :
      Fraction.abs (SecantRanges.affineError (firstDerivatives.polynomials.get axis) first last) ≤ affine axis :=
    SecantRanges.abs_affineError_le_of_gaps (firstDerivatives.polynomials.get axis)
      firstInside lastInside magnitudes gaps
  have payGap : Fraction.abs (final.s - initial.s) ≤ pivotRate * diameter := by
    change Fraction.abs ((PolynomialJet.gradient firstDerivatives normal last).s -
      (PolynomialJet.gradient firstDerivatives normal first).s) ≤ _
    rw [PolynomialJet.gradient_pivot, PolynomialJet.gradient_pivot]
    have read := firstDerivatives.polynomials_eq normal
    have paid := abs_increment_le pivot firstInside lastInside gaps
    change Fraction.abs ((firstDerivatives.polynomials.get normal).eval last -
      (firstDerivatives.polynomials.get normal).eval first) ≤ _ at paid
    rw [read] at paid
    exact paid
  let prediction := hessianPrediction second x y
  have payX : Fraction.abs prediction.x ≤ (Fraction.abs second.a + Fraction.abs second.b) * diameter :=
    abs_pair_le (gaps axes.t) (gaps axes.r)
  have payY : Fraction.abs prediction.y ≤ (Fraction.abs second.c + Fraction.abs second.d) * diameter :=
    abs_pair_le (gaps axes.t) (gaps axes.r)
  have firstPaid := abs_quotient_residual_le positive lastPivot
    identities.1 (payRemainder axes.t) (payRemainder normal) payHeight payX payGap
  have lastPaid := abs_quotient_residual_le positive lastPivot
    identities.2 (payRemainder axes.r) (payRemainder normal) payHeight payY payGap
  constructor
  · apply firstPaid.trans_eq
    unfold slopeSampleBudget
    dsimp only [affine, square, heightBound, pivotRate, pivot, second, ambient, firstSlope, initial, axes]
    apply congrArg (fun numerator : Rational => numerator / floor)
    ring1
  · apply lastPaid.trans_eq
    unfold slopeSampleBudget
    dsimp only [affine, square, heightBound, pivotRate, pivot, second, ambient, firstSlope, initial, axes]
    apply congrArg (fun numerator : Rational => numerator / floor)
    ring1

/-- The existing graph Hessian predicts the changes of the two actual graph slopes.

The retained original normal secant bounds both sampled pivot derivatives.
The remainder is quadratic in the common ambient displacement bound,
with the original level residuals paid separately by the same floor.
-/
public theorem abs_slopeSampleError_le {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    (normal : Fin 3) (secants : AxisSecants equation box normal) (sign : StrictSign secants.range)
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    {radius diameter firstResidual lastResidual : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (last axis - first axis) ≤ diameter)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual) :
    let error := slopeSampleError jet normal first last
    let budget := slopeSampleBudget jet normal first radius diameter sign.margin (lastResidual + firstResidual)
    Fraction.abs error.x ≤ budget.x ∧ Fraction.abs error.y ≤ budget.y := by
  have pivotRange (point : Fin 3 → Rational) (inside : box.Contains point) :
      secants.range.Contains (PolynomialJet.gradient firstDerivatives normal point).s := by
    rw [PolynomialJet.gradient_pivot, secants.range_eq]
    exact equation.derivative_mem_encloseSecant box.axis normal point inside
  exact abs_slopeSampleError_le_of_pivots jet normal firstInside lastInside magnitudes gaps firstSmall lastSmall
    sign.margin_pos (sign.margin_le_abs (pivotRange first firstInside))
    (sign.margin_le_abs (pivotRange last lastInside))

/-- Two original lower bracket readings satisfy the retained graph Hessian's quadratic estimate.

The same cached bracket observations pay the two level residuals. The
common displacement bound is the largest of the three original
coordinate differences in absolute value.
-/
public theorem lowerBracketSlopeSampleError_le {equation : Sparse Rational 3} {box : Box}
    {firstDerivatives : DerivativeRanges equation box} (jet : PolynomialJet firstDerivatives)
    {firstFiber lastFiber : Fiber box}
    (firstSecants : AxisSecants equation box firstFiber.direction)
    (lastSecants : AxisSecants equation box lastFiber.direction)
    (firstSign : StrictSign firstSecants.range) (lastSign : StrictSign lastSecants.range)
    (firstBracket : Bracket (firstSecants.orientedEval (fiber := firstFiber) firstSign) 0)
    (lastBracket : Bracket (lastSecants.orientedEval (fiber := lastFiber) lastSign) 0)
    (firstNested : firstBracket.interval.Refines (box.axis firstFiber.direction))
    (lastNested : lastBracket.interval.Refines (box.axis lastFiber.direction))
    {radius : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius) :
    let first := firstFiber.point firstBracket.interval.lower
    let last := lastFiber.point lastBracket.interval.lower
    let gap := fun axis => Fraction.abs (last axis - first axis)
    let diameter := max (gap 0) (max (gap 1) (gap 2))
    let error := slopeSampleError jet lastFiber.direction first last
    let budget := slopeSampleBudget jet lastFiber.direction first radius diameter lastSign.margin
      (lastBracket.image.width + firstBracket.image.width)
    Fraction.abs error.x ≤ budget.x ∧ Fraction.abs error.y ≤ budget.y := by
  dsimp only
  let gap := fun axis => Fraction.abs
    (lastFiber.point lastBracket.interval.lower axis - firstFiber.point firstBracket.interval.lower axis)
  let diameter := max (gap 0) (max (gap 1) (gap 2))
  have gaps : ∀ axis : Fin 3, gap axis ≤ diameter := by
    refine Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun tail => Fin.cases ?_ (fun impossible => Fin.elim0 impossible) tail) remaining)
    · exact Basic.le_max_left _ _
    · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
    · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have firstInside := firstFiber.point_inside
    (parameter := firstBracket.interval.lower) ⟨firstNested.1, firstBracket.interval.valid.trans firstNested.2⟩
  have lastInside := lastFiber.point_inside
    (parameter := lastBracket.interval.lower) ⟨lastNested.1, lastBracket.interval.valid.trans lastNested.2⟩
  exact abs_slopeSampleError_le jet lastFiber.direction lastSecants lastSign firstInside lastInside magnitudes gaps
    (firstSecants.lower_residual_le firstSign firstBracket) (lastSecants.lower_residual_le lastSign lastBracket)

end Purelib.Geometry.Surfaces.Implicit.Graph
