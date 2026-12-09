module

public import Purelib.Algebra.Galois.OrderedExtension
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! First-order Horner bounds under order-preserving coefficient embeddings. -/

namespace Purelib.Algebra.Galois.ArchimedeanOrderedField

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Basic (DensePolynomial)
open Derivative

variable {K L : Type*} [ExplicitField K] [ExplicitField L]

public section

set_option genInjectivity false in
/-- An order-preserving map of explicit ordered fields. -/
structure OrderEmbedding (source : ArchimedeanOrderedField K) (target : ArchimedeanOrderedField L) where
  /-- The actual scalar homomorphism. -/
  ringMap : RingMap K L
  /-- Strict positivity is preserved by the scalar inclusion. -/
  map_pos : ∀ {x}, source.Pos x → target.Pos (ringMap.toFun x)

constructive_injectivity OrderEmbedding

namespace OrderEmbedding

variable {source : ArchimedeanOrderedField K} {target : ArchimedeanOrderedField L}

/-- An order embedding reflects as well as preserves strict positivity. -/
theorem pos_iff (map : OrderEmbedding source target) (x : K) :
    target.Pos (map.ringMap.toFun x) ↔ source.Pos x := by
  refine ⟨fun positive => ?_, map.map_pos⟩
  rcases source.trichotomy x with zero | direct | negative
  · rw [zero, map.ringMap.map_zero] at positive
    exact (target.not_pos_zero positive).elim
  · exact direct
  · have opposite := map.map_pos negative
    rw [map.ringMap.map_neg] at opposite
    exact (target.not_pos_neg_of_pos positive opposite).elim

/-- An order embedding preserves nonnegativity. -/
theorem nonneg (map : OrderEmbedding source target) {x : K} (bound : source.Nonneg x) :
    target.Nonneg (map.ringMap.toFun x) := by
  rcases bound with zero | positive
  · exact .inl ((congrArg map.ringMap.toFun zero).trans map.ringMap.map_zero)
  · exact .inr (map.map_pos positive)

/-- An order embedding reflects as well as preserves nonnegativity. -/
theorem nonneg_iff (map : OrderEmbedding source target) (x : K) :
    target.Nonneg (map.ringMap.toFun x) ↔ source.Nonneg x := by
  refine ⟨fun bound => ?_, map.nonneg⟩
  rcases bound with zero | positive
  · rcases source.trichotomy x with rfl | pos | neg
    · exact .inl rfl
    · have h := map.map_pos pos
      rw [zero] at h
      exact (target.not_pos_zero h).elim
    · have h := map.map_pos neg
      rw [map.ringMap.map_neg, zero, show -(0 : L) = 0 by ring1] at h
      exact (target.not_pos_zero h).elim
  · exact .inr ((map.pos_iff x).mp positive)

/-- An order embedding preserves weak inequality. -/
theorem le (map : OrderEmbedding source target) {x y : K} (bound : source.Le x y) :
    target.Le (map.ringMap.toFun x) (map.ringMap.toFun y) := by
  change target.Nonneg (map.ringMap.toFun y - map.ringMap.toFun x)
  rw [← map.ringMap.map_sub]
  exact map.nonneg bound

/-- An order embedding reflects as well as preserves weak inequality. -/
theorem le_iff (map : OrderEmbedding source target) (x y : K) :
    target.Le (map.ringMap.toFun x) (map.ringMap.toFun y) ↔ source.Le x y := by
  change target.Nonneg (map.ringMap.toFun y - map.ringMap.toFun x) ↔ source.Nonneg (y - x)
  rw [← map.ringMap.map_sub]
  exact map.nonneg_iff (y - x)

/-- An order embedding preserves strict inequality. -/
theorem lt (map : OrderEmbedding source target) {x y : K} (bound : source.Lt x y) :
    target.Lt (map.ringMap.toFun x) (map.ringMap.toFun y) := by
  change target.Pos (map.ringMap.toFun y - map.ringMap.toFun x)
  rw [← map.ringMap.map_sub]
  exact map.map_pos bound

/-- An order embedding reflects as well as preserves strict inequality. -/
theorem lt_iff (map : OrderEmbedding source target) (x y : K) :
    target.Lt (map.ringMap.toFun x) (map.ringMap.toFun y) ↔ source.Lt x y := by
  change target.Pos (map.ringMap.toFun y - map.ringMap.toFun x) ↔ source.Pos (y - x)
  rw [← map.ringMap.map_sub]
  exact map.pos_iff (y - x)

/-- An order embedding commutes with the field absolute value. -/
theorem abs (map : OrderEmbedding source target) (x : K) :
    target.abs (map.ringMap.toFun x) = map.ringMap.toFun (source.abs x) := by
  rcases source.trichotomy x with zero | positive | negative
  · rw [zero, source.abs_zero, map.ringMap.map_zero, target.abs_zero]
  · rw [target.abs_of_pos (map.map_pos positive), source.abs_of_pos positive]
  · rw [target.abs_of_not_pos (fun direct => source.not_pos_neg_of_pos ((map.pos_iff x).mp direct) negative),
      source.abs_of_not_pos (fun direct => source.not_pos_neg_of_pos direct negative), map.ringMap.map_neg]

end OrderEmbedding

set_option genInjectivity false in
/-- Horner ceilings for the value, first derivative, and quadratic remainder. -/
structure TaylorBounds (K : Type*) where
  /-- The coefficient bound for the value. -/
  value : K
  /-- The coefficient bound for the derivative. -/
  slope : K
  /-- The bound on the remainder divided by the squared displacement. -/
  remainder : K

constructive_injectivity TaylorBounds

namespace TaylorBounds

/-- Advance the bounds by the multiplication and addition of one Horner step. -/
@[expose] def step (order : ArchimedeanOrderedField K) (radius : K) (bounds : TaylorBounds K)
    (coefficient : K) : TaylorBounds K :=
  ⟨bounds.value * radius + order.abs coefficient, bounds.slope * radius + bounds.value,
    bounds.remainder * radius + bounds.slope⟩

/-- Compute the bounds by a single finite scan of the original coefficient table. -/
@[expose] def ofPolynomial (order : ArchimedeanOrderedField K) (radius : K)
    (polynomial : DensePolynomial K) : TaylorBounds K :=
  polynomial.coeffs.foldl (step order radius) ⟨0, 0, 0⟩

/-- Every bound is nonnegative at a nonnegative radius. -/
theorem nonnegative (order : ArchimedeanOrderedField K) {radius : K} (radiusNonnegative : order.Nonneg radius)
    (polynomial : DensePolynomial K) :
    let bounds := ofPolynomial order radius polynomial
    order.Nonneg bounds.value ∧ order.Nonneg bounds.slope ∧ order.Nonneg bounds.remainder := by
  suffices go : ∀ (coefficients : List K) (bounds : TaylorBounds K),
      order.Nonneg bounds.value → order.Nonneg bounds.slope → order.Nonneg bounds.remainder →
      let result := coefficients.foldl (step order radius) bounds
      order.Nonneg result.value ∧ order.Nonneg result.slope ∧ order.Nonneg result.remainder from
    go polynomial.coeffs ⟨0, 0, 0⟩ order.nonneg_zero order.nonneg_zero order.nonneg_zero
  intro coefficients
  induction coefficients with
  | nil => exact fun _ value slope remainder => ⟨value, slope, remainder⟩
  | cons c tail previous =>
    intro bounds value slope remainder
    apply previous (step order radius bounds c)
    · exact order.nonneg_add (order.nonneg_mul value radiusNonnegative) (order.abs_nonneg c)
    · exact order.nonneg_add (order.nonneg_mul slope radiusNonnegative) value
    · exact order.nonneg_add (order.nonneg_mul remainder radiusNonnegative) slope

/-- Inductive Horner invariant bounding value, slope, and quadratic Taylor remainder along a coefficient fold. -/
private theorem hornerTaylor {source : ArchimedeanOrderedField K} {target : ArchimedeanOrderedField L}
    (embedding : OrderEmbedding source target) {radius : K} {x y : L}
    (radiusNonnegative : source.Nonneg radius)
    (xBound : target.Le (target.abs x) (embedding.ringMap.toFun radius))
    (yBound : target.Le (target.abs y) (embedding.ringMap.toFun radius)) :
    ∀ (coefficients : List K) (bounds : TaylorBounds K) (valueX valueY slope : L),
    source.Nonneg bounds.value → source.Nonneg bounds.slope → source.Nonneg bounds.remainder →
    target.Le (target.abs valueX) (embedding.ringMap.toFun bounds.value) →
    target.Le (target.abs slope) (embedding.ringMap.toFun bounds.slope) →
    target.Le (target.abs (valueY - valueX - slope * (y - x)))
      (embedding.ringMap.toFun bounds.remainder * target.abs (y - x) ^ 2) →
    let finalX := (coefficients.map embedding.ringMap.toFun).foldl (evalDerivativeStep x) (valueX, slope)
    let finalY := (coefficients.map embedding.ringMap.toFun).foldl (fun a c => a * y + c) valueY
    let b := coefficients.foldl (TaylorBounds.step source radius) bounds
    target.Le (target.abs finalX.1) (embedding.ringMap.toFun b.value) ∧
      target.Le (target.abs finalX.2) (embedding.ringMap.toFun b.slope) ∧
      target.Le (target.abs (finalY - finalX.1 - finalX.2 * (y - x)))
        (embedding.ringMap.toFun b.remainder * target.abs (y - x) ^ 2) := by
  intro coefficients
  induction coefficients with
  | nil => exact fun _ _ _ _ _ _ _ value slope remainder => ⟨value, slope, remainder⟩
  | cons c tail previous =>
    intro bounds vx vy dx bNonneg dNonneg eNonneg boundValue boundSlope boundError
    let φ := embedding.ringMap
    apply previous (TaylorBounds.step source radius bounds c)
      (vx * x + φ.toFun c) (vy * y + φ.toFun c) (dx * x + vx)
    · exact source.nonneg_add (source.nonneg_mul bNonneg radiusNonnegative) (source.abs_nonneg c)
    · exact source.nonneg_add (source.nonneg_mul dNonneg radiusNonnegative) bNonneg
    · exact source.nonneg_add (source.nonneg_mul eNonneg radiusNonnegative) dNonneg
    · change target.Le (target.abs (vx * x + φ.toFun c))
        (φ.toFun (bounds.value * radius + source.abs c))
      rw [φ.map_add, φ.map_mul, ← embedding.abs c]
      apply target.le_trans (target.abs_add_le _ _)
      rw [target.abs_mul]
      exact target.add_le_add
        (target.le_trans (target.mul_le_mul_of_nonneg_right boundValue (target.abs_nonneg x))
          (target.mul_le_mul_of_nonneg_left (embedding.nonneg bNonneg) xBound)) (target.le_refl _)
    · change target.Le (target.abs (dx * x + vx)) (φ.toFun (bounds.slope * radius + bounds.value))
      rw [φ.map_add, φ.map_mul]
      apply target.le_trans (target.abs_add_le _ _)
      rw [target.abs_mul]
      exact target.add_le_add
        (target.le_trans (target.mul_le_mul_of_nonneg_right boundSlope (target.abs_nonneg x))
          (target.mul_le_mul_of_nonneg_left (embedding.nonneg dNonneg) xBound)) boundValue
    · change target.Le (target.abs
        ((vy * y + φ.toFun c) - (vx * x + φ.toFun c) - (dx * x + vx) * (y - x)))
        (φ.toFun (bounds.remainder * radius + bounds.slope) * target.abs (y - x) ^ 2)
      have expand : (vy * y + φ.toFun c) - (vx * x + φ.toFun c) - (dx * x + vx) * (y - x) =
          (vy - vx - dx * (y - x)) * y + dx * ((y - x) * (y - x)) := by ring1
      rw [expand, φ.map_add, φ.map_mul]
      apply target.le_trans (target.abs_add_le _ _)
      rw [target.abs_mul, target.abs_mul, target.abs_mul, ← pow_two]
      have displacementNonneg : target.Nonneg (target.abs (y - x) ^ 2) := by
        rw [pow_two]
        exact target.nonneg_mul (target.abs_nonneg _) (target.abs_nonneg _)
      have first := target.le_trans (target.mul_le_mul_of_nonneg_right boundError (target.abs_nonneg y))
        (target.mul_le_mul_of_nonneg_left
          (target.nonneg_mul (embedding.nonneg eNonneg) displacementNonneg) yBound)
      have last := target.mul_le_mul_of_nonneg_right boundSlope displacementNonneg
      have sum := target.add_le_add first last
      exact target.le_trans sum (by
        change target.Le
          (φ.toFun bounds.remainder * target.abs (y - x) ^ 2 * φ.toFun radius +
            φ.toFun bounds.slope * target.abs (y - x) ^ 2) _
        rw [show φ.toFun bounds.remainder * target.abs (y - x) ^ 2 * φ.toFun radius +
            φ.toFun bounds.slope * target.abs (y - x) ^ 2 =
            (φ.toFun bounds.remainder * φ.toFun radius + φ.toFun bounds.slope) * target.abs (y - x) ^ 2 by ring1]
        exact target.le_refl _)

/-- Evaluating the Horner value-and-derivative fold in a characteristic-zero extension
matches evaluating the polynomial-level derivative fold without requiring `DecidableEq L`. -/
private theorem evalDerivativeStep_foldl [DecidableEq K] (charZero : CharZeroField K)
    (φ : RingMap K L) (x : L) :
    ∀ (coefficients : List K) (value deriv : DensePolynomial K),
      (coefficients.map φ.toFun).foldl (evalDerivativeStep x)
          (evalPolyRing φ value x, evalPolyRing φ deriv x) =
        (evalPolyRing φ (coefficients.foldl derivativeStep (value, deriv)).1 x,
          evalPolyRing φ (coefficients.foldl derivativeStep (value, deriv)).2 x) := by
  have shiftEval (q : DensePolynomial K) :
      evalPolyRing φ (DensePolynomial.shift 1 q) x = evalPolyRing φ q x * x := by
    let indet : DensePolynomial K := ⟨[1, 0]⟩
    have indetEval : evalPolyRing φ indet x = x := by
      unfold evalPolyRing indet
      rw [List.map_cons, List.map_cons, List.map_nil, evalRingCoeffs_cons, evalRingCoeffs_cons]
      change φ.toFun 1 * x ^ 1 + (φ.toFun 0 * x ^ 0 + 0) = x
      rw [φ.map_one, φ.map_zero, pow_one, pow_zero, one_mul, zero_mul, add_zero, add_zero]
    have congr := evalPolyRing_eval_congr charZero φ x (p := DensePolynomial.shift 1 q) (q := q * indet) (fun t => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_shift, pow_one]
      have indetAt : indet.eval t = t := by
        change (0 * t + 1) * t + 0 = t
        ring1
      rw [indetAt])
    rw [evalPolyRing_mul charZero, indetEval] at congr
    exact congr
  intro coefficients
  induction coefficients with
  | nil => intro value deriv; rfl
  | cons c tail ih =>
    intro value deriv
    simp only [List.map_cons, List.foldl_cons, evalDerivativeStep, derivativeStep]
    have hVal : evalPolyRing φ (DensePolynomial.shift 1 value + DensePolynomial.constant c) x =
        evalPolyRing φ value x * x + φ.toFun c := by
      rw [evalPolyRing_add charZero, shiftEval, evalPolyRing_constant]
    have hDer : evalPolyRing φ (DensePolynomial.shift 1 deriv + value) x =
        evalPolyRing φ deriv x * x + evalPolyRing φ value x := by
      rw [evalPolyRing_add charZero, shiftEval]
    rw [← hVal, ← hDer]
    exact ih _ _

/-- The rational coefficient bounds apply to the same polynomial in an
order-preserving extension, including its first-order Taylor error. -/
theorem eval_bounds [DecidableEq K] {source : ArchimedeanOrderedField K}
    {target : ArchimedeanOrderedField L} (embedding : OrderEmbedding source target)
    (p : DensePolynomial K) {radius : K} {x y : L}
    (xBound : target.Le (target.abs x) (embedding.ringMap.toFun radius))
    (yBound : target.Le (target.abs y) (embedding.ringMap.toFun radius)) :
    let φ := embedding.ringMap
    let bounds := ofPolynomial source radius p
    target.Le (target.abs (evalPolyRing φ p x)) (φ.toFun bounds.value) ∧
      target.Le (target.abs (evalPolyRing φ (derivative p) x)) (φ.toFun bounds.slope) ∧
      target.Le (target.abs
        (evalPolyRing φ p y - evalPolyRing φ p x - evalPolyRing φ (derivative p) x * (y - x)))
        (φ.toFun bounds.remainder * target.abs (y - x) ^ 2) := by
  let φ := embedding.ringMap
  have radiusNonnegative : source.Nonneg radius := by
    have h := target.le_trans (show target.Le 0 (target.abs x) by
      change target.Nonneg (target.abs x - 0)
      rw [show target.abs x - 0 = target.abs x by ring1]
      exact target.abs_nonneg x) xBound
    change target.Nonneg (φ.toFun radius - 0) at h
    rw [show φ.toFun radius - 0 = φ.toFun radius by ring1] at h
    exact (embedding.nonneg_iff radius).mp h
  have folded := evalDerivativeStep_foldl source.charZero φ x p.coeffs 0 0
  rw [evalPolyRing_zero] at folded
  have value : ((p.coeffs.map φ.toFun).foldl (evalDerivativeStep x) (0, 0)).1 =
      evalPolyRing φ p x := by
    rw [folded]
    exact evalPolyRing_eval_congr source.charZero φ x (fun t => by
      have original := eval_original p t
      have step := evalDerivativeStep_foldl source.charZero (RingMap.id K) t p.coeffs 0 0
      rw [evalPolyRing_zero] at step
      have idVal := congrArg Prod.fst step
      rw [evalPolyRing_id] at idVal
      change (p.coeffs.map (RingMap.id K).toFun).foldl (evalDerivativeStep t) (0, 0) = _ at step
      have mapId : p.coeffs.map (RingMap.id K).toFun = p.coeffs := by
        induction p.coeffs with
        | nil => rfl
        | cons a as ih => exact congrArg (a :: ·) ih
      rw [mapId] at idVal
      exact idVal.symm.trans original)
  have slope : ((p.coeffs.map φ.toFun).foldl (evalDerivativeStep x) (0, 0)).2 =
      evalPolyRing φ (derivative p) x :=
    congrArg Prod.snd folded
  have bounds := hornerTaylor embedding radiusNonnegative xBound yBound p.coeffs ⟨0, 0, 0⟩ 0 0 0
    source.nonneg_zero source.nonneg_zero source.nonneg_zero
    (by rw [target.abs_zero, φ.map_zero]; exact target.le_refl _)
    (by rw [target.abs_zero, φ.map_zero]; exact target.le_refl _)
    (by rw [show (0 : L) - 0 - 0 * (y - x) = 0 by ring1, target.abs_zero, φ.map_zero, zero_mul]
        exact target.le_refl _)
  dsimp only at bounds
  rw [value, slope] at bounds
  exact bounds

end TaylorBounds

end

end Purelib.Algebra.Galois.ArchimedeanOrderedField
