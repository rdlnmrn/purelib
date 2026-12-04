module

public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Scalar multiplication in the original quadratic-pair algebra

All operations retain the same scalar ring and quadratic parameter. Scaling
composes and distributes through pair products by coordinate algebra.
-/

public section

namespace Purelib.Algebra.Quadratic.Pair

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {K : Type*} [CommRing K] {radialSquare : K}

/-- The unit scalar scale preserves both original coordinates. -/
theorem scale_one (value : Pair K radialSquare) : scale 1 value = value := by
  apply Pair.ext <;> unfold scale <;> ring1

/-- Successive coordinate scales multiply their original scalar factors. -/
theorem scale_scale (first second : K) (value : Pair K radialSquare) :
    scale first (scale second value) = scale (first * second) value := by
  apply Pair.ext <;> unfold scale <;> ring1

/-- A scalar factor on the left pair scales the original product. -/
theorem scale_mul (factor : K) (left right : Pair K radialSquare) :
    scale factor left * right = scale factor (left * right) := by
  change multiply (scale factor left) right = scale factor (multiply left right)
  apply Pair.ext <;> unfold scale multiply <;> ring1

/-- A scalar factor on the right pair scales the original product. -/
theorem mul_scale (factor : K) (left right : Pair K radialSquare) :
    left * scale factor right = scale factor (left * right) := by
  change multiply left (scale factor right) = scale factor (multiply left right)
  apply Pair.ext <;> unfold scale multiply <;> ring1

/-- The two supplied coordinate scales multiply on the same original pair product. -/
theorem scale_mul_scale (first second : K) (left right : Pair K radialSquare) :
    scale first left * scale second right = scale (first * second) (left * right) := by
  rewrite [scale_mul, mul_scale, scale_scale]
  rfl

/-- Scaling a scalar pair multiplies its retained scalar coordinate. -/
theorem scale_scalar (factor value : K) :
    scale factor (scalar value : Pair K radialSquare) = scalar (factor * value) := by
  apply Pair.ext
  · rfl
  · change factor * 0 = 0
    exact mul_zero factor

end Purelib.Algebra.Quadratic.Pair
