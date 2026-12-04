module
public import Purelib.Algebra.Field.ExplicitField

import Mathlib.Algebra.Ring.Defs
import Purelib.Tactic.Ring

open Purelib.Algebra.Field

section
/-!
# Divine Proportions, §2.2–2.3: proportions and identities

The source's elementary identities are stated directly over constructive
commutative rings.  Its three-index antisymmetrization is an explicit six-term
operation, so none of these declarations uses permutations, finite sums, or a
global enumeration.
-/

@[expose] public section

namespace Purelib.LinearAlgebra.Coordinates2.Determinant

variable {K : Type*}

section Identities

variable [CommRing K]

/-- Exercise 2.6: the coordinate-difference identity later used by the
Spread-ratio theorem. -/
theorem exercise_2_6
    (x₁ y₁ x₂ y₂ x₃ y₃ : K) :
    (y₁ - y₂) * (x₃ - x₁) - (y₁ - y₃) * (x₂ - x₁) =
      (y₁ - y₃) * (x₃ - x₂) - (y₂ - y₃) * (x₃ - x₁) := by
  ring1
end Identities

end Purelib.LinearAlgebra.Coordinates2.Determinant

end

end

section
@[expose] public section

namespace Purelib.LinearAlgebra.Coordinates2.Determinant

namespace RationalSphericalCoordinates

variable {K : Type*} [ExplicitField K]

/-- Compute the signed two-by-two determinant from its four entries. -/
def determinantTwo (a b c d : K) : K
  := a * d - b * c
end RationalSphericalCoordinates
end Purelib.LinearAlgebra.Coordinates2.Determinant

end

section
@[expose] public section

namespace Purelib.LinearAlgebra.Coordinates2.Determinant.SpreadDeterminant

variable {K : Type*} [ExplicitField K]

/-- Ordinary two-by-two determinant, used to check the second displayed
matrix literally. -/
def determinantTwo {R : Type*} [CommRing R]
    (a₀₀ a₀₁ a₁₀ a₁₁ : R) : R :=
  a₀₀ * a₁₁ - a₀₁ * a₁₀
end Purelib.LinearAlgebra.Coordinates2.Determinant.SpreadDeterminant

end
