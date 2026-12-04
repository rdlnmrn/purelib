module

import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
meta import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
meta import Purelib.Data.Rat.Fraction.Arithmetic

/-! Ordinary-import checks for reversal of original strict crossings. -/

namespace TestPurelib.Geometry.TriangleStrictCrossingReversal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Triangles.BoxRefinement

/-- Reversal retains the original point and first parameter and complements the second. -/
example {a b c d : Canonical} (value : DiagonalCrossing a b c d) :
    value.reverseSecond.crossing = value.crossing ∧
      value.reverseSecond.firstTime = value.firstTime ∧
      value.reverseSecond.secondTime = (1 : Rational) - value.secondTime :=
  ⟨rfl, rfl, rfl⟩

/-- Arbitrary strict witnesses transfer to the reversed original segment. -/
example {a b c d : Canonical} (value : DiagonalCrossing a b c d) (strict : value.Strict) :
    value.reverseSecond.Strict := value.reverseSecond_strict strict

/-- Arbitrary retained attempts preserve the decision's crossing weight. -/
example {a b c d : Canonical} (work : DiagonalCrossing.Attempt a b c d)
    (result : DiagonalCrossing.Intersection work) (reversed : DiagonalCrossing.Attempt a d c b)
    (reversedResult : DiagonalCrossing.Intersection reversed) :
    (work.strictComplete result).val.weight = (reversed.strictComplete reversedResult).val.weight :=
  work.strictComplete_weight_reverseSecond result reversed reversedResult

/-- Read the complete classifier's crossing weight on the actual attempt. -/
private def weight (a b c d : Canonical) : Nat :=
  let work := DiagonalCrossing.attempt a b c d
  (work.strictComplete work.intersection).val.weight

/- Endpoint contact, equal segments, collapsed points and a proper crossing. -/
/-- info: [0, 0, 1, 1, 1, 1, 1, 1, 1, 1] -/
#guard_msgs in
#eval [weight ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  weight ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩,
  weight ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  weight ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨0, 0⟩,
  weight ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  weight ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  weight ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  weight ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩,
  weight ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩,
  weight ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 0⟩ ⟨1, -1⟩]

end TestPurelib.Geometry.TriangleStrictCrossingReversal
