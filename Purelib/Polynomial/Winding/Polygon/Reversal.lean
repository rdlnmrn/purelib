module

public import Purelib.Polynomial.Winding.Polygon.Basic
public import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Winding.Edge.Reparameterization
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Tactic.Ring

/-!
# Original polynomial winding under whole-word reversal

The actual original terminal vertex starts the reversed complete vertex
word. Every original affine occurrence is traversed once in reverse order;
its original polynomial winding reading changes sign by exact reparameterization.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Reversal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial.Winding

/-- The actual raw reading of the reversed original vertex word is the negative of its original raw reading. -/
theorem chainRaw_reverse (polynomial : CoefficientPolynomial) (start : Canonical) (vertices : List Canonical) :
    Basic.chainRaw polynomial (Chain.terminal start vertices) (Chain.reversedTargets start vertices) =
      -Basic.chainRaw polynomial start vertices := by
  induction vertices generalizing start with
  | nil =>
      change (0 : Int) = -0
      decide
  | cons finish remaining retained =>
      rewrite [Chain.reversedTargets_cons, Basic.chainRaw_append]
      dsimp only [Chain.terminal]
      rewrite [Chain.terminal_reversedTargets]
      dsimp only [Basic.chainRaw]
      rewrite [retained finish, Edge.Reparameterization.segment_doubledWinding_reverse]
      ring1

end Purelib.Polynomial.Winding.Polygon.Reversal
