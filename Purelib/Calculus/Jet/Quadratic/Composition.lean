module
import Purelib.Calculus.Jet.Quadratic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Calculus.Jet.Quadratic.Composition.Bound
import Purelib.Tactic.Ring
public import Mathlib.Algebra.Field.Defs

open Purelib.Data.Rat.Fraction.Order

section
@[expose] public section

/-!
# Compositional quadratic-remainder certificates

A certificate is a finite tuple of displayed Gaussian rationals.  It records
an exact first-order expansion at one displayed increment and a rational
quadrance bound for its remainder.  Addition, negation, scalar multiplication,
and composition compute new factors from old ones.  Thus a composite
calculation retains an executable remainder budget instead of appealing to
limits, infinitesimals, or an unspecified big-O relation.
-/

namespace Purelib.Calculus.Jet.Quadratic.Basic
namespace Certificate

open Purelib.Calculus.Jet.Quadratic.Basic in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- Compose an inner expansion with an outer expansion at its actual displacement.

The inner increment must have quadrance at most one. The composed slope is the product of slopes, the remainder is the
inner remainder times the outer slope plus the outer remainder, and the factor uses the inner sensitivity to transport
the outer bound. -/
def compose {increment : Basic.Canonical}
    (inner : Certificate increment)
    (outer : Certificate (inner.output - inner.base))
    (unit : Basic.Canonical.normSq increment ≤ 1) : Certificate increment :=
  inner.composeWithSensitivity outer inner.sensitivity inner.sensitivity_nonneg (inner.movement_le unit)

end Certificate

end Purelib.Calculus.Jet.Quadratic.Basic

end
