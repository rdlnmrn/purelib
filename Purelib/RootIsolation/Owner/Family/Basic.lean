module

import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.Tactic.Ring
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial

open Purelib.RootIsolation

/-!
# Indexed families of local root owners

A finite family keeps the actual local owner at every displayed index and
positive separation of the retained boxes at distinct indices. The polynomial
and count remain the original correctness-bearing parameters of the family.
-/

namespace Purelib.RootIsolation.Owner.Family.Basic
open Purelib.Data.Gaussian

set_option genInjectivity false in
/-- An explicitly indexed, pairwise-separated family of local root owners.

Each original finite index retains its actual local owner for the same
polynomial. The displayed separation certificate compares their retained
boxes whenever those original indices differ. -/
public structure OwnerFamily (p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) (count :
  Nat) where
  /-- The retained local owner at each original finite index. -/ owner : Fin count → Owner.Local.Basic.LocalOwner p
  /-- Distinct original indices have separated retained owner boxes. -/ pairwiseSeparated : ∀ left right, left ≠ right →
    (owner left).box.Separated (owner right).box

constructive_injectivity OwnerFamily

namespace OwnerFamily

/-- Select an original owner whose closed box excludes the supplied exact point from a family of at least two owners.

The first two original boxes are positively separated. If the first contains
the point, the second excludes it; otherwise the first already supplies the
required original index and finite exclusion certificate.
-/
@[expose] public def avoidingPoint
    {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {count : Nat} (family : OwnerFamily polynomial count) (atLeastTwo : 2 ≤ count) (point : Basic.Canonical) :
    { index : Fin count // ¬(family.owner index).box.Contains point } :=
  let first : Fin count := ⟨0, by omega0⟩
  let second : Fin count := ⟨1, by omega0⟩
  if inside : (family.owner first).box.Contains point then
    ⟨second, fun other =>
      (family.pairwiseSeparated first second (by
        intro equal
        have values := congrArg Fin.val equal
        exact (by decide : ¬((0 : Nat) = 1)) values)).points_ne inside other rfl⟩
  else ⟨first, inside⟩

end OwnerFamily

end Purelib.RootIsolation.Owner.Family.Basic
