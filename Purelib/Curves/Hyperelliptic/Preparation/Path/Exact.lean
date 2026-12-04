module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.Clearance
public import Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate.Affine

/-! # Exact regularity of a hyperelliptic family along an affine leg

The original leading coefficient and derivative resultant are composed
with the same oriented affine interval. Finite avoidance of both scalar
polynomials pays a regular specialization at every rational parameter.
A rejected leg retains an actual root of the original offending scalar.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Path

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic (Data)
open Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate (AffineObstruction inspectAffine)

namespace Prepared

variable {family : Bivariate.Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds}

set_option genInjectivity false in
/-- An exact failure of one of the two original scalar regularity conditions. -/
inductive ExactObstruction (data : Prepared family origin direction interval) : Type 1 where
  /-- The original leading coefficient has a rational or named algebraic zero on the leg. -/
  | leading (zero : AffineObstruction data.leading)
  /-- The original derivative resultant has a zero on the leg after the leading check succeeded. -/
  | resultant
      (leading : {retained : Data (family.coeffs.headD 0) origin direction interval // 0 < retained.lowerBound})
      (zero : AffineObstruction data.resultant)

/-- Decide regularity using the same cached affine polynomials and interval.

Each original scalar check either pays the necessary finite refinement
or produces an exact obstruction on the leg. The resultant check retains
the already completed leading-coefficient data.
-/
def inspectExact (data : Prepared family origin direction interval) :
    Sum {retained : Prepared family origin direction interval // retained.Regular} data.ExactObstruction :=
  match inspectAffine data.leading with
  | .inr zero => .inr (.leading zero)
  | .inl leading =>
    match inspectAffine data.resultant with
    | .inr zero => .inr (.resultant leading zero)
    | .inl resultant =>
      .inl ⟨⟨leading.val, resultant.val⟩, ⟨leading.property, resultant.property⟩⟩

end Prepared

/-- Prepare an affine leg using only the original finite coefficients and oriented interval. -/
def inspectExact (family : Bivariate.Basic.DenseBivariate Canonical) (origin direction : Canonical)
    (interval : Interval.Bounds) :
    (data : Prepared family origin direction interval) ×
      Sum {retained : Prepared family origin direction interval // retained.Regular} data.ExactObstruction :=
  let data := prepareCoarse family origin direction interval
  ⟨data, data.inspectExact⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path

end
