module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks.Ordered
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Tactic.Ring

/-!
# The normalized primitive power on the sides of an actual signed corner clock

The exact ordinary point supplies the reciprocal target. Its imaginary
part, after normalization by the original corner power, retains the
original transverse determinant and exact positive quadrance denominator
on the unit span.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The imaginary normalized reciprocal reading retains the opposite original directed determinant. -/
private theorem mul_inv_im (direction point : Canonical) :
    (direction * point⁻¹).im = -(Affine.Triangle.determinant 0 direction point) / normSq point := by
  rw [Gaussian.Field.inv_eq, Gaussian.Basic.mul_im]
  change direction.re * (-point.im / normSq point) + direction.im * (point.re / normSq point) = _
  simp only [-eq_self, -iff_self, Affine.Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
    Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The normalized exact primitive-power target changes its imaginary side at the certified corner clock.

This scalar law uses the actual signed affine point at the supplied time.
Its denominator is the quadrance of that point. No reading of the moving
primitive parameter is substituted for this exact power target.
-/
theorem cornerPower_im
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (slot : Fin 4) {clock : Rational}
    (hit : CornerHit saved source slot clock) (time : Rational) :
    let occurrence := saved.occurrences.get source
    let direction := cornerBaseDirection curve slot
    let determinant := Affine.Triangle.determinant 0 direction
    let slope := determinant occurrence.key.2 - determinant occurrence.key.1
    let point := occurrence.point time
    (direction * point⁻¹).im = -((time - clock) * slope) / normSq point := by
  let point := (saved.occurrences.get source).point time
  let direction := cornerBaseDirection curve slot
  have reading := (cornerHit_transverse saved source slot hit).2 time
  exact (mul_inv_im direction point).trans
    (congrArg (fun value : Rational => -value / normSq point) reading)

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
