module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Point
public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood
public import Purelib.RationalFunctions.Winding.Box.Basic
public import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.RationalFunctions.Winding.Box.Quotient
import Purelib.Polynomial.Clearance.Box.Boundary.Coordinate
import Purelib.Polynomial.Clearance.Box.Boundary.Constant
import Purelib.Polynomial.Winding.Box.Coordinate.Power
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Actual reciprocal-power boundaries of original infinity charts

One retained infinity unit bank supplies its positive parameter square.
Its four positively oriented sides map by the actual rational function
`1 / t^a`. Denominator-cleared polynomial edges retain that nonlinear
image, whose signed winding is minus the original primitive base power.
Every boundary parameter constructs the same original unit caches and
its actual ordinary overlap, with a uniform positive parameter floor.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat}

/-- A finite infinity-chart boundary retaining its original executable unit inverse bank.

The original curve and infinity sheet remain indices. The stored bank
is exactly their original preparation, retained as data so boundary
requests reuse its sources and inverse coordinates.
-/
@[expose] def Boundary (curve : Curve sheets) (sheet : Fin sheets) : Type :=
  (bank : { bank : RootIsolation.Power.Track.Neighborhood.Coordinates (curve.infinityNeighborhoods sheet).2.2 //
    bank = curve.infinityInverseCoordinates sheet }) ×
  (radius : Fraction.Rational) × PSigma fun (_positive : 0 < radius) => radius ≤ bank.val.radius

namespace Boundary

variable {curve : Curve sheets} {sheet : Fin sheets}

/-- Retain the original infinity unit inverse bank for its finite parameter boundary. -/
def ofCurve (curve : Curve sheets) (sheet : Fin sheets) : Boundary curve sheet :=
  let bank := curve.infinityInverseCoordinates sheet
  ⟨⟨bank, rfl⟩, bank.radius, bank.radius_positive, Fraction.Order.Basic.le_refl bank.radius⟩

/-- The actual original inverse bank shared by every boundary request. -/
@[expose] def bank (boundary : Boundary curve sheet) :
    RootIsolation.Power.Track.Neighborhood.Coordinates (curve.infinityNeighborhoods sheet).2.2 := boundary.1.val

/-- The retained boundary bank equals the same original curve-sheet preparation. -/
theorem bank_eq (boundary : Boundary curve sheet) : boundary.bank = curve.infinityInverseCoordinates sheet :=
  boundary.1.property

/-- The retained positive parameter half-width inside the original infinity unit bank. -/
@[expose] def radius (boundary : Boundary curve sheet) : Fraction.Rational := boundary.2.1

/-- The retained infinity boundary has strictly positive parameter half-width. -/
theorem radius_positive (boundary : Boundary curve sheet) : 0 < boundary.radius := boundary.2.2.1

/-- The retained parameter half-width fits the same original inverse bank. -/
theorem radius_bound (boundary : Boundary curve sheet) : boundary.radius ≤ boundary.bank.radius := boundary.2.2.2

/-- Construct a boundary square at a supplied positive radius inside the same retained original inverse bank. -/
@[expose] def ofBank (bank : RootIsolation.Power.Track.Neighborhood.Coordinates (curve.infinityNeighborhoods sheet).2.2)
    (same : bank = curve.infinityInverseCoordinates sheet) (radius : Fraction.Rational) (positive : 0 < radius)
    (bound : radius ≤ bank.radius) : Boundary curve sheet := ⟨⟨bank, same⟩, radius, positive, bound⟩

/-- The original positively oriented parameter square centered at infinity's local coordinate zero. -/
@[expose] def box (boundary : Boundary curve sheet) : Box :=
  Box.symmetric boundary.radius boundary.radius_positive.le

/-- The retained positive parameter square refines the same original inverse bank's parameter box. -/
theorem refines_bank (boundary : Boundary curve sheet) : boundary.box.Refines boundary.bank.box := by
  have centered : boundary.box =
      Box.Square.Centered.BoxTransport.centeredBox 0 boundary.radius boundary.radius_positive.le := by
    apply Box.ext
    · change -boundary.radius = 0 - boundary.radius
      ring1
    · change boundary.radius = 0 + boundary.radius
      ring1
    · change -boundary.radius = 0 - boundary.radius
      ring1
    · change boundary.radius = 0 + boundary.radius
      ring1
  rw [centered]
  exact centeredBox_refines 0 boundary.radius_positive.le boundary.bank.radius_positive.le boundary.radius_bound

/-- The retained parameter boundary encloses a proper positive square. -/
theorem box_proper (boundary : Boundary curve sheet) : boundary.box.Proper :=
  ⟨(Fraction.Order.Arithmetic.neg_lt_neg_direct boundary.radius_positive).trans boundary.radius_positive,
    (Fraction.Order.Arithmetic.neg_lt_neg_direct boundary.radius_positive).trans boundary.radius_positive⟩

/-- Boundary-square containment belongs to the same original infinity source. -/
theorem source_inside (boundary : Boundary curve sheet) {point : Gaussian.Basic.Canonical}
    (inside : boundary.box.Contains point) : (curve.infinityInverseCoordinates sheet).box.Contains point :=
  Eq.mp (congrArg (fun bank => bank.box.Contains point) boundary.bank_eq)
    (boundary.refines_bank.contains inside)

/-- A strictly smaller boundary radius separates every side from the same retained inverse bank. -/
theorem strict_bank (boundary : Boundary curve sheet) (small : boundary.radius < boundary.bank.radius) :
    boundary.box.StrictInterior boundary.bank.box := by
  have lower : 0 - boundary.bank.radius < -boundary.radius := by
    have same : 0 - boundary.bank.radius = -boundary.bank.radius := by ring1
    exact same.trans_lt (Fraction.Order.Arithmetic.neg_lt_neg_direct small)
  have upper : boundary.radius < 0 + boundary.bank.radius :=
    small.trans_eq (Fraction.Field.zero_add _).symm
  exact ⟨lower, upper, lower, upper⟩

/-- Every point in a strictly contained boundary square lies strictly inside its original infinity source. -/
theorem source_strict (boundary : Boundary curve sheet)
    (strict : boundary.box.StrictInterior boundary.bank.box) {point : Gaussian.Basic.Canonical}
    (inside : boundary.box.Contains point) :
    (curve.infinityInverseCoordinates sheet).box.StrictContains point := by
  have retained : boundary.bank.box.StrictContains point :=
    ⟨strict.left.trans_le inside.1, inside.2.1.trans_lt strict.right,
      strict.bottom.trans_le inside.2.2.1, inside.2.2.2.trans_lt strict.top⟩
  exact Eq.mp (congrArg (fun bank => bank.box.StrictContains point) boundary.bank_eq) retained

/-- Every actual parameter boundary point has quadrance at least the same original squared half-width. -/
theorem parameter_lower (boundary : Boundary curve sheet) {point : Gaussian.Basic.Canonical}
    (onBoundary : Box.Boundary.OnBoxBoundary boundary.box point) :
    boundary.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq point := by
  have bound := (Clearance.Box.Boundary.Coordinate.coordinate_symmetric_boundaryClearance
    boundary.radius_positive).lower point onBoundary
  rw [Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial_eval] at bound
  change boundary.radius ^ 2 ≤ point.normSq at bound
  simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using bound

/-- Every retained parameter boundary point is nonzero by the same positive radial floor. -/
theorem parameter_nonzero (boundary : Boundary curve sheet) {point : Gaussian.Basic.Canonical}
    (onBoundary : Box.Boundary.OnBoxBoundary boundary.box point) : point ≠ 0 := by
  intro zero
  have lower := boundary.parameter_lower onBoundary
  rw [zero, Gaussian.Norm.Basic.normSq_zero] at lower
  exact (Fraction.Order.Arithmetic.pow_pos_direct boundary.radius_positive 2).not_ge lower

/-- The actual primitive coordinate power used as the denominator of the affine boundary map. -/
@[expose] def denominator (_boundary : Boundary curve sheet) :
    Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial :=
  Dense.Gaussian.Power.Coordinate.coordinatePositivePower (curve.infinityBasePower - 1)

/-- The retained denominator is the actual primitive parameter power at every rational point. -/
theorem denominator_eval (boundary : Boundary curve sheet) (point : Gaussian.Basic.Canonical) :
    boundary.denominator.eval point = point ^ curve.infinityBasePower := by
  rw [denominator, Dense.Gaussian.Power.Coordinate.coordinatePositivePower_eval,
    Nat.sub_add_cancel (Nat.succ_le_of_lt curve.infinityBasePower_pos)]

/-- Each actual affine x sample is the same unit-over-power rational map retained by the boundary edges. -/
theorem base_sample (boundary : Boundary curve sheet) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Nat) :
    (progressiveBaseSamples curve input apart).sample index = 1 / boundary.denominator.eval (input.sample index) := by
  rw [progressiveBaseSamples_sample, boundary.denominator_eval]
  exact (Gaussian.Basic.one_mul _).symm

/-- The four ordered denominator-cleared polynomial edges of the actual nonlinear affine x boundary. -/
@[expose] def baseEdges (boundary : Boundary curve sheet) : List Dense.Rational.Pair.Path.Basic.PolynomialEdge :=
  RationalFunctions.Winding.Box.Basic.quotientBoundary
    (Dense.Gaussian.Constants.gaussianConstant 1) boundary.denominator boundary.box

/-- The actual reciprocal-power boundary has signed quadrupled winding minus four times its primitive base power.

The original numerator is the exact unit constant and the denominator is
the original positive coordinate power. Their boundary clearances give
the finite quotient winding formula without replacing nonlinear arcs by
chords between their endpoints.
-/
theorem base_quadrupledWinding (boundary : Boundary curve sheet) :
    RationalFunctions.Winding.Box.Basic.rationalQuadrupledWinding
      (Dense.Gaussian.Constants.gaussianConstant 1) boundary.denominator boundary.box =
        -4 * (curve.infinityBasePower : Int) := by
  have quotient := RationalFunctions.Winding.Box.Quotient.rationalQuadrupledWinding_eq_sub_of_boundaryClearances
    (Dense.Gaussian.Constants.gaussianConstant 1) boundary.denominator boundary.box boundary.box_proper
    (Clearance.Box.Boundary.Constant.gaussianConstant_boundaryClearance
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) boundary.box)
    (Clearance.Box.Boundary.Coordinate.coordinatePositivePower_symmetric_boundaryClearance
      boundary.radius_positive (curve.infinityBasePower - 1))
  have denominatorWinding : Winding.Box.Basic.quadrupledBoxWinding boundary.denominator boundary.box =
      4 * (((curve.infinityBasePower - 1 : Nat) : Int) + 1) :=
    Winding.Box.Coordinate.Power.quadrupledBoxWinding_coordinatePositivePower
      boundary.radius_positive (curve.infinityBasePower - 1)
  have castBalance : ((curve.infinityBasePower - 1 : Nat) : Int) + 1 = (curve.infinityBasePower : Int) := by
    have positive := curve.infinityBasePower_pos
    omega0
  rw [Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant
    (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) boundary.box, denominatorWinding, castBalance] at quotient
  exact quotient.trans (by ring1)

/-- Construct an original ordinary overlap at a retained boundary point using the same infinity unit bank.

The exact parameter's original inverse cache is transported to the same
curve preparation without rebuilding it. The existing point selector
then computes its actual ordinary owner and common affine sample floor.
-/
def atPoint (boundary : Boundary curve sheet) (point : Gaussian.Basic.Canonical)
    (onBoundary : Box.Boundary.OnBoxBoundary boundary.box point) :
    Overlap.AtPoint curve sheet point (boundary.source_inside onBoundary.1)
      (boundary.parameter_nonzero onBoundary) :=
  let inside := boundary.refines_bank.contains onBoundary.1
  let coordinate := Progressive.ofInput boundary.bank (GeometricApproximation.exact point) (fun _ => inside)
  let original := coordinate.castCoordinates boundary.bank_eq
  (Overlap.AtPoint.prepare curve sheet point (boundary.source_inside onBoundary.1)
    (boundary.parameter_nonzero onBoundary) original 0).val

/-- Construct a positive ordinary-chart collar at an actual point of a strictly contained infinity boundary.

The retained boundary bank supplies the original unit cache and ordinary
owner selection. Strict source containment pays the positive overlap radius;
requests on that square retain both actual affine channels and their same
original ordinary sheet rather than comparing endpoint chords.
-/
def collar (boundary : Boundary curve sheet)
    (strict : boundary.box.StrictInterior boundary.bank.box) (point : Gaussian.Basic.Canonical)
    (onBoundary : Box.Boundary.OnBoxBoundary boundary.box point) :
    (anchor : Overlap.AtPoint curve sheet point (boundary.source_inside onBoundary.1)
      (boundary.parameter_nonzero onBoundary)) × Overlap.Neighborhood anchor :=
  let anchor := boundary.atPoint point onBoundary
  ⟨anchor, Overlap.Neighborhood.ofPoint anchor (boundary.source_strict strict onBoundary.1)⟩

end Boundary

end Purelib.Curves.Superelliptic.Charts.Infinity
