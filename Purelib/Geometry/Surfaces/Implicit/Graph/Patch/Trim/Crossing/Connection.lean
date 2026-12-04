module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Turning
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Connection
import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial.Symmetry
import Purelib.Tactic.Ring

/-! # Ambient-trim connection and Gaussian area on the same original retained graph jet -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {fiber : Fiber box} {slice : Slice patch trim fiber} {time : Rational}
variable (saved : slice.Reading time)
variable {first : DerivativeRanges equation box} {last : DerivativeRanges trim box}
variable (firstJet : PolynomialJet first) (lastJet : PolynomialJet last)

/-- The original symmetric ambient jet identifies the slope velocity with the same Hessian used by area. -/
public theorem slopeVelocity_eq_hessian :
    let motion := saved.differential firstJet lastJet
    let gradient := PolynomialJet.gradient first normal saved.point
    (motion.slopeVelocity) = Plane.Point.Vector.transform
      (hessian gradient.s (firstJet.hessian normal saved.point) (slope gradient)) motion.planarVelocity := by
  let motion := saved.differential firstJet lastJet
  let gradient := PolynomialJet.gradient first normal saved.point
  have actual := motion.slopeVelocity_eq (saved.normalPartial_ne_zero first)
  have symmetry := firstJet.hessian_symmetric normal saved.point
  rw [FirstAxisConnection.slopeDerivative_eq_hessian gradient _ symmetry] at actual
  exact actual

/-- Subtract the retained angular sample to obtain the unchanged directed rational slope form reading. -/
public theorem periodGeodesic_sub_angular_eq_slopeReading (grid : Quadrature) :
    let motion := saved.differential firstJet lastJet
    let gradient := PolynomialJet.gradient first normal saved.point
    let forward := slice.boundaryForward
    motion.periodGeodesic grid forward - motion.periodAngular grid forward =
      ClockCell.taggedReading grid.cells (fun auxiliary =>
        Differential.directed forward (value (FirstAxisConnection.slice auxiliary)
          (slope gradient) motion.slopeVelocity)) / grid.fullTurnDenominator := by
  let motion := saved.differential firstJet lastJet
  let forward := slice.boundaryForward
  let geodesic := motion.periodGeodesic grid forward
  let angular := motion.periodAngular grid forward
  let connection := motion.periodConnection grid forward
  have split : geodesic = angular + connection := saved.periodGeodesic_eq firstJet lastJet grid
  change geodesic - angular = _
  calc
    _ = connection := by rw [split]; ring1
    _ = _ := motion.periodConnection_eq_slopeReading grid forward

/-- The original graph area on this very trim sample is paid by the pulled slope exterior. -/
public theorem periodExterior_add_fullTurn_le (grid : Quadrature) :
    let gradient := PolynomialJet.gradient first normal saved.point
    let ambient := firstJet.hessian normal saved.point
    Fraction.abs (FirstAxisConnection.periodExterior gradient ambient grid +
      firstJet.fullTurnValue normal grid saved.point) ≤
        FirstAxisConnection.periodExteriorAllowance gradient ambient grid :=
  FirstAxisConnection.periodExterior_add_fullTurn_le firstJet normal grid saved.point
    (saved.normalPartial_ne_zero first)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading
