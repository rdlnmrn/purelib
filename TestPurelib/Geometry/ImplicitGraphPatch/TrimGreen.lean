module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Connection
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Connection
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Polynomial.Multivariate.Sparse

/-! # The first-axis Green connection on an actual curved graph of the two original equations -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.TrimGreen

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.RationalForm.Green (curlAt)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit
open Graph (Patch slope)
open Graph.Patch.Trim
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)

/-- The actual box brackets the positive two-slope quadratic-height graph. -/
private def box : Box :=
  ⟨fun axis => if axis = 2 then ⟨5 / 2, 7 / 2, by decide +kernel⟩
    else ⟨7 / 4, 9 / 4, by decide +kernel⟩⟩

/-- The original graph uses the quadratic normal coordinate and two transverse squared coordinates. -/
private def graphEquation : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  (((z.mul z).sub (x.mul x)).sub (y.mul y)).sub (Sparse.constant 1)

/-- The original cutter is an ambient plane that depends on the implicit height. -/
private def trimEquation : Sparse Rational 3 :=
  ((Sparse.atom 1).add ((Sparse.constant 2).mul (Sparse.atom 2))).sub (Sparse.constant (65 / 8))

/-- Fix the actual first clock coordinate and solve in the second transverse coordinate. -/
private def carrier : Fiber box := ⟨1, (fun coordinate => if coordinate = 2 then 3 else 2), by
  intro index _
  have all : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases all index with rfl | rfl | rfl <;> decide +kernel⟩

/-- Compare the original connection, exterior and Gaussian terms at the same certified joint tag. -/
private def retained : Bool := Id.run do
  let .certified patch _ := Patch.inspect graphEquation box 2 | return false
  let ranges := SecantRanges.ofEquation trimEquation box
  let .signed sign := StrictSign.check (patch.trimSlopeRange ranges carrier.direction) | return false
  let slice : Slice patch trimEquation carrier := ⟨by change (1 : Fin 3) ≠ 2; decide +kernel, ranges, sign⟩
  let clocks := box.axis carrier.direction
  let .certified checked := slice.inspectEndpoints clocks ⟨le_rfl, le_rfl⟩ 10 | return false
  let graphDerivatives := DerivativeRanges.ofEquation graphEquation box
  let trimDerivatives := DerivativeRanges.ofEquation trimEquation box
  let firstJet := PolynomialJet.ofRanges graphDerivatives
  let lastJet := PolynomialJet.ofRanges trimDerivatives
  let grid := Quadrature.build 2
  let sample := checked.first
  let motion := sample.differential firstJet lastJet
  let original := sample.point
  let gradient := PolynomialJet.gradient graphDerivatives 2 original
  let ambient := firstJet.hessian 2 original
  let slopes := slope gradient
  let forward := slice.boundaryForward
  let connection := motion.periodGeodesic grid forward - motion.periodAngular grid forward
  let form := ClockCell.taggedReading grid.cells (fun time =>
    Differential.directed forward (value (Graph.FirstAxisConnection.slice time) slopes motion.slopeVelocity)) /
    grid.fullTurnDenominator
  let exterior := Graph.FirstAxisConnection.periodExterior gradient ambient grid
  let area := firstJet.fullTurnValue 2 grid original
  let payment := Graph.FirstAxisConnection.periodExteriorAllowance gradient ambient grid
  let raw := 1 / 3
  let localCurl := curlAt (Graph.FirstAxisConnection.slice raw) ⟨slopes.x, slopes.y⟩
  let exactCurl := Graph.FirstAxisConnection.sliceCurl slopes raw
  have _transport := sample.slopeVelocity_eq_hessian firstJet lastJet
  have _connection := sample.periodGeodesic_sub_angular_eq_slopeReading firstJet lastJet grid
  have _area := sample.periodExterior_add_fullTurn_le firstJet grid
  return decide (graphEquation.eval original ≠ 0 ∧ motion.velocity.t = 1 ∧ 0 < area ∧
    connection ≠ 0 ∧ connection = form ∧ localCurl = exactCurl ∧
    Fraction.abs (exterior + area) ≠ 0 ∧ Fraction.abs (exterior + area) ≤ payment)

#guard retained

end TestPurelib.Geometry.ImplicitGraphPatch.TrimGreen
