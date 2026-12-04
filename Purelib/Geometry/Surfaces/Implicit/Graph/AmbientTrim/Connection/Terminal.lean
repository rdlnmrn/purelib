module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordRetag
-- Compare the exact normalized signed connection and the original retained terminal reading.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Connection
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.Chord
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Quantitative Green connection on the actual nonrational terminal schedule -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (point pivotSpan)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original coordinate derivative magnitude from its literal sparse-polynomial enclosure. -/
private def derivativeMagnitude (level : Sparse Rational 2) (box : Box) (axis : Axis) : Rational :=
  ((level.coordinateDerivative (axisIndex axis)).enclose (clipCoordinates box)).magnitude

/-- Every actual original coordinate derivative is paid by the same physical leaf enclosure. -/
private theorem derivative_abs_le (level : Sparse Rational 2) (box : Box) (axis : Axis) {tag : Canonical}
    (inside : box.Contains tag) :
    Fraction.abs (clipDerivative level axis tag) ≤ derivativeMagnitude level box axis := by
  let derivative := level.coordinateDerivative (axisIndex axis)
  let range := derivative.enclose (clipCoordinates box)
  have located : range.Contains (clipDerivative level axis tag) :=
    derivative.eval_mem_enclose _ _ (clipCoordinates_mem inside)
  exact Basic.max_le (located.2.trans (Basic.le_max_right _ _))
    ((Arithmetic.neg_le_neg_direct located.1).trans (Basic.le_max_left _ _))

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (height : Sparse Rational 2) (grid : Quadrature)

/-- The original contact's auxiliary period connection has a computable bound in its actual directed clock. -/
public def contactConnectionCeiling : Rational :=
  periodDirectionCeiling height grid cell.sample.box
      (derivativeMagnitude level cell.sample.box .y) (derivativeMagnitude level cell.sample.box .x) /
    (piece.portDerivativeRange false).lower

/-- The exact signed connection divides its original one-form contraction by its actual positive clock speed. -/
private theorem connection_eq_direction (tag : Canonical) :
    contactClockConnection piece height grid tag =
      contactConnectionAlong height grid tag (clipTangent level tag) / contactClockSpeed piece tag := by
  unfold contactClockConnection contactConnectionAlong
  dsimp only
  rw [levelVelocity_eq_clipTangent]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The sign-certified original pivot pays every actual normalized connection tag on its original leaf. -/
public theorem contactClockConnection_abs_le {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    Fraction.abs (contactClockConnection piece height grid tag) ≤ contactConnectionCeiling piece height grid := by
  let speed := contactClockSpeed piece tag
  let floor := (piece.portDerivativeRange false).lower
  let cost := periodDirectionCeiling height grid cell.sample.box
    (derivativeMagnitude level cell.sample.box .y) (derivativeMagnitude level cell.sample.box .x)
  let curve := contactConnectionAlong height grid tag (clipTangent level tag)
  have first : Fraction.abs (clipTangent level tag).re ≤ derivativeMagnitude level cell.sample.box .y := by
    change Fraction.abs (-clipDerivative level .y tag) ≤ _
    rw [abs_neg_direct]
    exact derivative_abs_le level _ .y inside
  have last : Fraction.abs (clipTangent level tag).im ≤ derivativeMagnitude level cell.sample.box .x :=
    derivative_abs_le level _ .x inside
  have paid : Fraction.abs curve ≤ cost := contactConnectionAlong_abs_le _ _ _ inside first last
  have lower : floor ≤ speed := (piece.port_derivative_inside false inside).1
  have positive : 0 < floor := piece.port_regular false
  have posSpeed := positive.trans_le lower
  have inverse : speed⁻¹ ≤ floor⁻¹ := Field.inv_le_inv_of_pos_direct positive lower
  rw [connection_eq_direction]
  change Fraction.abs (curve / speed) ≤ cost / floor
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct posSpeed).le]
  exact Arithmetic.mul_le_mul_direct paid inverse (Field.inv_pos_direct posSpeed).le
    ((Arithmetic.abs_nonneg_direct curve).trans paid)

/-- The maximum original terminal connection contribution shrinks with the retained exit bracket width. -/
public def contactTerminalConnectionAllowance : Rational :=
  piece.exitClock.width * contactConnectionCeiling piece height grid

/-- An actual original nonrational terminal schedule reads within its connection allowance. -/
public theorem contactTerminalConnection_abs_le (clock : piece.Clock) {clockDepth rootDepth : Nat}
    (tail : ContactTerminalSchedule piece clockDepth rootDepth) :
    Fraction.abs (contactDyadicConnection piece height grid tail.span clockDepth rootDepth tail.samples) ≤
      contactTerminalConnectionAllowance piece height grid := by
  let rate := contactConnectionCeiling piece height grid
  let mass (index : Fin (2 ^ clockDepth)) := (Cell.dyadicCell tail.span clockDepth index).signedLength
  let observe (index : Fin (2 ^ clockDepth)) := contactSampleConnection piece height grid (tail.samples index)
  have inside (index : Fin (2 ^ clockDepth)) : Fraction.abs (observe index) ≤ rate := by
    let time := (Cell.dyadicCell tail.span clockDepth index).start
    let part := Cell.dyadicPart tail.span clockDepth index
    have start : time = part.lower := by
      unfold time part
      rw [Cell.dyadicCell_eq_part]
    have refined := Cell.dyadicPart_refines tail.span clockDepth index
    have clockInside : (clock.fullSpan piece).Contains time := start.symm ▸
      ⟨clock.ordered.trans (tail.within.1.trans refined.1), part.valid.trans (refined.2.trans tail.within.2)⟩
    let sample := tail.samples index
    have located := ContactPiece.Clock.point_inside piece clock clockInside
      ⟨sample.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans sample.within.2⟩
    exact contactClockConnection_abs_le piece height grid located
  have nonnegative (index : Fin (2 ^ clockDepth)) : 0 ≤ mass index := by
    unfold mass
    rw [Cell.dyadicCell_signedLength]
    exact Bounds.width_nonneg _
  have lower := sumFin_le (fun index => Arithmetic.mul_le_mul_of_nonneg_left_direct
    ((Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans (inside index))).trans_eq (neg_neg _))
      (nonnegative index))
  have upper := sumFin_le (fun index => Arithmetic.mul_le_mul_of_nonneg_left_direct
    ((Basic.le_max_left _ _).trans (inside index)) (nonnegative index))
  rw [sumFin_mul_right, Cell.sumFin_dyadicLength] at lower upper
  let original := contactDyadicConnection piece height grid tail.span clockDepth rootDepth tail.samples
  have up : original ≤ tail.span.width * rate := upper
  have lo : tail.span.width * -rate ≤ original := lower
  have negative := Arithmetic.neg_le_neg_direct lo
  have negPaid : -original ≤ tail.span.width * rate :=
    negative.trans_eq (by ring1)
  have bound := Basic.max_le up negPaid
  have width := Arithmetic.sub_le_sub_direct tail.within.2 tail.within.1
  have rateNonneg : 0 ≤ rate := by
    let entrance := point piece piece.entryClock (pivotSpan piece).lower
    have tag := ContactPiece.Clock.point_inside piece clock ⟨le_rfl, clock.ordered.trans piece.exitClock.valid⟩
      ⟨le_rfl, (pivotSpan piece).valid⟩
    exact (Arithmetic.abs_nonneg_direct (contactClockConnection piece height grid entrance)).trans
      (contactClockConnection_abs_le piece height grid tag)
  exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct width rateNonneg)

end Purelib.Geometry.Surfaces.Implicit.Graph
