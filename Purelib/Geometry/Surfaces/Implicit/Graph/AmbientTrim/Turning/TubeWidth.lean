module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Tube
-- The width proof uses the exact original rate interval read by the tube.
public import Purelib.Integration.Partition.Interval.Dyadic.Refinement
public import Purelib.Data.Rat.Interval.Arithmetic.Width
-- The original tube box reads its actual transverse window and paid pivot bounds.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Partition
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Uniform paid variation of the actual integrated contact-tube enclosures -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_of_nonnegative)
open Interval (Bounds)
open Interval.Arithmetic (scale scale_width_le)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock (Tube tubeBox dyadicTubeWidth)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- The actual original positive-width leaf makes its uniform rate variation coefficient nonnegative. -/
public theorem contactTurningWidthCoefficient_nonneg (height : Sparse Rational 2) (grid : Quadrature) :
    0 ≤ contactTurningWidthCoefficient height piece grid := by
  have proper : cell.sample.box.Proper := by
    cases piece with
    | sweep _ arc => exact arc.sweep.proper
    | turn observed => exact observed.turn.proper
  have first : (0 : Rational) < (clipCoordinates cell.sample.box 0).width := Bounds.width_pos proper.1
  have positive : 0 < contactParameterWidth cell.sample.box := first.trans_le (Basic.le_max_left _ _)
  let enclosure := contactTurningRange height piece grid cell.sample.box (fun _ inside => inside)
  have paid := contactTurningRange_width_le height piece grid cell.sample.box (fun _ inside => inside)
  have bound := enclosure.val.width_nonneg.trans paid
  rw [mul_comm] at bound
  exact (PositiveMul.nonnegative_mul_iff_of_positive _ _ positive).mp bound

/-- The actual tube's maximum coordinate width is the greater of its transverse and pivot widths. -/
public theorem contactTube_parameterWidth {window : Bounds} {rootDepth : Nat} (tube : Tube piece window rootDepth) :
    contactParameterWidth tube.box = max window.width tube.pivot.width := by
  have across : (orientedRange piece.forwardClock window).width = window.width := by
    cases piece.forwardClock
    · change -window.lower - (-window.upper) = window.width
      dsimp only [Bounds.width]
      ring1
    · rfl
  unfold ContactPiece.Clock.Tube.box tubeBox contactParameterWidth
  cases (piece.port false).axis
  · change max tube.pivot.width (orientedRange piece.forwardClock window).width = _
    rw [across, Basic.max_comm]
  · change max (orientedRange piece.forwardClock window).width tube.pivot.width = _
    rw [across]

/-- The maximum of the original two dyadic tube-width allowances. -/
public def contactDyadicTubeWidth (domain : Bounds) (clockDepth rootDepth : Nat) : Rational :=
  max (domain.width * (1 / 2 : Rational) ^ clockDepth) (dyadicTubeWidth piece domain clockDepth rootDepth)

/-- The actual cell of a retained clock partition lies in the original full clock. -/
public theorem arcCell_inside (clock : piece.Clock) (clockDepth : Nat) (index : Fin (2 ^ clockDepth)) :
    (ClockCell.dyadicPart (clock.span piece) clockDepth index).Refines (clock.fullSpan piece) := by
  have inner := ClockCell.dyadicPart_refines (clock.span piece) clockDepth index
  exact ⟨inner.1, inner.2.trans piece.exitClock.valid⟩

/-- Each dyadic cell contributes the actual signed rate range times its original clock width. -/
@[expose] public def contactTubeCellEnclosure (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth : Nat) (index : Fin (2 ^ clockDepth))
    (tube : Tube piece (ClockCell.dyadicPart (clock.span piece) clockDepth index) rootDepth) : Bounds :=
  let window := ClockCell.dyadicPart (clock.span piece) clockDepth index
  scale window.width (contactTubeTurningRange height grid clock (arcCell_inside piece clock clockDepth index) tube).val

/-- The certified central allowance is proportional to the actual clock mass and uniform original rate variation. -/
public def contactTubeCentralAllowance (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth : Nat) : Rational :=
  let width := contactDyadicTubeWidth piece (clock.span piece) clockDepth rootDepth
  (clock.span piece).width * (contactTurningWidthCoefficient height piece grid * width)

attribute [local irreducible] ContactPiece.Clock.Tube.box tubeBox in
/-- The actual width of a signed cell contribution is paid by its clock width times the uniform tube variation. -/
public theorem contactTubeCell_width_le (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth : Nat) (index : Fin (2 ^ clockDepth))
    (tube : Tube piece (ClockCell.dyadicPart (clock.span piece) clockDepth index) rootDepth) :
    (contactTubeCellEnclosure piece height grid clock clockDepth rootDepth index tube).width ≤
      (ClockCell.dyadicCell (clock.span piece) clockDepth index).signedLength *
        (contactTurningWidthCoefficient height piece grid *
          contactDyadicTubeWidth piece (clock.span piece) clockDepth rootDepth) := by
  let domain := clock.span piece
  let window := ClockCell.dyadicPart domain clockDepth index
  let range := (contactTubeTurningRange height grid clock (arcCell_inside piece clock clockDepth index) tube).val
  have sample := contactTurningRange_width_le height piece grid tube.box
    (fun _ member => tube.box_inside clock (arcCell_inside piece clock clockDepth index) member)
  have pivot := tube.pivot_width_le
  rw [ClockCell.dyadicPart_width] at pivot
  have width : contactParameterWidth tube.box ≤ contactDyadicTubeWidth piece domain clockDepth rootDepth := by
    rw [contactTube_parameterWidth, ClockCell.dyadicPart_width]
    exact Basic.max_le (Basic.le_max_left _ _) (pivot.trans (Basic.le_max_right _ _))
  have paid := (scale_width_le window.width range).trans (Arithmetic.mul_le_mul_direct
    (abs_of_nonnegative window.width_nonneg).le
    (sample.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct width
      (contactTurningWidthCoefficient_nonneg piece height grid))) range.width_nonneg window.width_nonneg)
  rw [ClockCell.dyadicCell_signedLength]
  exact paid

/-- The sum of all actual signed central cell widths receives the retained uniform whole-arc allowance. -/
public theorem contactTubeCentral_width_le (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth : Nat)
    (tubes : ∀ index : Fin (2 ^ clockDepth),
      Tube piece (ClockCell.dyadicPart (clock.span piece) clockDepth index) rootDepth) :
    sumFin (fun index =>
      (contactTubeCellEnclosure piece height grid clock clockDepth rootDepth index (tubes index)).width) ≤
      contactTubeCentralAllowance piece height grid clock clockDepth rootDepth := by
  have each := sumFin_le (fun index => contactTubeCell_width_le piece height grid clock clockDepth rootDepth
    index (tubes index))
  rw [sumFin_mul_right, ClockCell.sumFin_dyadicLength] at each
  exact each

/-- A positive scaling commutes with the greater of the two original widths. -/
private theorem max_scale_half (first last : Rational) :
    max ((1 / 2 : Rational) * first) ((1 / 2 : Rational) * last) = (1 / 2 : Rational) * max first last := by
  rcases Basic.le_total first last with earlier | later
  · rw [Basic.max_eq_right earlier,
      Basic.max_eq_right (Arithmetic.mul_le_mul_of_nonneg_left_direct earlier (by decide +kernel))]
  · rw [Basic.max_eq_left later,
      Basic.max_eq_left (Arithmetic.mul_le_mul_of_nonneg_left_direct later (by decide +kernel))]

/-- Advancing the two genuine dyadic substitutions halves the integrated central allowance. -/
public theorem contactTubeCentralAllowance_halve (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth : Nat) :
    contactTubeCentralAllowance piece height grid clock (clockDepth + 1) (rootDepth + 1) =
      (1 / 2 : Rational) * contactTubeCentralAllowance piece height grid clock clockDepth rootDepth := by
  unfold contactTubeCentralAllowance contactDyadicTubeWidth
  rw [ContactPiece.Clock.dyadicTubeWidth_halve,
    show (clock.span piece).width * (1 / 2 : Rational) ^ (clockDepth + 1) =
      (1 / 2 : Rational) * ((clock.span piece).width * (1 / 2 : Rational) ^ clockDepth) by rw [pow_succ]; ring1,
    max_scale_half]
  ring1

end Purelib.Geometry.Surfaces.Implicit.Graph
