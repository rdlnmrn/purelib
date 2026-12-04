module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Range
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Partition
import Purelib.Integration.Partition.Interval.Reading

/-! # An original induced geodesic rate over the complete paid implicit fiber tube -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} {rootDepth : Nat}

/-- The retained jet enclosure reads the same original metric and period over this paid fiber tube. -/
@[expose] public def contactTubeTurningRange (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    (tube : ContactPiece.Clock.Tube piece window rootDepth) :
    {range : Bounds // ∀ tag : Canonical, tube.box.Contains tag →
      range.Contains (contactClockTurning height piece grid tag)} :=
  contactTurningRange height piece grid tube.box
    (fun _ inside => tube.box_inside clock windowInside inside)

/-- Each actual finite signed reading on this clock cell lies in its width-weighted original tube enclosure.

Any contained clock refinement may use a deeper original fiber
bisection. The original tags stay inside the same paid tube; no
exact rational root is required by the reading.
-/
public theorem contactTubeReading_bounds (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    (tube : ContactPiece.Clock.Tube piece window rootDepth)
    (clockRefinement laterDepth : Nat) (deeper : rootDepth ≤ laterDepth) (sample : Rational → Rational)
    (original : ∀ interval ∈ ClockCell.dyadic window clockRefinement,
      ∃ (bracket : Bracket (ContactPiece.Clock.value piece interval.start) 0)
        (within : bracket.interval.Refines (ContactPiece.Clock.pivotSpan piece)),
        ContactPiece.Clock.checkFiber piece interval.start laterDepth = .bracketed bracket within ∧
          bracket.interval.Contains (sample interval.start)) :
    let range := (contactTubeTurningRange height grid clock windowInside tube).val
    let reading := ClockCell.taggedReading (ClockCell.dyadic window clockRefinement)
      (fun time => contactClockTurning height piece grid (ContactPiece.Clock.point piece time (sample time)))
    window.width * range.lower ≤ reading ∧ reading ≤ window.width * range.upper := by
  dsimp only
  apply (ClockCell.dyadic_chain window clockRefinement).taggedReading_bounds
    (ClockCell.dyadic_ordered window clockRefinement)
  intro interval member
  obtain ⟨bracket, within, checked, placed⟩ := original interval member
  have inTube := tube.contains_bracket clock windowInside
    (ClockCell.dyadic_contained window clockRefinement member).1 deeper bracket within checked placed
  exact (contactTubeTurningRange height grid clock windowInside tube).property _ inTube

end Purelib.Geometry.Surfaces.Implicit.Graph
