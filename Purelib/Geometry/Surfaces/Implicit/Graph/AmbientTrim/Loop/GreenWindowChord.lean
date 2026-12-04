module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowBank
-- Identify the original signed sample fold and its genuine contact coefficients.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Connection
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowDirected
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The retained affine Green chord and the original sampled curved contact connection -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (midpoint)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow WindowBank rootBracketWidth pivotMagnitude)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- Retain the actual first successful root sample used by the filled window. -/
public def contactWindowFirstSample : ContactFiberSample piece window.lower rootDepth :=
  ⟨saved.tube.anchor, saved.tube.within, saved.tube.anchor_eq⟩

/-- Retain the actual last successful root sample used by the filled window. -/
public def contactWindowLastSample : ContactFiberSample piece window.upper rootDepth :=
  ⟨saved.last, saved.lastWithin, saved.last_eq⟩

/-- Pay the actual chord retag and the two original finite root uncertainties. -/
public def periodWindowChordAllowance (height : Sparse Rational 2) (grid : Quadrature) : Rational :=
  let edge := contactWindowEdge saved 0
  let pivot := fiberPoint (piece.port false).axis 0 1
  let xRange := (FiberRanges.ofBox level saved.tube.box .x).secants
  let yRange := (FiberRanges.ofBox level saved.tube.box .y).secants
  let roots := rootBracketWidth piece rootDepth * pivotMagnitude piece
  let curve := Fraction.abs (edge.2.re - edge.1.re) * xRange.width +
    Fraction.abs (edge.2.im - edge.1.im) * yRange.width
  periodChordRetagAllowance height grid saved.tube.box edge.1 edge.2 +
    ((roots + roots + curve) / (piece.portDerivativeRange false).lower) *
      Fraction.abs (contactConnectionAlong height grid edge.1 pivot)

/-- The exact Green chord compares to the original signed curved clock sample at the retained beginning bracket. -/
public theorem periodWindowChord_sub_clock_le (clock : piece.Clock) (inside : window.Refines (clock.fullSpan piece))
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let edge := contactWindowEdge saved 0
    Fraction.abs (periodChordReading height grid spatial edge.1 edge.2 -
      window.width * contactSampleConnection piece height grid (contactWindowFirstSample saved)) ≤
      periodWindowChordAllowance saved height grid := by
  exact periodBracketChordReading_sub_clock_le piece height grid spatial clock saved.tube inside
    ⟨le_rfl, window.valid⟩ ⟨window.valid, le_rfl⟩ le_rfl le_rfl
    (contactWindowFirstSample saved) (contactWindowLastSample saved)

variable {clock : piece.Clock} {depth : Nat}
variable (bank : WindowBank piece clock depth rootDepth) (ready : ∀ index, (bank.windows.get index).Ready)

/-- The filled window begins at the same original ordered dyadic cell start. -/
private theorem originalStart (index : Fin (2 ^ depth)) :
    (ClockCell.dyadicPart (clock.span piece) depth index).lower =
      (ClockCell.dyadicCell (clock.span piece) depth index).start :=
  (congrArg ClockCell.start (ClockCell.dyadicCell_eq_part (clock.span piece) depth index)).symm

/-- All original central clock tags are the exact retained lower bracket samples from their own bank windows. -/
public def periodWindowBankSamples : ContactDyadicSamples piece (clock.span piece) depth rootDepth :=
  fun index => originalStart index ▸ contactWindowFirstSample (bank.windowAt index (ready index)).val

/-- A change of endpoint index along its exact equality preserves the original sampled coefficient. -/
private theorem sample_connection_cast (height : Sparse Rational 2) (grid : Quadrature)
    {first last : Rational} (equal : first = last) (sample : ContactFiberSample piece first rootDepth) :
    contactSampleConnection piece height grid (equal ▸ sample : ContactFiberSample piece last rootDepth) =
      contactSampleConnection piece height grid sample := by
  cases equal
  rfl

/-- The existing finite sum and the indexed list sum use the same exact ordered rational terms. -/
private theorem fold_sum (values : List Rational) (start : Rational) :
    values.foldl (fun a b => a + b) start = start + values.sum := by
  induction values generalizing start with
  | nil => change start = start + 0; ring1
  | cons head rest inductionHypothesis =>
    change rest.foldl (fun a b => a + b) (start + head) = start + (head + rest.sum)
    rw [inductionHypothesis]
    ring1

/-- The whole exact window chord word approximates the original central signed curved connection at the same tags. -/
public theorem periodWindowBankChords_sub_clock_le (height : Sparse Rational 2) (grid spatial : Quadrature) :
    Fraction.abs ((List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum -
      contactDyadicConnection piece height grid (clock.span piece) depth rootDepth
        (periodWindowBankSamples bank ready)) ≤

          (List.ofFn fun index =>
          periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum := by
  let indices := List.ofFn fun index : Fin (2 ^ depth) => index
  let chord (index : Fin (2 ^ depth)) :=
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2
  let tangent (index : Fin (2 ^ depth)) :=
    (ClockCell.dyadicCell (clock.span piece) depth index).signedLength *
      contactSampleConnection piece height grid (periodWindowBankSamples bank ready index)
  let fee (index : Fin (2 ^ depth)) :=
    periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid
  have paid := sum_sub_le chord tangent fee indices (fun index _ => by
    have actual : contactSampleConnection piece height grid (periodWindowBankSamples bank ready index) =
        contactSampleConnection piece height grid
          (contactWindowFirstSample (bank.windowAt index (ready index)).val) :=
      sample_connection_cast height grid (originalStart index) _
    unfold tangent
    rw [ClockCell.dyadicCell_signedLength, actual]
    let subset := ClockCell.dyadicPart_refines (clock.span piece) depth index
    exact periodWindowChord_sub_clock_le (bank.windowAt index (ready index)).val clock
      ⟨subset.1, subset.2.trans piece.exitClock.valid⟩ height grid spatial)
  have table (f : Fin (2 ^ depth) → Rational) : (indices.map f).sum = (List.ofFn f).sum := by
    unfold indices
    rw [map_ofFn]
    rfl
  rw [table chord, table tangent, table fee] at paid
  have same : contactDyadicConnection piece height grid (clock.span piece) depth rootDepth
      (periodWindowBankSamples bank ready) = (List.ofFn tangent).sum := by
    unfold contactDyadicConnection sumFin
    change (List.ofFn tangent).foldl (fun a b => a + b) 0 = _
    rw [fold_sum]
    ring1
  rwa [same]

/-- The original curved geodesic samples fit the paid Green comparison after removing their own angular terms.

The original Cartesian sides and their actual tag corrections remain
unchanged. The additionally paid term is the difference between the
native affine chord word and the actual lower-bracket curved samples.
-/
public theorem periodWindowBankGreen_turning_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side) :
    let samples := periodWindowBankSamples bank ready
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let gaussian := periodWindowBankArea bank ready height grid spatial.depth
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
    Fraction.abs (gaussian + cartesian + geodesic - angular) ≤
      periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index =>
          periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum := by
  let samples := periodWindowBankSamples bank ready
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let gaussian := periodWindowBankArea bank ready height grid spatial.depth
  let boundary := periodWindowBankBoundary bank ready height grid spatial
  let connection := contactDyadicConnection piece height grid (clock.span piece) depth rootDepth samples
  let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
  have split : geodesic = connection + angular :=
    contactDyadicTurning_eq_add piece height grid (clock.span piece) depth rootDepth samples
  have green := periodWindowBankGreen_le bank ready height grid spatial checked
  have retag := periodWindowBankChords_sub_clock_le bank ready height grid spatial
  change Fraction.abs (gaussian + (boundary - chord) + geodesic - angular) ≤ _
  rw [split, show gaussian + (boundary - chord) + (connection + angular) - angular =
    (gaussian + boundary) + (-(chord - connection)) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct green ((abs_neg_direct _).trans_le retag))

end Purelib.Geometry.Surfaces.Implicit.Graph
