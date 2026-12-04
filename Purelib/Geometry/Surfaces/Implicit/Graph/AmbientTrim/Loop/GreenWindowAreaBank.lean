module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAmbient
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowChord
-- Apply the original finite central Gaussian fold without resampling its windows.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowBank
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The original ambient Gaussian masks of all certifiable central Green windows -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (WindowBank)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock} {depth : Nat}
variable (bank : WindowBank piece clock depth rootDepth) (ready : ∀ index, (bank.windows.get index).Ready)

/-- Read the unchanged ambient inequality at every original central clock and retained pivot tag. -/
@[expose] public def periodWindowBankAmbientArea (height : Sparse Rational 2) (grid : Quadrature)
    (spatial pivotDepth : Nat) : Rational :=
  (List.ofFn fun index : Fin (2 ^ depth) =>
    let window := ClockCell.dyadicPart (clock.span piece) depth index
    periodWindowAmbientMaskArea (piece := piece) (window := window) height grid spatial pivotDepth).sum

/-- Read the two actual area allowances of each original checked contact-window occurrence. -/
public def periodWindowBankAmbientAllowance (height : Sparse Rational 2) (grid : Quadrature)
    (spatial pivotDepth : Nat) : Rational :=
  (List.ofFn fun index =>
    let row := (bank.windowAt index (ready index)).val
    periodWindowAreaRetagAllowance row height grid spatial pivotDepth +
      periodWindowRibbonAllowance row height pivotDepth).sum

/-- The exact central chart area compares to the original ambient mask on the same window canvases. -/
public theorem periodWindowBankArea_sub_ambient_le (height : Sparse Rational 2) (grid : Quadrature)
    (spatial pivotDepth : Nat) :
    Fraction.abs (periodWindowBankArea bank ready height grid spatial -
        periodWindowBankAmbientArea (piece := piece) (clock := clock) (depth := depth) height grid spatial pivotDepth) ≤
      periodWindowBankAmbientAllowance bank ready height grid spatial pivotDepth := by
  let indices := List.ofFn fun index : Fin (2 ^ depth) => index
  let first (index : Fin (2 ^ depth)) :=
    periodContactWindowArea (bank.windowAt index (ready index)).val height grid spatial
  let last (index : Fin (2 ^ depth)) :=
    periodWindowAmbientMaskArea (piece := piece) (window := ClockCell.dyadicPart (clock.span piece) depth index)
      height grid spatial pivotDepth
  let fee (index : Fin (2 ^ depth)) :=
    let row := (bank.windowAt index (ready index)).val
    periodWindowAreaRetagAllowance row height grid spatial pivotDepth +
      periodWindowRibbonAllowance row height pivotDepth
  have paid := sum_sub_le first last fee indices (fun index _ => by
    let cutter := ClockCell.dyadicPart_refines (clock.span piece) depth index
    exact periodContactWindowArea_sub_ambient_le (bank.windowAt index (ready index)).val clock
      ⟨cutter.1, cutter.2.trans piece.exitClock.valid⟩ height grid spatial pivotDepth)
  have table (f : Fin (2 ^ depth) → Rational) : (indices.map f).sum = (List.ofFn f).sum := by
    unfold indices
    rw [map_ofFn]
    rfl
  rw [table first, table last, table fee] at paid
  exact paid

/-- The central Green comparison now uses the unchanged ambient Gaussian mask and original curved geodesic samples.

Only the angular contribution of those same geodesic samples is
subtracted. The Cartesian reading retains its original kept walls and
its two exterior central cuts. The three independent budgets pay native
Green and side tags, original chord variation, and the true area mask.
-/
public theorem periodWindowBankAmbientGreen_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (pivotDepth : Nat)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side) :
    let samples := periodWindowBankSamples bank ready
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let ambient := periodWindowBankAmbientArea (piece := piece) (clock := clock) (depth := depth)
      height grid spatial.depth pivotDepth
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
    Fraction.abs (ambient + cartesian + geodesic - angular) ≤
      (periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index => periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum) +
      periodWindowBankAmbientAllowance bank ready height grid spatial.depth pivotDepth := by
  let samples := periodWindowBankSamples bank ready
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let ambient := periodWindowBankAmbientArea (piece := piece) (clock := clock) (depth := depth)
    height grid spatial.depth pivotDepth
  let gaussian := periodWindowBankArea bank ready height grid spatial.depth
  let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
  let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
  have original := periodWindowBankGreen_turning_le bank ready height grid spatial checked
  have area := periodWindowBankArea_sub_ambient_le bank ready height grid spatial.depth pivotDepth
  change Fraction.abs (ambient + cartesian + geodesic - angular) ≤ _
  rw [show ambient + cartesian + geodesic - angular =
    (gaussian + cartesian + geodesic - angular) + (-(gaussian - ambient)) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct original ((abs_neg_direct _).trans_le area))

end Purelib.Geometry.Surfaces.Implicit.Graph
