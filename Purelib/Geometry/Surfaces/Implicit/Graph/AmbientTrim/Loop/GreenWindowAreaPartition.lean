module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaBank
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaCartesian
-- Retain the actual ordered dyadic window partition and its original ambient mask fold.
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAmbient
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The original physical area mesh of all central contact windows -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.List.Map (map_append length_map)
open Purelib.Data.List.Fold (sum_append)
open Purelib.Data.List.OfFn.Basic (ofFn_map_cast)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (parts parts_split leftHalf rightHalf)
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (WindowBank)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original retagged subrows flatten to the actual later dyadic word of the same interval. -/
private theorem flatten_reading (span : Bounds) (coarse fine : Nat) (read : Rational → Rational) :
    ((parts coarse span).map fun part => Cell.taggedReading (Cell.dyadic part fine) read).sum =
      Cell.taggedReading (Cell.dyadic span (coarse + fine)) read := by
  induction coarse generalizing span with
  | zero =>
    change Cell.taggedReading (Cell.dyadic span fine) read + 0 = _
    rw [Nat.zero_add]
    ring1
  | succ coarse previous =>
    rw [parts_split, map_append, sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
      previous, previous, Nat.succ_add, Cell.dyadic_split]
    unfold Cell.taggedReading
    rw [map_append, sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} (clock : piece.Clock) (depth : Nat)

/-- The central window masks are one finer ambient reading on their original full central clock. -/
public theorem periodWindowBankAmbientArea_eq_refined (height : Sparse Rational 2) (grid : Quadrature)
    (spatial pivotDepth : Nat) :
    periodWindowBankAmbientArea (piece := piece) (clock := clock) (depth := depth) height grid spatial pivotDepth =
      periodWindowAmbientMaskArea (piece := piece) (window := clock.span piece) height grid
        (depth + spatial) pivotDepth := by
  let domain := clock.span piece
  let fixed (time : Rational) :=
    Cell.taggedReading (Cell.dyadic (contactWindowPivotSpan piece) pivotDepth) (fun pivot =>
      if clipValue level (contactWindowPhysical piece time pivot) ≤ 0 then
        contactWindowGaussian (piece := piece) height grid time pivot else 0)
  let value (part : Bounds) := Cell.taggedReading (Cell.dyadic part spatial) fixed
  have amount : (parts depth domain).length = 2 ^ depth := by
    have old := Cell.dyadic_count domain depth
    unfold Cell.dyadic at old
    rw [length_map] at old
    exact old
  unfold periodWindowBankAmbientArea
  change (List.ofFn fun index => value (Cell.dyadicPart domain depth index)).sum =
    Cell.taggedReading (Cell.dyadic domain (depth + spatial)) fixed
  have entries : (List.ofFn fun index => value (Cell.dyadicPart domain depth index)) = (parts depth domain).map value :=
    ofFn_map_cast (parts depth domain) amount.symm value
  rw [entries]
  exact flatten_reading domain depth spatial fixed

variable {clock depth} (bank : WindowBank piece clock depth rootDepth) (ready : ∀ index, (bank.windows.get index).Ready)

/-- The central chart may use a common increasing original physical mask after its exact orientation payment.

The original curved and angular readings still use the retained root
brackets. The true area mask uses one uniform physical mesh of the
original central contact rectangle. Its signed coordinate conversion
keeps the exact original two-axis endpoint payment.
-/
public theorem periodWindowBankCartesianGreen_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side) :
    let fine := depth + spatial.depth
    let samples := periodWindowBankSamples bank ready
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
    let observed := periodWindowCartesianMaskArea piece (clock.span piece) height grid fine
    Fraction.abs (observed + cartesian + geodesic - angular) ≤
      ((periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index => periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum) +
        periodWindowBankAmbientAllowance bank ready height grid spatial.depth fine) +
      Fraction.abs (periodWindowCartesianMaskCorrection piece (clock.span piece) height grid fine) := by
  let fine := depth + spatial.depth
  let samples := periodWindowBankSamples bank ready
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
  let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
  let observed := periodWindowCartesianMaskArea piece (clock.span piece) height grid fine
  let correction := periodWindowCartesianMaskCorrection piece (clock.span piece) height grid fine
  let ambient := periodWindowBankAmbientArea (piece := piece) (clock := clock) (depth := depth)
    height grid spatial.depth fine
  have same : ambient = observed + correction :=
    (periodWindowBankAmbientArea_eq_refined clock depth height grid spatial.depth fine).trans
      (periodWindowAmbientMask_eq_cartesian piece (clock.span piece) height grid fine)
  have paid := periodWindowBankAmbientGreen_le bank ready height grid spatial fine checked
  change Fraction.abs (observed + cartesian + geodesic - angular) ≤ _
  rw [show observed + cartesian + geodesic - angular =
    (ambient + cartesian + geodesic - angular) + (-correction) by rw [same]; ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paid (abs_neg_direct _).le)

end Purelib.Geometry.Surfaces.Implicit.Graph
