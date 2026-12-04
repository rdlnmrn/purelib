module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaExit
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaPartition
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowTerminal
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Mask
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Original physical Green comparison at an opposite-face sweep exit -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_ne_zero_direct)
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (afterExit pivotSpan sweepExit_eq_upper tubeBox_content WindowBank)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source : Canonical → Rational} {cell : ClipCell level source}
variable {contactDepth rootDepth depth : Nat}

/-- A collapsed original physical window has zero Gaussian contribution for the actual ambient mask. -/
private theorem maskArea_zero (piece : ContactPiece cell contactDepth) (window : Bounds)
    (collapsed : window.width = 0) (height : Sparse Rational 2) (grid : Quadrature) (spatial : Nat) :
    periodWindowCartesianMaskArea piece window height grid spatial = 0 := by
  have paid := periodWindowMask_sub_whole_le piece window height grid spatial true
  dsimp only at paid
  rw [periodWindowWholeArea_empty_eq, tubeBox_content, collapsed, Fraction.Field.zero_mul_direct,
    Fraction.Field.zero_mul_direct] at paid
  let original := periodWindowCartesianMaskArea piece window height grid spatial
  change Fraction.abs (original - 0) ≤ 0 at paid
  rw [show original - 0 = original by ring1] at paid
  have zero := Basic.le_antisymm _ _ paid (Arithmetic.abs_nonneg_direct original)
  by_cases equality : original = 0
  · exact equality
  · exact False.elim (abs_ne_zero_direct equality zero)

variable {axis : Axis} (arc : ContactArc cell axis contactDepth)
variable {clock : (ContactPiece.sweep axis arc).Clock}
variable (bank : WindowBank (ContactPiece.sweep axis arc) clock depth rootDepth)
variable (ready : ∀ index, (bank.windows.get index).Ready)

/-- The final certain cut is the original kept portion of the sweep's physical exit face. -/
public def periodWindowBankSweepSide : FillingSide cell.sample.box :=
  (periodWindowBankTerminalCut bank ready).sweepSide (ContactPiece.sweep axis arc) rfl

/-- The original kept exit face reads exactly the final certain cut on its original tags. -/
public theorem periodWindowBankSweepSide_flux (height : Sparse Rational 2) (grid : Quadrature) (spatial : Nat) :
    (periodWindowBankSweepSide arc bank ready).flux spatial (axisConnection height grid) =
      periodWindowBankExit bank ready height grid spatial := by
  let piece := ContactPiece.sweep axis arc
  let first : Fin (2 ^ depth) := ⟨0, Nat.pow_pos (by decide)⟩
  have inside := ClockCell.dyadicPart_refines (clock.span piece) depth first
  have width := Arithmetic.sub_le_sub_direct inside.2 inside.1
  have positive := (bank.windowAt first (ready first)).val.positive.trans_le width
  exact ((periodWindowBankTerminalCut bank ready).sweepSide_flux piece clock positive rfl spatial
    (axisConnection height grid)).trans (periodWindowBankExit_eq_cut bank ready height grid spatial).symm

/-- Both independent original exit masks have zero area at the exact opposite-face sweep exit. -/
public theorem periodSweepExitMasks_zero (height : Sparse Rational 2) (grid : Quadrature) (spatial : Nat) :
    let piece := ContactPiece.sweep axis arc
    periodWindowCartesianMaskArea piece piece.exitClock height grid spatial = 0 ∧
      periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial = 0 := by
  let piece := ContactPiece.sweep axis arc
  have exactExit := sweepExit_eq_upper axis arc
  change piece.exitClock = ⟨piece.clockExtent.upper, piece.clockExtent.upper, le_rfl⟩ at exactExit
  have ribbonCollapsed : piece.exitClock.width = 0 := by
    rw [exactExit]
    change piece.clockExtent.upper - piece.clockExtent.upper = 0
    ring1
  have farCollapsed : (afterExit piece clock).width = 0 := by
    change piece.clockExtent.upper - piece.exitClock.upper = 0
    rw [exactExit]
    change piece.clockExtent.upper - piece.clockExtent.upper = 0
    ring1
  exact ⟨maskArea_zero piece piece.exitClock ribbonCollapsed height grid spatial,
    maskArea_zero piece (afterExit piece clock) farCollapsed height grid spatial⟩

/-- The unchanged opposite-face sweep has one Green payment on the three original physical area submeshes.

The original ribbon and far meshes have zero width, and the outgoing
physical face replaces the central cut at exactly the same tags. The
only payment is the central Green, original chord and ambient area fee.
-/
public theorem periodWindowBankSweepMaskGreen_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side) :
    let piece := ContactPiece.sweep axis arc
    let area := (periodWindowCartesianMaskArea piece (clock.span piece) height grid (depth + spatial.depth) +
      periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth) +
      periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial.depth
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let exits := periodWindowBankExit bank ready height grid spatial.depth
    let outer := (periodWindowBankSweepSide arc bank ready).flux spatial.depth (axisConnection height grid)
    let samples := periodWindowBankSamples bank ready
    let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
    Fraction.abs (area + ((cartesian - exits) + outer) + geodesic - angular) ≤
      ((periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index => periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum) +
        periodWindowBankAmbientAllowance bank ready height grid spatial.depth (depth + spatial.depth)) +
      Fraction.abs (periodWindowCartesianMaskCorrection piece (clock.span piece) height grid
        (depth + spatial.depth)) := by
  let piece := ContactPiece.sweep axis arc
  let central := periodWindowCartesianMaskArea piece (clock.span piece) height grid (depth + spatial.depth)
  let ribbon := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
  let far := periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial.depth
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
  let exits := periodWindowBankExit bank ready height grid spatial.depth
  let outer := (periodWindowBankSweepSide arc bank ready).flux spatial.depth (axisConnection height grid)
  let samples := periodWindowBankSamples bank ready
  let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
  have zeros : ribbon = 0 ∧ far = 0 := periodSweepExitMasks_zero arc (clock := clock) height grid spatial.depth
  have face : outer = exits := periodWindowBankSweepSide_flux arc bank ready height grid spatial.depth
  change Fraction.abs (((central + ribbon) + far) + ((cartesian - exits) + outer) + geodesic - angular) ≤ _
  rw [zeros.1, zeros.2, face, show ((central + 0) + 0) + ((cartesian - exits) + exits) + geodesic - angular =
    central + cartesian + geodesic - angular by ring1]
  exact periodWindowBankCartesianGreen_le bank ready height grid spatial checked

end Purelib.Geometry.Surfaces.Implicit.Graph
