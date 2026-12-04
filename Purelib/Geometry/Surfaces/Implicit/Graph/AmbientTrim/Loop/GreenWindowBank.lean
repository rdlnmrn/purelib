module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowSeam
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBankReadback
-- Identify the exact four terms of the existing sewn boundary.
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Tactic.Ring

/-! # Green comparison of the entire original central window bank -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_add sum_zero sum_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (WindowBank)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock} {depth : Nat}
variable (bank : WindowBank piece clock depth rootDepth) (ready : ∀ index, (bank.windows.get index).Ready)

/-- The sampled clock interval remains in the same original closed clock of its contact piece. -/
public theorem windowInside (index : Fin (2 ^ depth)) :
    (ClockCell.dyadicPart (clock.span piece) depth index).Refines (clock.fullSpan piece) := by
  have cells := ClockCell.dyadicPart_refines (clock.span piece) depth index
  exact ⟨cells.1, cells.2.trans piece.exitClock.valid⟩

/-- The original central area folds all checked window charts in their unchanged clock order. -/
@[expose] public def periodWindowBankArea (height : Sparse Rational 2) (grid : Quadrature)
    (spatial : Nat) : Rational :=
  (List.ofFn fun index => periodContactWindowArea (bank.windowAt index (ready index)).val height grid spatial).sum

/-- The uncancelled central boundary has the original chords, retained walls, and only the two end cuts. -/
@[expose] public def periodWindowBankBoundary (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  let count := 2 ^ depth
  let positive : 0 < count := Nat.pow_pos (by decide)
  let first : Fin count := ⟨0, positive⟩
  let last : Fin count := ⟨count - 1, Nat.sub_lt positive (by decide)⟩
  let coefficient := axisConnection height grid
  let cutRead := coefficient (piece.port false).axis
  let walls := (List.ofFn fun index =>
    let row := (bank.windowAt index (ready index)).val
    let chord := contactWindowEdge row 0
    periodChordReading height grid spatial chord.1 chord.2 +
      (row.longitudinal piece clock (windowInside index)).flux spatial.depth coefficient).sum
  walls + ((bank.windowAt first (ready first)).val.entryCut piece spatial.depth cutRead +
    (bank.windowAt last (ready last)).val.exitCut piece spatial.depth cutRead)

/-- Sum the actual window Green fees and the actual reversed tag allowances of all its original sides. -/
public def periodWindowBankAllowance (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  (List.ofFn fun index =>
    let row := (bank.windowAt index (ready index)).val
    (periodContactWindowGreen row height grid spatial).val +
      Fraction.abs (periodContactWindowSeamCorrection row clock (windowInside index) height grid spatial.depth)).sum

/-- The whole central window bank has one Green bound after its original internal cuts cancel exactly.

Every remaining chord and wall still uses its actual original sampled
coefficient. The difference between directed and physical left tags is
paid locally by the retained exact endpoint terms.
-/
public theorem periodWindowBankGreen_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side) :
    Fraction.abs (periodWindowBankArea bank ready height grid spatial.depth +
      periodWindowBankBoundary bank ready height grid spatial) ≤
      periodWindowBankAllowance bank ready height grid spatial := by
  let indices := List.ofFn fun index : Fin (2 ^ depth) => index
  let area (index : Fin (2 ^ depth)) :=
    periodContactWindowArea (bank.windowAt index (ready index)).val height grid spatial.depth
  let sewn (index : Fin (2 ^ depth)) :=
    periodContactWindowSewnBoundary (bank.windowAt index (ready index)).val clock (windowInside index)
      height grid spatial
  let fee (index : Fin (2 ^ depth)) :=
    let row := (bank.windowAt index (ready index)).val
    (periodContactWindowGreen row height grid spatial).val +
      Fraction.abs (periodContactWindowSeamCorrection row clock (windowInside index) height grid spatial.depth)
  have table (f : Fin (2 ^ depth) → Rational) : (indices.map f).sum = (List.ofFn f).sum := by
    unfold indices
    rw [map_ofFn]
    rfl
  have paid := sum_sub_le (fun index => area index + sewn index) (fun _ => 0) fee indices (fun index _ => by
    have same : area index + sewn index - 0 = area index + sewn index := by ring1
    rw [same]
    exact periodContactWindowGreen_sewn (bank.windowAt index (ready index)).val clock (windowInside index)
      height grid spatial (checked index))
  rw [sum_zero, sum_add] at paid
  have separated : (indices.map area).sum + (indices.map sewn).sum - 0 =
      (indices.map area).sum + (indices.map sewn).sum := by ring1
  rw [separated] at paid
  have cuts := bank.cutReading_eq ready spatial.depth (axisConnection height grid (piece.port false).axis)
  let coefficient := axisConnection height grid
  let cutRead := coefficient (piece.port false).axis
  let chordWall (index : Fin (2 ^ depth)) :=
    let row := (bank.windowAt index (ready index)).val
    let chord := contactWindowEdge row 0
    periodChordReading height grid spatial chord.1 chord.2 +
      (row.longitudinal piece clock (windowInside index)).flux spatial.depth coefficient
  let endCuts (index : Fin (2 ^ depth)) :=
    let row := (bank.windowAt index (ready index)).val
    row.entryCut piece spatial.depth cutRead + row.exitCut piece spatial.depth cutRead
  have boundary : (indices.map sewn).sum = periodWindowBankBoundary bank ready height grid spatial := by
    calc
      _ = (indices.map fun index => chordWall index + endCuts index).sum := by
        apply sum_congr
        intro index _
        unfold sewn periodContactWindowSewnBoundary chordWall endCuts
        dsimp only
        ring1
      _ = (List.ofFn chordWall).sum + (List.ofFn endCuts).sum := by rw [sum_add, table, table]
      _ = _ := by
        unfold periodWindowBankBoundary
        dsimp only at cuts ⊢
        rw [show (List.ofFn endCuts).sum = _ from cuts]
  rw [boundary, table area, table fee] at paid
  exact paid

end Purelib.Geometry.Surfaces.Implicit.Graph
