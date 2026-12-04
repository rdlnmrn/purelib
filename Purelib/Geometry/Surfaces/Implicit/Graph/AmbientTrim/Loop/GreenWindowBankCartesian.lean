module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowTerminal
-- Use the original central boundary's ordered chart chord and the actual two cut readers.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowBank
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Exact original external Cartesian faces of a central contact window bank -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_add)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (WindowBank firstWindow_lower)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock} {depth : Nat}
variable (bank : WindowBank piece clock depth rootDepth) (ready : ∀ index, (bank.windows.get index).Ready)

/-- The first genuine window in the original nonempty dyadic bank. -/
private def entranceIndex (depth : Nat) : Fin (2 ^ depth) := ⟨0, Nat.pow_pos (by decide +kernel)⟩

/-- The unchanged ordered original affine chords of the central window bank. -/
public def periodWindowBankChordSum (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum

/-- The original longitudinal sides and first entry face exterior to the central contact window bank. -/
public def periodWindowBankCartesianSides : List (FillingSide cell.sample.box) :=
  (List.ofFn fun index =>
    let saved := (bank.windowAt index (ready index)).val
    saved.longitudinal piece clock (windowInside index)) ++
    [(bank.windowAt (entranceIndex depth) (ready (entranceIndex depth))).val.entrySide piece]

/-- Re-express the remaining central boundary on its exact original Cartesian face occurrences.

The first retained face and every original longitudinal wall use the
same physical left tags. The outgoing cut is separated for whichever
original terminal fill is admitted.
-/
public theorem periodWindowBankCartesian_eq_sides (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let coefficient := axisConnection height grid
    periodWindowBankBoundary bank ready height grid spatial - periodWindowBankChordSum bank ready height grid spatial -
        periodWindowBankExit bank ready height grid spatial.depth =
      ((periodWindowBankCartesianSides bank ready).map fun side => side.flux spatial.depth coefficient).sum := by
  let coefficient := axisConnection height grid
  let entrance := entranceIndex depth
  let initial := (bank.windowAt entrance (ready entrance)).val
  let exit := periodWindowBankExit bank ready height grid spatial.depth
  let chord (index : Fin (2 ^ depth)) :=
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2
  let wall (index : Fin (2 ^ depth)) :=
    let row := (bank.windowAt index (ready index)).val
    (row.longitudinal piece clock (windowInside index)).flux spatial.depth coefficient
  let original := List.ofFn (fun index : Fin (2 ^ depth) => index)
  have total : (List.ofFn (fun index => chord index + wall index)).sum =
      (List.ofFn chord).sum + (List.ofFn wall).sum := by
    have same (read : Fin (2 ^ depth) → Rational) : (original.map read).sum = (List.ofFn read).sum :=
      congrArg List.sum (OfFn.Basic.map_ofFn (function := fun index => index) (transform := read))
    have added := sum_add chord wall original
    rwa [same, same, same] at added
  have face := initial.entrySide_flux piece clock (windowInside entrance)
    (firstWindow_lower piece clock depth entrance rfl) spatial.depth coefficient
  unfold periodWindowBankCartesianSides
  dsimp only
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, OfFn.Basic.map_ofFn]
  change (List.ofFn (fun index => chord index + wall index)).sum +
      (initial.entryCut piece spatial.depth (coefficient (piece.port false).axis) + exit) -
      (List.ofFn chord).sum - exit =
    (List.ofFn wall).sum + ((initial.entrySide piece).flux spatial.depth coefficient + 0)
  rw [total, face]
  ring1

end Purelib.Geometry.Surfaces.Implicit.Graph
