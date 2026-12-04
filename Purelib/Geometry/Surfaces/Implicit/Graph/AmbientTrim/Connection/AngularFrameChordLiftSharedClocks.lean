module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftPeriod
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedSeams
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Dependent
import Purelib.Topology.BranchedCover.Double.Attachment
import Purelib.Topology.Chain.PathBoundary

/-! # Directed affine angular rows on the original shared contact clocks -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)
open Purelib.Topology.Chain.PathBoundary

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} (cycle : PieceBank.SharedCycle order)
variable (steps : Nat) (tags : Fin order.length → List Canonical) (grid : Quadrature)

/-- Each attempted word keeps the same original inside tags and the computed shared side points. -/
public abbrev SharedFrameAttempts := DependentVector fun index : Fin order.length =>
  ContactChordWord.Attempts (ambientTrimPolynomial height normal ambient) height grid
    (cycle.exitTag index steps) (cycle.entryTag index steps) (tags index)

/-- The original indexed results are read once for every retained shared contour arc. -/
public def readSharedFrameAttempts : SharedFrameAttempts cycle steps tags grid :=
  DependentVector.ofFn fun index => ContactChordWord.read (ambientTrimPolynomial height normal ambient)
    height grid (cycle.exitTag index steps) (cycle.entryTag index steps) (tags index)

/-- Every original arc's complete signed contact word still uses the same two actual common points. -/
public abbrev SharedFrameWords := DependentVector fun index : Fin order.length =>
  ContactChordWord (ambientTrimPolynomial height normal ambient) height grid
    (cycle.exitTag index steps) (cycle.entryTag index steps) (tags index)

set_option genInjectivity false in
/-- The shared frame readback keeps original attempts or adopts all of their exact directed words. -/
public inductive SharedFrameOutcome
  /-- The named actual original arc contains an unresolved affine chord or endpoint frame. -/
  | unresolved (attempts : SharedFrameAttempts cycle steps tags grid) (index : Fin order.length)
      (failed : ¬ (ContactChordWord.ready? (attempts.get index)).isSome = true)
  /-- All frame words are adopted from the original attempts at the same ordered positions. -/
  | ready (attempts : SharedFrameAttempts cycle steps tags grid) (words : SharedFrameWords cycle steps tags grid)
      (adopted : ∀ index, ContactChordWord.ready? (attempts.get index) = some (words.get index))

/-- Check the same bounded original observations on every arc without rebuilding their word proposals. -/
public def readSharedFrame : SharedFrameOutcome cycle steps tags grid := by
  let attempts := readSharedFrameAttempts cycle steps tags grid
  let observe := fun index : Fin order.length => ContactChordWord.ready? (attempts.get index)
  let found := DependentVector.ofFn observe
  exact match Check.check (fun index : Fin order.length => (found.get index).isSome = true) with
  | .invalid index failed => .unresolved attempts index (fun paid => failed
      ((congrArg Option.isSome (DependentVector.ofFn_get observe index)).trans paid))
  | .valid paid =>
    let chosen := fun index : Fin order.length => (found.get index).get (paid index)
    let words := DependentVector.ofFn chosen
    .ready attempts words fun index => by
      rw [DependentVector.ofFn_get chosen]
      exact (DependentVector.ofFn_get observe index).symm.trans (Option.some_get (paid index)).symm

/-- The actual finite cyclic successor gives an exact path on the original indexed occurrences. -/
private theorem cyclicPath {count : Nat} (positive : 0 < count) (first last : Fin count → Canonical)
    (joined : ∀ index, last index = first (cyclicSucc positive index)) :
    PathEndpoints first last (List.ofFn fun index => index) (first ⟨0, positive⟩) (first ⟨0, positive⟩) := by
  cases count with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ count =>
    have openWord := pathEndpoints_ofFn first last (fun index => index) (fun index =>
      (joined index.castSucc).trans (congrArg first (cyclicSucc_castSucc positive index)))
    exact openWord.castFinish ((joined (Fin.last count)).trans (congrArg first (cyclicSucc_last positive)))

/-- Expand each original arc occurrence to its same checked chronological segment list. -/
private theorem expandRows {Item Row : Type} {start finish : Item → Canonical} {first last : Canonical}
    {order : List Item} (path : PathEndpoints start finish order first last)
    (pieces : Item → List Row) (enter leave : Row → Canonical)
    (within : ∀ index, PathEndpoints enter leave (pieces index) (start index) (finish index)) :
    PathEndpoints enter leave (order.flatMap pieces) first last := by
  induction path with
  | nil point => exact .nil point
  | @cons index tail last rest expanded => exact (within index).append expanded

variable {cycle steps tags grid} (words : SharedFrameWords cycle steps tags grid)

/-- Export the actual original directed affine rows in the original indexed overlay order. -/
public def sharedFrameRows : List (ContactChordRow (ambientTrimPolynomial height normal ambient) height grid) :=
  (List.ofFn fun index : Fin order.length => index).flatMap (fun index => ContactChordWord.rows (words.get index))

/-- The affine angle path has exactly the same shared rational seam and return as the original closed word. -/
public theorem sharedFrameRows_closed : ∃ anchor : Direction (1 : Rational),
    PathEndpoints (fun row => (ContactChordRow.scan row).traversal.initial.direction)
      (fun row => (ContactChordRow.scan row).traversal.terminal.direction) (sharedFrameRows words) anchor anchor := by
  let first := fun index => cycle.entryTag index steps
  let last := fun index => cycle.exitTag index steps
  have original := cyclicPath cycle.nonempty first last (fun index => cycle.exit_eq_next_entry index steps)
  have physical := expandRows original (fun index => ContactChordWord.rows (words.get index))
    (fun row => row.1.1) (fun row => row.1.2) (fun index => ContactChordWord.rows_path (words.get index))
  unfold sharedFrameRows
  exact ContactChordRow.directionCycle physical

/-- The complete calibrated row lift equals the raw lift on the same original shared tags.

Every term keeps both original scans. The endpoint calibrations cancel
on the same literal shared points, even when their original root
brackets had different rational endpoints.
-/
public theorem sharedFrameRows_eq_raw :
    Lifted.sum ContactChordRow.unitPositive (fun row => (ContactChordRow.scan row).traversal.turn)
      (sharedFrameRows words) =
      Lifted.sum ContactChordRow.unitPositive (fun index => ContactChordWord.rawTurn (words.get index))
        (List.ofFn fun index : Fin order.length => index) := by
  let first := fun index => cycle.entryTag index steps
  let last := fun index => cycle.exitTag index steps
  let positions := List.ofFn fun index : Fin order.length => index
  let rowTurn := fun row : ContactChordRow (ambientTrimPolynomial height normal ambient) height grid =>
    (ContactChordRow.scan row).traversal.turn
  have original := cyclicPath cycle.nonempty first last (fun index => cycle.exit_eq_next_entry index steps)
  have cancelled := ContactChordWord.closedTurn_eq_raw original (fun index => words.get index)
  unfold sharedFrameRows
  rw [Lifted.sum_flatMap]
  exact (Lifted.sum_congr ContactChordRow.unitPositive positions
    (fun index => Lifted.sum ContactChordRow.unitPositive rowTurn (ContactChordWord.rows (words.get index)))
    (fun index => ContactChordWord.framedTurn (words.get index))
    (fun index _ => ContactChordWord.rows_turn (words.get index))).trans cancelled

/-- The signed winding uses the actual original crossings of the complete calibrated shared contour. -/
public def sharedFrameWinding : Int := ContactChordRow.signedWinding (sharedFrameRows words)

/-- The complete original affine word yields the integer lift of its own signed crossings. -/
public theorem sharedFrameRows_turn :
    Lifted.sum ContactChordRow.unitPositive (fun row => (ContactChordRow.scan row).traversal.turn)
      (sharedFrameRows words) =
      Lifted.integerTurns ContactChordRow.unitPositive (sharedFrameWinding words) := by
  obtain ⟨_, closed⟩ := sharedFrameRows_closed words
  exact ContactChordRow.turn_eq_winding closed

/-- Keep independent period and chord resolutions for the original normalized shared angle. -/
public def sharedFrameCutoff (radius : Rational) (positive : 0 < radius) :
    {limits : Nat × Nat // ∀ chordClock : Quadrature, limits.1 ≤ grid.depth → limits.2 ≤ chordClock.depth →
      Purelib.Data.Rat.Fraction.abs (ContactChordRow.normalizedReading (sharedFrameRows words) chordClock -
        (sharedFrameWinding words : Rational)) ≤ radius} :=
  ContactChordRow.normalizedCutoff (sharedFrameRows words) (sharedFrameWinding words)
    (sharedFrameRows_closed words) (sharedFrameRows_turn words) radius positive

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
