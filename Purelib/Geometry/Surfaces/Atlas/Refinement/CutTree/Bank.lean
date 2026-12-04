module

public import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree
public import Purelib.Integration.Partition.Unit.Common.Reverse
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Bank
import Purelib.Data.List.GetD

/-! # Exact opposite leaf banks of a finite coordinate-cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Partition
open Unit.Common (CommonEntry CommonRefinement)
open Purelib.Topology.Surface.Triangulation.EdgeSplit
open Unit.Reverse (partition point)

variable {source : Canonical → Rational} {box : Box} {parent : CachedProgram}

/-- Read the original terminal side at the given ordered exterior position and local clock. -/
public def exteriorLeafPointAt (tree : CutTree source box parent) (side : Fin 4)
    (index : Nat) (time : Rational) : Option Canonical :=
  (Data.List.getElem? (tree.exteriorLeafSlots side) index).map fun leaf =>
    (tree.leafAt leaf.1).1.sidePoint leaf.2 time

/-- The actual leaf point and the retained directed interval read the same parent-side point. -/
public theorem exteriorLeafPointAt_clock (tree : CutTree source box parent) (proper : box.Proper)
    (side : Fin 4) (clock : Unit.Normalized)
    (intervals : clock.intervals = (tree.exteriorLeafSlots side).map (tree.exteriorLeafInterval side))
    (index : Nat) (time : Rational) :
    tree.exteriorLeafPointAt side index time =
      (Data.List.getElem? clock.intervals index).map fun interval =>
        box.sidePoint side (Affine.sourceParameter interval time) := by
  unfold exteriorLeafPointAt
  rw [intervals, Data.List.getElem?_map]
  cases read : Data.List.getElem? (tree.exteriorLeafSlots side) index with
  | none => rfl
  | some leaf =>
    exact congrArg some (tree.exteriorLeafPoint proper side leaf (Data.List.mem_of_getElem? _ _ _ read) time)

/-- A common opposite-clock entry identifies the two actual terminal bank points.

The finite row keeps its original left and right interval owners. Both
partitions are certified to read the original bounded leaf slots, and
the original coordinate cut supplies the reversed whole-side equation.
The two leaf points therefore agree before any physical chart evaluation.
-/
public theorem oppositeBankLeafPoints {root : Box} (cut : CoordinateCut root)
    {firstProgram lastProgram : CachedProgram}
    (first : CutTree source (cut.child 0) firstProgram) (last : CutTree source (cut.child 1) lastProgram)
    (firstProper : (cut.child 0).Proper) (lastProper : (cut.child 1).Proper)
    (firstClock lastClock : Unit.Normalized)
    (firstIntervals : firstClock.intervals =
      (first.exteriorLeafSlots (cut.bank 0)).map (first.exteriorLeafInterval (cut.bank 0)))
    (lastIntervals : lastClock.intervals =
      (last.exteriorLeafSlots (cut.bank 1)).map (last.exteriorLeafInterval (cut.bank 1)))
    (row : CommonEntry firstClock (partition lastClock)) (time : Rational) :
    last.exteriorLeafPointAt (cut.bank 1) row.originalRight.index (row.rightParameter time) =
      first.exteriorLeafPointAt (cut.bank 0) row.leftOwner.index (row.leftParameter (point time)) :=
  row.reverse_piece_image (fun t => some ((cut.child 0).sidePoint (cut.bank 0) t))
    (fun t => some ((cut.child 1).sidePoint (cut.bank 1) t))
    (first.exteriorLeafPointAt (cut.bank 0)) (last.exteriorLeafPointAt (cut.bank 1))
    (fun t => congrArg some (cut.bank_sidePoint t))
    (fun t => (first.exteriorLeafPointAt_clock firstProper (cut.bank 0) firstClock firstIntervals _ t).trans
      (congrArg (fun result => result.map fun interval =>
        (cut.child 0).sidePoint (cut.bank 0) (Affine.sourceParameter interval t)) row.leftOwner.at_index))
    (fun t => (last.exteriorLeafPointAt_clock lastProper (cut.bank 1) lastClock lastIntervals _ t).trans
      (congrArg (fun result => result.map fun interval =>
        (cut.child 1).sidePoint (cut.bank 1) (Affine.sourceParameter interval t)) row.originalRight.at_index))
    time

/-- A chronological bank sample word reads the endpoints of the corresponding actual interval list. -/
private theorem pointPairs_intervals {Point : Type u} (image : Rational → Point)
    (first finish : Rational) (cuts : List Rational) :
    Interior.Bank.pointPairs (image first) (image finish) (cuts.map image) =
      (Interval.intervalsBetween first finish cuts).map (fun span => (image span.start, image span.finish)) := by
  induction cuts generalizing first with
  | nil => rfl
  | cons cut remaining next =>
    change (image first, image cut) ::
        Interior.Bank.pointPairs (image cut) (image finish) (remaining.map image) = _
    exact congrArg (List.cons (image first, image cut)) (next cut)

/-- Split the actual original interior incidence at every cut of the retained common opposite clock.

The selected original internal slot reads the two actual whole-bank
endpoints. Each inserted point evaluates the original chart on the same
merged clock. The returned finite target retains a checked incidence
and independent Euler equality, and its ordered internal slots read
the exact endpoints of the actual common intervals.
-/
public def refineOppositeBankTopology {Point : Type u} {root : Box} (cut : CoordinateCut root)
    (seed : Interior.Bank Point) (chart : Canonical → Point)
    (seedEndpoints : seed.edgePoints seed.selected =
      (chart ((cut.child 0).sidePoint (cut.bank 0) 0), chart ((cut.child 0).sidePoint (cut.bank 0) 1)))
    {firstClock lastClock : Unit.Normalized}
    (common : CommonRefinement firstClock (partition lastClock)) :
    let image := fun t => chart ((cut.child 0).sidePoint (cut.bank 0) t)
    { result : Interior.Bank.Refinement seed (common.partition.cuts.map image) //
      result.pieces.map result.target.edgePoints =
        common.partition.intervals.map (fun span => (image span.start, image span.finish)) } := by
  intro image
  let refined := seed.refine (common.partition.cuts.map image)
  refine ⟨refined, ?_⟩
  rw [refined.pieces_points, seedEndpoints, common.partition.intervals_eq]
  exact pointPairs_intervals image 0 1 common.partition.cuts

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree
