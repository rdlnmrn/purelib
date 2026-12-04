module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCut
-- Read the same original sweep occurrence at its directed port.
-- The tag equation uses the original directed sweep-port selector.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
-- Replaying a side at the same depth unfolds the original sweep constructor.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact

/-! # Replace the upper transverse sweep with two original turn children -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.TransverseCut

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {model : Sparse Rational 2} {source} {axis : Axis} {depth childDepth : Nat}
variable {cell lowCell highCell leftCell rightCell : ClipCell model source}
variable {parent : ContactArc cell axis depth}
variable {earlier : ContactArc lowCell axis depth} {later : ContactArc highCell axis depth}
variable {left : ContactTurn.AtDepth leftCell childDepth} {right : ContactTurn.AtDepth rightCell childDepth}
variable (transverse : parent.TransverseCut earlier later) (pivot : later.PivotCut left right)

/-- Retain the original sweep occurrence and both turn occurrences, with their original root depths. -/
public def refineUpper (_transverse : parent.TransverseCut earlier later) :
    List (Sum (Σ leaf : ClipCell model source, ContactPiece leaf depth)
      (Σ leaf : ClipCell model source, ContactPiece leaf childDepth)) :=
  let turns := pivot.word.map Sum.inr
  let sweep := Sum.inl earlier.sweepOccurrence
  if parent.sweep.increasingClock then sweep :: turns else turns ++ [sweep]

/-- The original midpoint tag on a specified physical side of an admitted sweep. -/
private def sweepSideTag {leaf : ClipCell model source} (arc : ContactArc leaf axis depth)
    (upper : Bool) : Canonical :=
  fiberPoint axis (arc.sideClock upper) (rootMidpoint (arc.sideBracket upper).interval)

/-- The exact same root depth and original geometry reproduce the retained original sample. -/
private theorem bracket_replay {leaf : ClipCell model source} (arc : ContactArc leaf axis depth)
    (upper : Bool) :
    ((ContactArc.ofSweep leaf arc.contact arc.sweep depth).sideBracket upper).interval =
      (arc.sideBracket upper).interval := by
  cases upper
  · exact congrArg (·.interval) arc.lower_eq.symm
  · exact congrArg (·.interval) arc.upper_eq.symm

/-- The two certified cuts form one directed path on the original sweep and both actual turn children.

The first cut uses the same actual depth on both original sweep pieces.
The second cut preserves the two original keys of the upper piece.
The full output keeps its parent endpoints even in reversed orientation.
-/
public theorem refineUpper_tagPath :
    PathEndpoints (Sum.elim (ContactWord.tag false) (ContactWord.tag false))
      (Sum.elim (ContactWord.tag true) (ContactWord.tag true))
      (transverse.refineUpper pivot)
      (ContactWord.tag false parent.sweepOccurrence) (ContactWord.tag true parent.sweepOccurrence) := by
  have lowEnd : sweepSideTag parent false = sweepSideTag earlier false :=
    congrArg₂ (fiberPoint axis) transverse.partitions.2.2.1
      (congrArg rootMidpoint (transverse.outer_replay.1.trans (bracket_replay earlier false)))
  have highEnd : sweepSideTag parent true = sweepSideTag later true :=
    congrArg₂ (fiberPoint axis) transverse.partitions.2.2.2.2.symm
      (congrArg rootMidpoint (transverse.outer_replay.2.trans (bracket_replay later true)))
  have overlap : sweepSideTag earlier true = sweepSideTag later false := by
    have spans := transverse.partitions.1.symm.trans transverse.partitions.2.1
    have common := earlier.shared_interval later spans transverse.partitions.2.2.2.1
    exact congrArg₂ (fiberPoint axis) transverse.partitions.2.2.2.1 (congrArg rootMidpoint common)
  let Sweep := Σ leaf : ClipCell model source, ContactPiece leaf depth
  let Turn := Σ leaf : ClipCell model source, ContactPiece leaf childDepth
  let start : Sum Sweep Turn → Canonical := Sum.elim (ContactWord.tag false) (ContactWord.tag false)
  let finish : Sum Sweep Turn → Canonical := Sum.elim (ContactWord.tag true) (ContactWord.tag true)
  let continued : PathEndpoints start finish [Sum.inl earlier.sweepOccurrence]
      (ContactWord.tag false earlier.sweepOccurrence) (ContactWord.tag true earlier.sweepOccurrence) :=
    .cons (.nil _)
  let turns : PathEndpoints start finish (pivot.word.map Sum.inr)
      (ContactWord.tag false later.sweepOccurrence) (ContactWord.tag true later.sweepOccurrence) :=
    pivot.tagPath.map Sum.inr (fun _ => rfl) (fun _ => rfl)
  unfold refineUpper
  cases forward : parent.sweep.increasingClock
  · have a := transverse.direction.1.trans forward
    have b := transverse.direction.2.trans forward
    have entrance : ContactWord.tag false later.sweepOccurrence = ContactWord.tag false parent.sweepOccurrence := by
      change sweepSideTag later (!later.sweep.increasingClock) = sweepSideTag parent (!parent.sweep.increasingClock)
      rw [b, forward]
      exact highEnd.symm
    have middle : ContactWord.tag false earlier.sweepOccurrence = ContactWord.tag true later.sweepOccurrence := by
      change sweepSideTag earlier (!earlier.sweep.increasingClock) = sweepSideTag later later.sweep.increasingClock
      rw [a, b]
      exact overlap
    have finish : ContactWord.tag true earlier.sweepOccurrence = ContactWord.tag true parent.sweepOccurrence := by
      change sweepSideTag earlier earlier.sweep.increasingClock = sweepSideTag parent parent.sweep.increasingClock
      rw [a, forward]
      exact lowEnd.symm
    exact (turns.castStart entrance).append ((continued.castStart middle).castFinish finish)
  · have a := transverse.direction.1.trans forward
    have b := transverse.direction.2.trans forward
    have entrance : ContactWord.tag false earlier.sweepOccurrence = ContactWord.tag false parent.sweepOccurrence := by
      change sweepSideTag earlier (!earlier.sweep.increasingClock) = sweepSideTag parent (!parent.sweep.increasingClock)
      rw [a, forward]
      exact lowEnd.symm
    have middle : ContactWord.tag false later.sweepOccurrence = ContactWord.tag true earlier.sweepOccurrence := by
      change sweepSideTag later (!later.sweep.increasingClock) = sweepSideTag earlier earlier.sweep.increasingClock
      rw [a, b]
      exact overlap.symm
    have finish : ContactWord.tag true later.sweepOccurrence = ContactWord.tag true parent.sweepOccurrence := by
      change sweepSideTag later later.sweep.increasingClock = sweepSideTag parent parent.sweep.increasingClock
      rw [b, forward]
      exact highEnd.symm
    exact (continued.castStart entrance).append ((turns.castStart middle).castFinish finish)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.TransverseCut
