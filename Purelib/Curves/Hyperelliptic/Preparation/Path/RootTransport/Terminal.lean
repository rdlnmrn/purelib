module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Leg
public import Purelib.RootIsolation.Exact.Ownership.Endpoint.Matching

/-! # Match the terminal affine owner frame to an independent original isolation

The given target preparation owns its original isolated track list. The
transported owners keep their exact original starting indices. One actual
refinement in each pair of boxes certifies agreement with the selected
target track, and the stored matches give an executable inverse.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootContinuation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation
open Exact.Ownership.Endpoint (Matching)
open Track.Basic (WindingOneTrack)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}

/-- Use the same original terminal fibre cache to refine each of the retained terminal owners. -/
public def terminalTracks (continuation : data.RootContinuation) :
    (index : Fin (data.polynomialAt interval.upper).natDegree) →
      WindingOneTrack (data.polynomialAt interval.upper)
        (continuation.terminal.atIndex (Fin.cast continuation.terminalDegree.symm index)).val.box :=
  let terminal := continuation.terminal
  let fibre := continuation.terminalFibre
  fun index => fibre.track (terminal.atIndex (Fin.cast continuation.terminalDegree.symm index)).val

/-- The terminal refiner starts on the exact transported owner's box at the same degree index. -/
public theorem terminalTracks_box (continuation : data.RootContinuation)
    (index : Fin (data.polynomialAt interval.upper).natDegree) :
    (continuation.terminalTracks index).initial.box =
      (continuation.terminal.atIndex (Fin.cast continuation.terminalDegree.symm index)).val.box := by
  unfold terminalTracks
  exact continuation.terminalFibre.track_initialBox _

/-- Exact index and box readbacks preserve separation of a finite box family. -/
private theorem separateReadings {firstCount lastCount : Nat} (sameCount : firstCount = lastCount)
    (boxes : Fin firstCount → Box) (readings : Fin lastCount → Box)
    (sameBox : ∀ index, readings index = boxes (Fin.cast sameCount.symm index))
    (apart : ∀ left right, left ≠ right → (boxes left).Separated (boxes right))
    (left right : Fin lastCount) (different : left ≠ right) :
    (readings left).Separated (readings right) := by
  cases sameCount
  exact Eq.mpr (congrArg₂ Box.Separated (sameBox left) (sameBox right)) (apart left right different)

/-- Match the actual transported roots to the given independent isolation of the original terminal fibre.

The terminal reading uses the same cached fibre and owner family that the
transport trace produced. Each degree index is transported only through
the exact endpoint degree identity before the original matching runs.
-/
public def matchTerminal (continuation : data.RootContinuation)
    (target : FTA.Squarefree.Preparation continuation.terminalFibre.input) :
    Matching target continuation.terminalTracks :=
  let terminal := continuation.terminal
  @Matching.ofTracks (data.polynomialAt interval.upper) continuation.terminalFibre.input
    (fun index => (terminal.atIndex (Fin.cast continuation.terminalDegree.symm index)).val.box)
    target continuation.terminalTracks
    (separateReadings continuation.terminalDegree (fun index => (terminal.atIndex index).val.box)
      (fun index => (continuation.terminalTracks index).initial.box) continuation.terminalTracks_box
      (fun _ _ different => terminal.separated different))

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootContinuation
