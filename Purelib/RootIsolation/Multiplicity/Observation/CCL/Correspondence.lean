module

public import Purelib.RootIsolation.Multiplicity.Observation.CCL.Admission
public import Purelib.Riemann.RootContinuation.CoherentRoot.Comparison
public import Purelib.RootIsolation.Exact.Ownership.Basic
import Purelib.RootIsolation.Track.Transport

/-!
# Identifying a supported root in a retained higher observation

The actual CCL attachment owns its own squarefree isolation. Its ownership
operation selects a track for a supported independent root of the same factor.
Nested-root comparisons connect that root to the selected original admission.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

set_option genInjectivity false in
/-- The retained ownership selection, actual degree index and comparison at one higher observation.

The index has the same value as the original isolation's selected track-list
index. The comparison concerns that exact indexed admission and the supplied
independent root, without identifying their nominal owners. -/
structure HigherMatch {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite) (context : Context.Basic.PositiveContext input.entries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (degree : 2 ≤ context.focus.part.polynomial.natDegree)
    (data : Basic.ObservationCCL (.higher boxes degree))
    {track : Track.Basic.WindingOneTrack context.focus.part.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox context.focus.part.polynomial)}
    (root : CoherentRoot.CertifiedName track) where
  /-- The retained ownership selection of `track` within the observation's isolation. -/
  selection : Exact.Ownership.Basic.OwnerSelection data.boxes.isolation track
  /-- The degree-bounded index of the selected track in the higher observation. -/
  index : Fin context.focus.part.polynomial.natDegree
  /-- The degree index has the same value as the isolation's selected owner index. -/
  index_val : index.val = selection.owner.val
  /-- Operational equivalence linking the independent root to the admitted channel at `index`. -/
  equivalent : NamedEquivalent root.value.name (Admission.ofObservation (.higher boxes degree) data index).channel.name

/-- Assign a supported independent root to the actual higher observation's admitted track.

The original attachment's ownership operation computes the selected track and
assignment-radius refinement once. The same refinement is strictly inside both
original tracks, so finite nested-root comparison links their coherent names.
The result does not assume that the independent root already agrees with a
bank site. -/
def higher {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite) (context : Context.Basic.PositiveContext input.entries)
    (boxes : FTA.Squarefree.BoxResult context.focus.part.polynomial)
    (degree : 2 ≤ context.focus.part.polynomial.natDegree)
    (data : Basic.ObservationCCL (.higher boxes degree))
    {track : Track.Basic.WindingOneTrack context.focus.part.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox context.focus.part.polynomial)}
    (root : CoherentRoot.CertifiedName track)
    (supported : track.initial.box.Refines data.boxes.isolation.support) :
    HigherMatch input context boxes degree data root := by
  let output := data.boxes.isolation
  let selection := data.boxes.ownership track supported
  have indexBound : selection.owner.val < context.focus.part.polynomial.natDegree :=
    Eq.mp (congrArg (fun count : Nat => selection.owner.val < count) output.tracks_length)
      selection.owner.isLt
  let index : Fin context.focus.part.polynomial.natDegree :=
    ⟨selection.owner.val, indexBound⟩
  have indexEq : output.trackIndex index = selection.owner := Fin.ext rfl
  have trackEq : output.trackAt index = output.tracks.get selection.owner :=
    congrArg (fun owner => output.tracks.get owner) indexEq
  let squarefree : FTA.Squarefree.Input context.focus.part.polynomial :=
    ⟨context.focus.part.squarefree, degree⟩
  let intermediate := CoherentRoot.certifiedName (track.atState selection.refined) squarefree.degreePositive
  let admittedRoot := CoherentRoot.certifiedName (output.trackAt index) context.focus.degreePositive
  have strictOwner : selection.refined.box.StrictInterior (output.trackAt index).initial.box := by
    rewrite [trackEq]
    exact selection.refined_strict
  have fromOriginal := root.equivalent_nested squarefree intermediate selection.refined_strict_source
  have fromOwner := admittedRoot.equivalent_nested squarefree intermediate strictOwner
  have agreement : NamedEquivalent root.value.name
      (Admission.ofObservation (.higher boxes degree) data index).channel.name := by
    change NamedEquivalent root.value.name admittedRoot.value.name
    exact fromOriginal.trans fromOwner.symm
  exact ⟨selection, index, rfl, agreement⟩

end Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence
