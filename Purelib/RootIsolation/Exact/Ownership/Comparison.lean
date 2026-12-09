module

public import Purelib.RootIsolation.Exact.Ownership.Basic
public import Purelib.RootIsolation.Track.Comparison.Refinement

/-!
# Root-program agreement with retained isolation owners

The original owner-selection certificate retains one strict refinement of
the supplied winding track. Comparisons through that same retained state
identify both original root programs without replacing either track.
-/

public section

namespace Purelib.RootIsolation.Exact.Ownership.Basic.OwnerSelection

open Purelib
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} {count : Nat} {output : Exact.Basic.Output polynomial ambient count}
  {track : Track.Basic.WindingOneTrack polynomial ambient}

/-- Read the same original isolation track at this retained owner index. -/
@[expose] def ownerTrack (selected : OwnerSelection output track) : Track.Basic.WindingOneTrack polynomial ambient :=
  output.tracks.get selected.owner

/-- Compare a localized track with its exact supplied original-owner approximation.

The owner-side strict comparison and final zero-tail boundary consume the
supplied value. Both intermediate branches share the same assignment-radius
track approximation and zero tail, retaining their original ordered tree.
-/
def approximationEquivalent_of_owner_value (selected : OwnerSelection output track)
    (input : FTA.Squarefree.Input polynomial)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    (ownerRetained : {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation (output.tracks.get selected.owner)}) :
    Equivalent (CoherentRoot.approximation track) ownerRetained.val := by
  let radius := Exact.Ownership.Radius.assignmentRadius polynomial ambient output
  have positive := Exact.Ownership.Radius.assignmentRadius_pos polynomial ambient output
  let state := track.refine track.initial radius positive
  let common := track.startingAt state
  have originalRefines : common.initial.box.Refines track.initial.box := track.nested _ _ _
  have ownerStrict : common.initial.box.StrictInterior (output.tracks.get selected.owner).initial.box :=
    selected.strict
  let commonApproximation := CoherentRoot.approximation common
  let commonTail := commonApproximation.tail 0
  let commonRetained : {value : CoherentRoot.Approximation //
      value = (CoherentRoot.approximation common).tail 0} := ⟨commonTail, rfl⟩
  have original := Track.Comparison.approximationEquivalent_of_initial_refines_of_inner_value
    input elimination clearances track common originalRefines 0 0 commonRetained
  have owner := Track.Comparison.approximationEquivalent_of_initial_strict_of_values input elimination clearances
    (output.tracks.get selected.owner) common ownerStrict 0 0
    ⟨ownerRetained.val.tail 0,
      congrArg (fun actual : CoherentRoot.Approximation => actual.tail 0) ownerRetained.property⟩
    commonRetained
  exact Equivalent.trans ((CoherentRoot.approximation track).tail_equivalent 0)
    (Equivalent.trans original (Equivalent.trans owner.symm
      (ownerRetained.val.tail_equivalent 0).symm))

/-- A retained finite owner selection identifies the supplied track's original approximation with its original owner.

The assignment-radius refinement is the same one certified by the selection.
It refines the supplied track and lies strictly inside the selected original
owner. Both comparisons consume the retained elimination and clearance
provider and preserve their original zero-floor root programs.
-/
def approximationEquivalent (selected : OwnerSelection output track) (input : FTA.Squarefree.Input polynomial)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination) :
    Equivalent (CoherentRoot.approximation track)
      (CoherentRoot.approximation (output.tracks.get selected.owner)) :=
  selected.approximationEquivalent_of_owner_value input elimination clearances
    ⟨CoherentRoot.approximation (output.tracks.get selected.owner), rfl⟩

/-- The same retained owner selection identifies the actual coherent root names of both original tracks. -/
def namedEquivalent (selected : OwnerSelection output track) (input : FTA.Squarefree.Input polynomial)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination) :
    NamedEquivalent (CoherentRoot.named track).name
      (CoherentRoot.named (output.tracks.get selected.owner)).name :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (selected.approximationEquivalent input elimination clearances)

end Purelib.RootIsolation.Exact.Ownership.Basic.OwnerSelection
