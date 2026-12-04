module

public import Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion
public import Purelib.Riemann.RootContinuation.CoherentRoot.Identification
public import Purelib.RootIsolation.Newton.Band.Reambient
public import Purelib.RootIsolation.Track.Newton.Build
import Purelib.Polynomial.Dense.Gaussian.Coprime.Operations
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Geometry.Rational.Box.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Comparing a fitted band with its original root

A Newton band retained inside an original winding-one state can be used to
start a track in a different ambient. The constant-one factor region compares
the two actual cached root channels without equating their ambient indices.
-/

public section

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Reambient

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Factorization
open Dense.Gaussian.Coprime
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence

/-- The Newton track built from the fitted state and the original squarefree input. -/
@[expose] def fittedTrack {polynomial : GaussianPolynomial} {target : Box}
    (input : FTA.Squarefree.Input polynomial)
    (fitted : State.WindingOne.Basic.WindingOneState polynomial target) : WindingOneTrack polynomial target :=
  Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree input.elimination fitted

/-- The coherent cached root of the actual fitted Newton track. -/
@[expose] def fittedRoot {polynomial : GaussianPolynomial} {target : Box}
    (input : FTA.Squarefree.Input polynomial)
    (fitted : State.WindingOne.Basic.WindingOneState polynomial target) : CertifiedName (fittedTrack input fitted) :=
  certifiedName (fittedTrack input fitted) input.degreePositive

/-- A fitted original band and its source track represent the same root.

The exact box readback ties the target state to the original Newton band.
Its strict nesting in the original track's initial box lets the existing
constant-cofactor factor-region comparison use the original cached channels
even when the two ambient boxes have no refinement relation.
-/
def equivalent {polynomial : GaussianPolynomial} {ambient target : Box} {degreeBound : Nat}
    (input : FTA.Squarefree.Input polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    {track : WindingOneTrack polynomial ambient} (originalRoot : CertifiedName track)
    {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (prepared : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree elimination
      track.initial.raw epsilon positive target)
    (fitted : State.WindingOne.Basic.WindingOneState polynomial target)
    (targetRoot : CertifiedName (fittedTrack input fitted))
    (sameBox : fitted.box = prepared.original.box) :
    NamedEquivalent originalRoot.value.name targetRoot.value.name := by
  let targetTrack := fittedTrack input fitted
  let one : GaussianPolynomial := DensePolynomial.constant 1
  have factorization : Identity.ProductIdentity polynomial polynomial one :=
    Identity.factorizationOfCandidateEvals polynomial polynomial one (by
      intro point _
      rewrite [DensePolynomial.eval_constant]
      exact (Gaussian.Basic.mul_one _).symm)
  let coprime := Operations.CoprimeCertificate.constantRight input.nonzero
  let localOne : FactorRegion.LocalCofactor one targetTrack.initial.box :=
    .inl ⟨1, by decide, by decide⟩
  let region := FactorRegion.ofRoot targetRoot polynomial one input.nonzero factorization coprime 0 (some localOne)
  have targetNested : targetTrack.initial.box.Refines track.initial.box := by
    change fitted.box.Refines track.initial.box
    rw [sameBox]
    exact Box.Refinement.StrictInterior.refines prepared.original.strictCurrent
  have nested : region.current.box.Refines track.initial.box := by
    rw [region.current_eq, targetRoot.stateAt_eq]
    exact (state_refines_of_le targetTrack (Nat.zero_le region.index)).trans targetNested
  exact region.equivalent input originalRoot nested

set_option genInjectivity false in
/-- The actual fitted-root assignment and its original-source comparison.

The selected bounded index belongs to the supplied original partition and
its retained family. The comparison keeps the original input root as well as
the new fitted root; no owner index or equality is supplied by the caller.
-/
structure Assignment {polynomial : GaussianPolynomial} {ambient target : Box}
    {track : WindingOneTrack polynomial ambient} (input : FTA.Squarefree.Input polynomial)
    (originalRoot : CertifiedName track)
    (fitted : State.WindingOne.Basic.WindingOneState polynomial target)
    (targetRoot : CertifiedName (fittedTrack input fitted)) {count : Nat}
    (output : Exact.Basic.Output polynomial target count) (cache : Family output.tracks) where
  /-- The actual assignment of the fitted root to the supplied partition. -/
  selected : CoherentRoot.Assignment output cache targetRoot
  /-- The original root agrees with that selected original cached owner. -/
  original_equivalent : NamedEquivalent originalRoot.value.name (cache.get selected.selection.owner).value.name

constructive_injectivity Assignment

/-- Compute the original partition owner of a fitted cross-ambient root.

The input cache and partition are retained. Their computed owner selection
is composed with the same-band comparison, rather than supplied as a target
root equality.
-/
@[expose] def assign {polynomial : GaussianPolynomial} {ambient target : Box} {degreeBound : Nat}
    (input : FTA.Squarefree.Input polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    {track : WindingOneTrack polynomial ambient} (originalRoot : CertifiedName track)
    {epsilon : Rat.Fraction.Rational} {positive : 0 < epsilon}
    (prepared : Newton.Band.Reambient.Preparation input.degreeAtLeastTwo input.squarefree elimination
      track.initial.raw epsilon positive target)
    (fitted : State.WindingOne.Basic.WindingOneState polynomial target)
    (targetRoot : CertifiedName (fittedTrack input fitted))
    (sameBox : fitted.box = prepared.original.box) {count : Nat}
    (output : Exact.Basic.Output polynomial target count) (cache : Family output.tracks)
    (supported : fitted.box.Refines output.support) : Assignment input originalRoot fitted targetRoot output cache :=
  let selected := CoherentRoot.Assignment.select input output cache targetRoot supported
  { selected := selected
    original_equivalent :=
      (equivalent input elimination originalRoot prepared fitted targetRoot sameBox).trans selected.equivalent }

/-- A source already identified with an original cached root selects that same owner.

The original partition's separation certificates rule out a different
selected index. The supplied channel comparison concerns the actual cached
root and source; no owner equality or target count is assumed.
-/
theorem Assignment.selected_eq_of_cached {polynomial : GaussianPolynomial} {ambient target : Box}
    {track : WindingOneTrack polynomial ambient} {input : FTA.Squarefree.Input polynomial}
    {originalRoot : CertifiedName track} {fitted : State.WindingOne.Basic.WindingOneState polynomial target}
    {targetRoot : CertifiedName (fittedTrack input fitted)}
    {count : Nat} {output : Exact.Basic.Output polynomial target count} {cache : Family output.tracks}
    (assigned : Assignment input originalRoot fitted targetRoot output cache) (index : Fin output.tracks.length)
    (source : NamedEquivalent (cache.get index).value.name originalRoot.value.name) :
    assigned.selected.selection.owner = index := by
  by_cases same : index = assigned.selected.selection.owner
  · exact same.symm
  · have separation := Box.separationCertificate (output.tracks_get_separated index _ same)
    exact False.elim ((cache.get index).not_equivalent_of_separation
      (cache.get assigned.selected.selection.owner) separation (source.trans assigned.original_equivalent))

end Purelib.Riemann.RootContinuation.CoherentRoot.Reambient
