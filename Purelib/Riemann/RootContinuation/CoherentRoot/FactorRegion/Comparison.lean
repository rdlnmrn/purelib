module

public import Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion
import Purelib.Geometry.Rational.Box.Refinement

/-!
# Comparing roots through a retained factor region

A shared initial box gives the nesting needed to compare the supplied root
programs without rebuilding either protected region or root owner.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion

open Purelib
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian

/-- A protected factor state refines the original factor track's initial box. -/
private theorem currentRefinesInitial {source factor cofactor : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack factor ambient} {root : CertifiedName track} {start : Nat}
    (certificate : FactorRegion root source cofactor start) :
    certificate.current.box.Refines track.initial.box := by
  rewrite [certificate.current_eq, root.stateAt_eq]
  exact state_refines_of_le track (Nat.zero_le certificate.index)

/-- Compare a source root with the saved factor root when their original initial boxes agree.

The supplied protected region and both root caches are unchanged. The scalar
box equality supplies the existing directed nesting certificate.
-/
public def compare_of_eq_same_initial {source originalSource factor cofactor : GaussianPolynomial}
    {sourceAmbient factorAmbient : Box}
    {sourceTrack : WindingOneTrack originalSource sourceAmbient}
    {factorTrack : WindingOneTrack factor factorAmbient} {factorRoot : CertifiedName factorTrack} {start : Nat}
    (certificate : FactorRegion factorRoot source cofactor start) (same : source = originalSource)
    (input : FTA.Squarefree.Input originalSource) (sourceRoot : CertifiedName sourceTrack)
    (sameBox : factorTrack.initial.box = sourceTrack.initial.box) :
    Equivalence.Equivalent sourceRoot.approximation factorRoot.approximation := by
  have nested : certificate.current.box.Refines sourceTrack.initial.box :=
    Eq.mp (congrArg (fun box => certificate.current.box.Refines box) sameBox)
      (currentRefinesInitial certificate)
  exact certificate.compare_of_eq same input sourceRoot (.inl ⟨nested⟩)

end Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion
