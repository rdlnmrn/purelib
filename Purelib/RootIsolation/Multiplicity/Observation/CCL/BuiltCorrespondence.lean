module

public import Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence
public import Purelib.RootIsolation.FTA.Squarefree.Build.Support
public import Purelib.RootIsolation.Multiplicity.Family.Build

/-!
# Original-constructor support for higher observation correspondence

The standard positive-side builder stores the same coefficient-derived
large-square isolation and canonical CCL attachment. Its support proof is
derived from that actual constructor, not supplied as a completeness premise.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation
open Purelib.RootIsolation.FTA.Squarefree.Build
open Purelib.Riemann.RootContinuation

/-- The standard family stores its exact higher observation at the original bounded context. -/
theorem builtFamily_higher {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite) (factor : Fin input.contexts.length)
    (degree : 2 ≤ (input.contexts.get factor).focus.part.polynomial.natDegree)
    (request : Option Rational := none) :
    (input.buildFamily request).observationAt factor =
      .higher (BoxFTA.prove
        ⟨(input.contexts.get factor).focus.part.squarefree, degree⟩ request) degree :=
  (input.buildFamily_observationAt factor request).trans
    (input.observe_higher (input.contexts.get factor) degree request)

/-- The canonical higher observation attachment retains its actual built box result. -/
theorem builtAttachment_boxes {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite) (context : Context.Basic.PositiveContext input.entries)
    (degree : 2 ≤ context.focus.part.polynomial.natDegree) (request : Option Rational := none) :
    (Basic.observationCCL (.higher
      (BoxFTA.prove ⟨context.focus.part.squarefree, degree⟩ request) degree)).boxes =
        BoxFTA.prove ⟨context.focus.part.squarefree, degree⟩ request := (rfl)

/-- Match a same-factor independent root to the standard built higher observation.

The actual builder's support is its original large square. Its same-factor
track carries ambient refinement, so the existing ownership selection computes
the matching original degree index without an extra support premise.
-/
def builtHigher {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite) (context : Context.Basic.PositiveContext input.entries)
    (degree : 2 ≤ context.focus.part.polynomial.natDegree) (request : Option Rational)
    {track : Track.Basic.WindingOneTrack context.focus.part.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox context.focus.part.polynomial)}
    (root : CoherentRoot.CertifiedName track) :
    HigherMatch input context (BoxFTA.prove ⟨context.focus.part.squarefree, degree⟩ request)
      degree (Basic.observationCCL (.higher
        (BoxFTA.prove ⟨context.focus.part.squarefree, degree⟩ request) degree)) root := by
  let squarefree : FTA.Squarefree.Input context.focus.part.polynomial :=
    ⟨context.focus.part.squarefree, degree⟩
  have supported : track.initial.box.Refines
      (Basic.observationCCL
        (.higher (BoxFTA.prove squarefree request) degree)).boxes.isolation.support := by
    change track.initial.box.Refines (BoxFTA.prove squarefree request).isolation.support
    exact BoxFTA.prove_supported squarefree request track
  exact higher input context (BoxFTA.prove squarefree request) degree
    (Basic.observationCCL (.higher (BoxFTA.prove squarefree request) degree)) root supported

end Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence

end
