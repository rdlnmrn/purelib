module

public import Purelib.RootIsolation.Multiplicity.Observation.CCL.Admission
public import Purelib.Riemann.RootContinuation.CoherentRoot.Linear
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation

/-!
# Identifying a linear root at an exact retained observation

An independent certified track of the same linear factor agrees with the
observation's actual exact root. The original observation and its attachment
remain unchanged.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- A certified root of the same linear factor agrees with the exact original observation admission.

The factor's computed linear data identifies its unique exact zero with the
observation's displayed point. The original track supplies the operational
comparison, and the original observation attachment and unit index are kept.
-/
def linear {source opposite : CoefficientPolynomial}
    (input : PositiveSideInput source opposite) (context : Context.Basic.PositiveContext input.entries)
    (observed : Dense.Gaussian.Roots.Certificate.ExactRoot context.focus.part.polynomial)
    (degree : context.focus.part.polynomial.natDegree = 1)
    (oppositeAtRoot : opposite.eval observed.point ≠ 0)
    (data : Basic.ObservationCCL (.exact observed degree oppositeAtRoot))
    {ambient : CoherentRoot.Box}
    {track : Track.Basic.WindingOneTrack context.focus.part.polynomial ambient}
    (root : CoherentRoot.CertifiedName track) :
    NamedEquivalent root.value.name
      (Admission.ofObservation (.exact observed degree oppositeAtRoot) data ()).channel.name := by
  let linearData := Dense.Gaussian.Roots.Linear.rootData degree
  have pointEq : observed.point = linearData.point := linearData.point_eq_of_root observed.point observed.root
  have agreement := root.linear_equivalent linearData
  rewrite [← pointEq] at agreement
  change NamedEquivalent root.value.name
    (Coherence.exact observed.point).name
  exact agreement

end Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence

end
