module

public import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence.Generated
import Purelib.Approximation.Gaussian.Name.Coherent.Apart
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.SquareRootReconditioning

/-! # Comparison of independently retained root names

The supplied name relation is carried to the two original approximation
programs through their actual apartifications and sampler readbacks.
-/

public section

namespace Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence

open Purelib.Approximation.Gaussian
open Purelib.Riemann.RootContinuation

/-- Recover the two original approximations from an operational relation between their separately prepared root names.

Both original radicands, tracks and nonzero witnesses remain independent.
Their exact raw names and actual apartifications are retained in the
comparison chain; no parameter equality or common signed box is used.
-/
@[expose] def approximationEquivalent_of_rootNames
    {firstParameter secondParameter : Gaussian}
    (firstNonzero : firstParameter ≠ 0) (secondNonzero : secondParameter ≠ 0)
    {firstAmbient secondAmbient : Box}
    (first : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial firstParameter) firstAmbient)
    (second : WindingOneTrack
      (SquareRootReconditioning.rootPolynomial secondParameter) secondAmbient)
    (equivalent : NamedEquivalent
      (CertifiedSquareRoot.root firstNonzero first).name
      (CertifiedSquareRoot.root secondNonzero second).name) :
    Equivalence.Equivalent
      (CertifiedSquareRoot.approximation first)
      (CertifiedSquareRoot.approximation second) := by
  let firstApprox := CertifiedSquareRoot.approximation first
  let secondApprox := CertifiedSquareRoot.approximation second
  let firstRaw := CertifiedSquareRoot.rawRoot first
  let secondRaw := CertifiedSquareRoot.rawRoot second
  have firstRawToRoot : NamedEquivalent firstRaw.name
      (CertifiedSquareRoot.root firstNonzero first).name :=
    Name.Coherent.CoherentNamed.apartifyEquivalent firstRaw
      (CertifiedSquareRoot.possibleApart firstNonzero first)
  have secondRawToRoot : NamedEquivalent secondRaw.name
      (CertifiedSquareRoot.root secondNonzero second).name :=
    Name.Coherent.CoherentNamed.apartifyEquivalent secondRaw
      (CertifiedSquareRoot.possibleApart secondNonzero second)
  have rawEquivalent : NamedEquivalent firstRaw.name secondRaw.name :=
    Equivalence.NamedEquivalent.trans firstRawToRoot
      (Equivalence.NamedEquivalent.trans equivalent
        secondRawToRoot.symm)
  exact Sequence.Name.Equivalence.toApproximation
    (left := firstApprox) (right := secondApprox) rawEquivalent

end Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence

end
