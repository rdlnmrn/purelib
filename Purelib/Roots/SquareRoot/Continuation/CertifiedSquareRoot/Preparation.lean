module

public import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.Track.Approximation.Process.Apart
import Purelib.Roots.Coherent.CoherentRoot.Comparison
public import Purelib.Roots.Track.Approximation.Coherence
import Purelib.Polynomial.Power.Gaussian.Squarefree
public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Tail
import Purelib.Data.Gaussian.Field

open Purelib.Roots.Coherent

/-! Whole-ball denominator preparation on the original winding sheet of a square root. -/

public section
namespace Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Polynomial.Power.Gaussian (rootPolynomial rootPolynomial_degree rootPolynomial_eval)
open Purelib.Roots.SquareRoot.Continuation.SquareRootDegree

open Purelib.Roots

/-- Squarefreeness and degree of the nonzero radicand's quadratic winding problem. -/
def windingInput {parameter : Gaussian} (nonzero : parameter ≠ 0) :
    FTA.Squarefree.Input (rootPolynomial parameter degreeTwo) :=
  ⟨Purelib.Polynomial.Power.Gaussian.Squarefree.squarefree nonzero degreeTwo,
    (rootPolynomial_degree parameter degreeTwo).symm ▸ degreeTwo_atLeastTwo⟩

/-- Compare the original winding-box channel to the residual-indexed samples of the same sheet. -/
def windingName_equivalent {parameter : Gaussian} {ambient : Box}
    (track : WindingOneTrack (rootPolynomial parameter degreeTwo) ambient)
    (input : FTA.Squarefree.Input (rootPolynomial parameter degreeTwo)) :
    NamedEquivalent (Track.Approximation.Process.refiningName track input).name (rawRoot track).name :=
  let root := CoherentRoot.certifiedName track ((by decide : 0 < 2).trans_le input.degreeAtLeastTwo)
  (root.refiningName_equivalent input).trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      ((CoherentRoot.approximation track).tail_equivalent (baseIndex track)))

/-- Prepare the selected square root directly from its finite winding boxes.

The prepared denominator follows the original winding sheet. The comparison to the square-root
channel accounts for its existing sample indexing without shifting the prepared process. -/
def prepareTrack {parameter : Gaussian} {ambient : Box} (nonzero : parameter ≠ 0)
    (track : WindingOneTrack (rootPolynomial parameter degreeTwo) ambient) :
    Division.Prepared (rawRoot track) := by
  let input := windingInput nonzero
  have nonroot : (rootPolynomial parameter degreeTwo).eval 0 ≠ 0 := by
    rw [rootPolynomial_eval, degreeTwo_value, show (0 : Gaussian) ^ 2 = 0 by decide, Basic.zero_sub]
    exact Field.neg_ne_zero_direct nonzero
  let channel := Track.Approximation.Process.refiningName track input
  let prepared := Track.Approximation.Process.prepareNonroot track input channel.name.state nonroot
  exact prepared.transport (windingName_equivalent track input)

end Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
