module

public import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot.Sampling.Clearance
public import Purelib.Approximation.Gaussian.Name.Coherent.Transport
import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Data.Rat (AccuracyRequest)
/-! # Equal-parameter transport of retained root certificates and observations

Exact radicand equality reindexes the complete original certificate and
its paid observation. The coherent value, actual observation, witness and
selected sampling indices remain the original ones. Paired clearance is
transported with those same observations; no certificate, process state or
comparison is reconstructed.
-/

public section

namespace Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot

open Purelib
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)

namespace Certificate

/-- Reindex the complete original certificate along exact equality of its radicand parameter.

The coherent value and its apartness are forwarded literally. Only the
original square comparison's target is transported through the equality;
no root process, state, observation or comparison is recomputed.
-/
@[expose] def castParameter {first last : Canonical} (equal : first = last)
    (root : Certificate first) : Certificate last where
  value := root.value
  apart := root.apart
  square := Equivalence.NamedEquivalent.transport rfl (congrArg Name.Basic.Named.exact equal) root.square

/-- Parameter reindexing agrees with equality transport of the whole original certificate. -/
theorem castParameter_eq {first last : Canonical} (equal : first = last) (root : Certificate first) :
    root.castParameter equal = Eq.mp (congrArg Certificate equal) root := by
  cases equal
  rfl

/-- Parameter reindexing retains the identical complete original coherent value cache. -/
theorem castParameter_value {first last : Canonical} (equal : first = last) (root : Certificate first) :
    (root.castParameter equal).value = root.value := by
  cases equal
  rfl

end Certificate

namespace Sampling

namespace ResidualObservation

/-- Reindex the same paid observation together with its complete original root certificate. -/
@[expose] def castParameter {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    ResidualObservation (root.castParameter equal) accuracy := by
  cases equal
  exact sample

/-- The parameter cast retains the complete actual original observation cache. -/
theorem castParameter_observation {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    (sample.castParameter equal).observation = sample.observation := by
  cases equal
  rfl

/-- The parameter cast preserves the same actual process state under the original complete value equality. -/
theorem castParameter_state {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    Name.Coherent.CoherentNamed.castState (root.castParameter_value equal)
      (sample.castParameter equal).state = sample.state := by
  cases equal
  rfl

/-- The same retained witness is read after reindexing the original root parameter. -/
theorem castParameter_reading {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    (sample.castParameter equal).reading = sample.reading := by
  cases equal
  rfl

/-- Reindexing retains the identical selected original left sampling index. -/
theorem castParameter_leftIndex {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    (sample.castParameter equal).comparison.leftIndex = sample.comparison.leftIndex := by
  cases equal
  rfl

/-- Reindexing retains the original minimum sampling index that pays the residual spread. -/
theorem castParameter_minimumIndex {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    (sample.castParameter equal).minimumIndex = sample.minimumIndex := by
  cases equal
  rfl

/-- Reindexing retains the identical selected original right comparison index. -/
theorem castParameter_rightIndex {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy) :
    (sample.castParameter equal).comparison.rightIndex = sample.comparison.rightIndex := by
  cases equal
  rfl

/-- Exact retained parameter transport preserves both original selected comparison indices.

The supplied residual observation remains indexed by the same complete cast
certificate and accuracy. Its equality to the original parameter cast retains
that whole sample; the two scalar indices are read from those same caches.
-/
theorem castParameter_indices {first last : Canonical} {root : Certificate first} {accuracy : AccuracyRequest}
    (equal : first = last) (sample : ResidualObservation root accuracy)
    (retained : ResidualObservation (root.castParameter equal) accuracy)
    (same : retained = sample.castParameter equal) :
    (retained.comparison.leftIndex, retained.comparison.rightIndex) =
      (sample.comparison.leftIndex, sample.comparison.rightIndex) := by
  have left := (congrArg
    (fun value : ResidualObservation (root.castParameter equal) accuracy => value.comparison.leftIndex)
    same).trans (sample.castParameter_leftIndex equal)
  have right := (congrArg
    (fun value : ResidualObservation (root.castParameter equal) accuracy => value.comparison.rightIndex)
    same).trans (sample.castParameter_rightIndex equal)
  exact Prod.ext left right

/-- Exact transport of the complete retained observation preserves its selected left index.

The retained certificate and accuracy request keep their original identities
through the supplied equalities. Heterogeneous equality identifies the whole
same observation before these dependent indices are transported; no comparison,
state or reading is reconstructed.
-/
theorem castParameter_leftIndex_of_heq {first last : Canonical} {root : Certificate first}
    {accuracy : AccuracyRequest} (equal : first = last) (sample : ResidualObservation root accuracy)
    {retainedRoot : Certificate last} {retainedAccuracy : AccuracyRequest}
    (root_eq : retainedRoot = root.castParameter equal) (accuracy_eq : retainedAccuracy = accuracy)
    (retained : ResidualObservation retainedRoot retainedAccuracy)
    (same : HEq retained (sample.castParameter equal)) :
    retained.comparison.leftIndex = sample.comparison.leftIndex := by
  cases root_eq
  cases accuracy_eq
  have indices := castParameter_indices equal sample retained (eq_of_heq same)
  exact congrArg (fun values : Nat × Nat => values.1) indices

/-- Exact transport of the complete retained observation preserves its selected right index.

The right comparison index is read from the same whole observation under its
actual retained certificate and request. The equalities identify those dependent
indices without replacing the cached comparison or its selected state.
-/
theorem castParameter_rightIndex_of_heq {first last : Canonical} {root : Certificate first}
    {accuracy : AccuracyRequest} (equal : first = last) (sample : ResidualObservation root accuracy)
    {retainedRoot : Certificate last} {retainedAccuracy : AccuracyRequest}
    (root_eq : retainedRoot = root.castParameter equal) (accuracy_eq : retainedAccuracy = accuracy)
    (retained : ResidualObservation retainedRoot retainedAccuracy)
    (same : HEq retained (sample.castParameter equal)) :
    retained.comparison.rightIndex = sample.comparison.rightIndex := by
  cases root_eq
  cases accuracy_eq
  have indices := castParameter_indices equal sample retained (eq_of_heq same)
  exact congrArg (fun values : Nat × Nat => values.2) indices

end ResidualObservation

namespace Clearance

/-- Reindex the complete paired clearance with the same two original observations and radicand equalities. -/
@[expose] def castParameters {firstParameter firstTarget lastParameter lastTarget : Canonical}
    {firstRoot : Certificate firstParameter} {lastRoot : Certificate lastParameter}
    {firstAccuracy lastAccuracy : AccuracyRequest}
    {first : ResidualObservation firstRoot firstAccuracy} {last : ResidualObservation lastRoot lastAccuracy}
    (firstEqual : firstParameter = firstTarget) (lastEqual : lastParameter = lastTarget)
    (clearance : Clearance first last) : Clearance (first.castParameter firstEqual) (last.castParameter lastEqual) := by
  cases firstEqual
  cases lastEqual
  exact clearance

/-- The paired parameter cast retains the original quantitative source margin. -/
theorem castParameters_sourceFloor {firstParameter firstTarget lastParameter lastTarget : Canonical}
    {firstRoot : Certificate firstParameter} {lastRoot : Certificate lastParameter}
    {firstAccuracy lastAccuracy : AccuracyRequest}
    {first : ResidualObservation firstRoot firstAccuracy} {last : ResidualObservation lastRoot lastAccuracy}
    (firstEqual : firstParameter = firstTarget) (lastEqual : lastParameter = lastTarget)
    (clearance : Clearance first last) :
    (clearance.castParameters firstEqual lastEqual).sourceFloor = clearance.sourceFloor := by
  cases firstEqual
  cases lastEqual
  rfl

/-- The same paired parameter cast retains the distinct original target margin. -/
theorem castParameters_targetFloor {firstParameter firstTarget lastParameter lastTarget : Canonical}
    {firstRoot : Certificate firstParameter} {lastRoot : Certificate lastParameter}
    {firstAccuracy lastAccuracy : AccuracyRequest}
    {first : ResidualObservation firstRoot firstAccuracy} {last : ResidualObservation lastRoot lastAccuracy}
    (firstEqual : firstParameter = firstTarget) (lastEqual : lastParameter = lastTarget)
    (clearance : Clearance first last) :
    (clearance.castParameters firstEqual lastEqual).targetFloor = clearance.targetFloor := by
  cases firstEqual
  cases lastEqual
  rfl

/-- The paired cast preserves the same actual-observation sum margin. -/
theorem castParameters_sumFloor {firstParameter firstTarget lastParameter lastTarget : Canonical}
    {firstRoot : Certificate firstParameter} {lastRoot : Certificate lastParameter}
    {firstAccuracy lastAccuracy : AccuracyRequest}
    {first : ResidualObservation firstRoot firstAccuracy} {last : ResidualObservation lastRoot lastAccuracy}
    (firstEqual : firstParameter = firstTarget) (lastEqual : lastParameter = lastTarget)
    (clearance : Clearance first last) :
    (clearance.castParameters firstEqual lastEqual).sumFloor = clearance.sumFloor := by
  cases firstEqual
  cases lastEqual
  rfl

end Clearance

end Sampling

end Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
