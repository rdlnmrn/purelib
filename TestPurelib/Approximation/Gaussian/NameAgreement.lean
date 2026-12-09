module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Approximation.Gaussian.Sequence.SamplePrefix
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction

/-! # Original-channel equality request runtime check helper -/

namespace TestPurelib.Approximation.Gaussian.NameAgreement

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)

/-- Pay an actual original-channel equality request at independently supplied stage floors.

Optional finite observations retain both original names and exact sampling
indices. The saved comparison is the original complete request, and absent
observations preserve direct sampling of both original channels.
-/
public def checkAgreement {first second : Name.Basic.Named}
    (equivalent : Equivalence.NamedEquivalent first second)
    (leftStart rightStart : Nat) (target : {value : Rational // 0 < value} := ⟨1, by decide⟩)
    (leftSamples : Option (Sequence.SamplePrefix (Name.Sampling.approximation first)) := none)
    (rightSamples : Option (Sequence.SamplePrefix (Name.Sampling.approximation second)) := none)
    (prepared : {request : Equivalence.Comparison
      (Name.Sampling.approximation first) (Name.Sampling.approximation second) leftStart rightStart target.val //
        request = equivalent.compare leftStart rightStart target.val target.property} :=
      ⟨equivalent.compare leftStart rightStart target.val target.property, rfl⟩) : IO Unit := do
  let request := prepared.val
  let left := Name.Sampling.approximation first
  let right := Name.Sampling.approximation second
  let leftValue := match leftSamples with
    | none => left.sample request.leftIndex
    | some retained => retained.sample request.leftIndex
  let rightValue := match rightSamples with
    | none => right.sample request.rightIndex
    | some retained => retained.sample request.rightIndex
  unless request.leftIndex ≥ leftStart ∧ request.rightIndex ≥ rightStart ∧
      normSq (leftValue - rightValue) < target.val do
    throw (IO.userError "the actual higher-admission equality did not pay its original-channel request")

end TestPurelib.Approximation.Gaussian.NameAgreement
