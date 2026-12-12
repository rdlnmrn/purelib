module

public import Purelib.Integration.InverseModel.InverseModelRootChannels
import Purelib.Approximation.Gaussian.Process.Sampling.Geometric
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Roots.SquareRoot.Continuation.SquareRootProvenance.Sampling

open Purelib.Roots.SquareRoot.Continuation

/-! # Terminal finite samples of the retained inverse-model root -/

namespace Purelib.Integration.InverseModel.InverseModelRootChannels.RootChannel

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Sampling
open Purelib.Approximation.Rational.Geometric
open Purelib.Integration.InverseModel.InverseModelRootSamples (RootSamples)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Polynomial Box Model)
open SquareRootChannelOwnership (parameter_nonzero)

variable {polynomial : Polynomial} {box : Box} {model : Model polynomial box} {point : Gaussian}
  {small : model.bound ≤ 1 / 256} {inside : box.Contains point}

/-- The raw model sequence reaches the same sample clock by one request from its original zero state. -/
private theorem sample_witness_index (samples : RootSamples model point) (index : Nat) :
    let name := (CoherentNamed.ofApproximation (samples.approximation small inside)).name
    witnessAt name.process name.state index =
      samples.sample (Search.firstQuarterBelow samples.radiusScale 0 (refinementTarget index)) := by
  let name := (CoherentNamed.ofApproximation (samples.approximation small inside)).name
  let clock (state : name.process.State) : Nat := state
  have selected := stateAt_index name.process clock samples.radiusScale samples.radiusScale_nonnegative
    refinementTarget refinementTarget_pos refinementTarget_succ_le (fun _ _ => rfl) name.state index
  exact congrArg samples.sample selected

/-- Read the original prepared model witness through its attained finite indices.

The first request uses the supplied preparation's original apart state and
the second reads the attained index of its original model sample bank.
The returned sample is the exact original Gaussian-rational witness.
-/
public def Preparation.readWitness (cached : Preparation model small point inside)
    (owner : cached = prepare model small point inside) (index : Nat) :
    let name := cached.certificate.value.name
    {value : Gaussian // value = witnessAt name.process name.state index} := by
  let samples := cached.samples
  let square := RootSamples.square samples small inside
  have nonzero : samples.parameter ≠ 0 :=
    fun zero => parameter_nonzero model point inside (samples.parameter_eq.symm.trans zero)
  have preparedEq : cached.prepared = SquareRootProvenance.prepared_of_square square nonzero := by
    cases owner
    rfl
  exact SquareRootProvenance.readPreparedSquareWitness square nonzero cached.prepared preparedEq
    (fun time => ⟨samples.sample (Search.firstQuarterBelow samples.radiusScale 0 (refinementTarget time)),
      (sample_witness_index (small := small) (inside := inside) samples time).symm⟩) index

end Purelib.Integration.InverseModel.InverseModelRootChannels.RootChannel
