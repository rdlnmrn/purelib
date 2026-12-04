module

public import Purelib.Riemann.RootContinuation.SquareRootProvenance
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Process.Sampling.Geometric
import Purelib.Approximation.Rational.Request.Common
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Finite index readbacks of the prepared square-root channel -/

namespace Purelib.Riemann.RootContinuation.SquareRootProvenance

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division (Prepared)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Sampling
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Rational.Request
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Riemann.Branches

/-- Read the original sampled channel's index from the prepared apart state. -/
public def preparedSquareIndex {channel : CoherentNamed} {parameter : Canonical}
    (square : SquareIdentity channel parameter) (nonzero : parameter ≠ 0)
    (state : (prepared_of_square square nonzero).denominator.name.process.State) : Nat :=
  state.source.source

/-- The witness of an attained apart state reads the original channel at that state's retained index. -/
public theorem preparedSquare_witness_index {channel : CoherentNamed} {parameter : Canonical}
    (square : SquareIdentity channel parameter) (nonzero : parameter ≠ 0)
    (state : (prepared_of_square square nonzero).denominator.name.process.State) :
    ((prepared_of_square square nonzero).denominator.name.process.witness state).val =
      witnessAt channel.name.process channel.name.state (preparedSquareIndex square nonzero state) := (rfl)

/-- The last original request attains the sampled square-root channel's exact terminal index.

The regular channel's sampled radius has scale four. Each apart
refinement retains the same positive square-residual floor, so its
combined requests are decreasing at that fixed scale.
-/
public theorem preparedSquare_stateAt_index {channel : CoherentNamed} {parameter : Canonical}
    (square : SquareIdentity channel parameter) (nonzero : parameter ≠ 0)
    (start : (prepared_of_square square nonzero).denominator.name.process.State) (index : Nat) :
    let process := (prepared_of_square square nonzero).denominator.name.process
    preparedSquareIndex square nonzero (stateAt process start index) =
      preparedSquareIndex square nonzero
        (process.refine start (refinementTarget index) (refinementTarget_pos index)) := by
  let process := (prepared_of_square square nonzero).denominator.name.process
  let floor := SquareRootSheets.sampleNormLower parameter / 12
  let request index := Common.commonTarget (refinementTarget index) floor
  have floorPositive : 0 < floor :=
    Fraction.Order.Field.div_pos_direct
      (SquareRootSheets.sampleLower_positive nonzero) (by decide +kernel)
  change preparedSquareIndex square nonzero (stateAt process start index) =
    Search.firstQuarterBelow 4 (preparedSquareIndex square nonzero start) (request index)
  exact stateAt_index process (preparedSquareIndex square nonzero) 4 (by decide +kernel) request
    (fun i => Common.commonTarget_pos (refinementTarget_pos i) floorPositive)
    (fun i => Common.commonTarget_mono_left (refinementTarget_pos (i + 1)) floorPositive
      (refinementTarget_succ_le i))
    (fun _ _ => rfl) start index

/-- Read an original prepared square-root witness from one refinement and the attained source clock.

The supplied prepared cache and its original start are used literally.
The source reader must return the exact indexed witness of the same
original channel. The resulting value is the whole original witness.
-/
public def readPreparedSquareWitness {channel : CoherentNamed} {parameter : Canonical}
    (square : SquareIdentity channel parameter) (nonzero : parameter ≠ 0)
    (cached : Prepared channel) (owner : cached = prepared_of_square square nonzero)
    (readSource : (index : Nat) → {value : Canonical //
      value = witnessAt channel.name.process channel.name.state index})
    (index : Nat) :
    let name := cached.denominator.name
    {value : Canonical // value = witnessAt name.process name.state index} := by
  let name := cached.denominator.name
  let final := name.process.refine name.state (refinementTarget index) (refinementTarget_pos index)
  let nameEq := congrArg (fun prepared : Prepared channel => prepared.denominator.name) owner
  let finalOriginal := castState (congrArg (fun original => original.process) nameEq) final
  let attained := preparedSquareIndex square nonzero finalOriginal
  let reading := readSource attained
  refine ⟨reading.val, reading.property.trans ?_⟩
  cases owner
  have readback := preparedSquare_witness_index square nonzero
    (stateAt (prepared_of_square square nonzero).denominator.name.process
      (prepared_of_square square nonzero).denominator.name.state index)
  rw [preparedSquare_stateAt_index] at readback
  exact readback.symm

end Purelib.Riemann.RootContinuation.SquareRootProvenance
