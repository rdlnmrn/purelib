module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
public import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Product
import Purelib.Approximation.Gaussian.Sequence.Process
import Purelib.Approximation.Rational.Geometric.Search.Order
import Purelib.Approximation.Rational.Request.Common

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Terminal indexed refinement of the retained scaled root -/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence (exact)
open Purelib.Approximation.Gaussian.Sequence.Arithmetic.Product
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat.Fraction (Rational)

/-- Read the literal sample index carried by a state of the original prepared scaled root. -/
public def preparedScaleIndex (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name)
    (state : (prepareScaled factor nonzero source apart).denominator.name.process.State) : Nat :=
  (show Process.Apart.Preparation.ApartState
    (sampledProductApproximation (exact factor).name source.name).toProcess
    (scaledPossibleApart factor nonzero source apart) from state).source

/-- The retained starting index is the original apartness request on the original product sequence. -/
public theorem preparedScaleIndex_start (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name) :
    preparedScaleIndex factor nonzero source apart (prepareScaled factor nonzero source apart).denominator.name.state =
      Search.firstQuarterBelow (sampledProductErrorScale (exact factor).name source.name) 0
        ((scaledPossibleApart factor nonzero source apart).lowerSq / 12) := (rfl)

/-- The selected sample of the prepared scale reads both original witnesses at that same index. -/
public theorem prepareScaled_witness_index (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name)
    (state : (prepareScaled factor nonzero source apart).denominator.name.process.State) :
    let index := preparedScaleIndex factor nonzero source apart state
    ((prepareScaled factor nonzero source apart).denominator.name.process.witness state).val =
      Process.Sampling.witnessAt (exact factor).name.process (exact factor).name.state index *
        Process.Sampling.witnessAt source.name.process source.name.state index := (rfl)

/-- The whole prepared-scale state is determined by its original index and erased separation evidence. -/
private theorem preparedScaleState_eq (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name)
    {left right : (prepareScaled factor nonzero source apart).denominator.name.process.State}
    (same : preparedScaleIndex factor nonzero source apart left =
      preparedScaleIndex factor nonzero source apart right) : left = right := by
  change Process.Apart.Preparation.ApartState
    (sampledProductApproximation (exact factor).name source.name).toProcess
    (scaledPossibleApart factor nonzero source apart) at left right
  cases left with
  | mk first firstApart =>
    cases right with
    | mk last lastApart =>
      change first = last at same
      cases same
      rfl

/-- The original refinement at the terminal sampling request gives the whole original scaled-root state.

The fixed product radius and apartness floor make the successive native
requests decreasing. Least-stage composition preserves the original
selected index and all separation evidence at the requested sample. -/
public theorem prepareScaled_stateAt (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name)
    (start : (prepareScaled factor nonzero source apart).denominator.name.process.State) (index : Nat) :
    let process := (prepareScaled factor nonzero source apart).denominator.name.process
    Process.Sampling.stateAt process start index =
      process.refine start (Process.Sampling.refinementTarget index)
        (Process.Sampling.refinementTarget_pos index) := by
  let process := (prepareScaled factor nonzero source apart).denominator.name.process
  change Process.Sampling.stateAt process start index =
    process.refine start (Process.Sampling.refinementTarget index)
      (Process.Sampling.refinementTarget_pos index)
  induction index with
  | zero => exact Process.Sampling.stateAt_zero process start
  | succ index previous =>
    rw [Process.Sampling.stateAt_succ, previous]
    apply preparedScaleState_eq factor nonzero source apart
    let scale := sampledProductErrorScale (exact factor).name source.name
    let floor := (scaledPossibleApart factor nonzero source apart).lowerSq / 12
    let now := Process.Sampling.refinementTarget (index + 1)
    let before := Process.Sampling.refinementTarget index
    let initial := preparedScaleIndex factor nonzero source apart start
    change Search.firstQuarterBelow scale
      (Search.firstQuarterBelow scale initial (Common.commonTarget before floor)) (Common.commonTarget now floor) =
        Search.firstQuarterBelow scale initial (Common.commonTarget now floor)
    have floorPositive := (scaledPossibleApart factor nonzero source apart).twelfth_pos
    have nowPositive := Process.Sampling.refinementTarget_pos (index + 1)
    have smaller : now ≤ before :=
      quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 1) (Nat.le_succ index)
    exact Search.firstQuarterBelow_continue scale (sampledProductErrorScale_nonneg _ _) initial
      (Common.commonTarget_pos nowPositive floorPositive)
      (Common.commonTarget_mono_left nowPositive floorPositive smaller)

/-- The same scaled-root witness reads the original callback at the single terminal refinement. -/
public theorem prepareScaled_witnessAt (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name)
    (start : (prepareScaled factor nonzero source apart).denominator.name.process.State) (index : Nat) :
    let process := (prepareScaled factor nonzero source apart).denominator.name.process
    Process.Sampling.witnessAt process start index =
      (process.witness (process.refine start (Process.Sampling.refinementTarget index)
        (Process.Sampling.refinementTarget_pos index))).val :=
  congrArg
    (fun state => ((prepareScaled factor nonzero source apart).denominator.name.process.witness state).val)
    (prepareScaled_stateAt factor nonzero source apart start index)

/-- The original built scaled denominator's sample uses its own retained start and terminal refinement. -/
public theorem ScaledRoot.build_witnessAt {parameter : Gaussian}
    (source : CertifiedSquareRoot.Certificate parameter) (factor : Gaussian) (nonzero : factor ≠ 0)
    (radicand : HyperellipticReciprocal.GaussianPolynomial) (point : Gaussian)
    (identity : factor * factor * parameter = radicand.eval point) (index : Nat) :
    let name := (build source factor nonzero radicand point identity).prepared.denominator.name
    Process.Sampling.witnessAt name.process name.state index =
      (name.process.witness (name.process.refine name.state (Process.Sampling.refinementTarget index)
        (Process.Sampling.refinementTarget_pos index))).val :=
  prepareScaled_witnessAt factor nonzero source.value source.apart _ index

/-- Read the retained scale at its attained product state using an exact indexed source reader.

The supplied scale and state are consumed directly. The source reader
identifies its result with the same original indexed source witness.
-/
public def preparedScaleWitnessWith (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name) (prepared : Prepared (scaled factor source))
    (owner : prepared = prepareScaled factor nonzero source apart)
    (readSource : (index : Nat) → {value : Gaussian //
      value = Process.Sampling.witnessAt source.name.process source.name.state index})
    (state : prepared.denominator.name.process.State) :
    {value : Gaussian // value = (prepared.denominator.name.process.witness state).val} := by
  let processEq := congrArg (fun scale : Prepared (scaled factor source) => scale.denominator.name.process) owner
  let original := Process.Sampling.castState processEq state
  let index := preparedScaleIndex factor nonzero source apart original
  let reading := readSource index
  refine ⟨factor * reading.val, ?_⟩
  have callback :
      ((prepareScaled factor nonzero source apart).denominator.name.process.witness original).val =
        (prepared.denominator.name.process.witness state).val := by
    have transport {first last : Process} (same : first = last) (start : first.State) :
        (last.witness (Process.Sampling.castState same start)).val = (first.witness start).val := by
      cases same
      rfl
    exact transport processEq state
  have sample := prepareScaled_witness_index factor nonzero source apart original
  change ((prepareScaled factor nonzero source apart).denominator.name.process.witness original).val =
    (Process.Sampling.witnessAt (exact factor).name.process (exact factor).name.state index) *
      Process.Sampling.witnessAt source.name.process source.name.state index at sample
  have left : Process.Sampling.witnessAt (exact factor).name.process (exact factor).name.state index = factor := rfl
  rw [left, ← reading.property] at sample
  exact sample.symm.trans callback

/-- Read the retained scale with its original terminal source witness at the actual selected product index.

The supplied scale and state are consumed directly. The terminal source law
identifies the shortcut with the same original indexed source witness. -/
public def preparedScaleWitness (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name) (prepared : Prepared (scaled factor source))
    (owner : prepared = prepareScaled factor nonzero source apart)
    (terminal : ∀ index : Nat,
      Process.Sampling.witnessAt source.name.process source.name.state index =
        (source.name.process.witness (source.name.process.refine source.name.state
          (Process.Sampling.refinementTarget index) (Process.Sampling.refinementTarget_pos index))).val)
    (state : prepared.denominator.name.process.State) :
    {value : Gaussian // value = (prepared.denominator.name.process.witness state).val} :=
  preparedScaleWitnessWith factor nonzero source apart prepared owner (fun index =>
    ⟨(source.name.process.witness (source.name.process.refine source.name.state
      (Process.Sampling.refinementTarget index) (Process.Sampling.refinementTarget_pos index))).val,
      (terminal index).symm⟩) state

/-- Read the original scaled name at its terminal attained state.

The original stored start supplies one refinement. The same attained
product state selects the original source index before the exact scale
factor is applied.
-/
public def readPreparedScaleWitness (factor : Gaussian) (nonzero : factor ≠ 0)
    (source : CoherentNamed) (apart : Apart source.name) (prepared : Prepared (scaled factor source))
    (owner : prepared = prepareScaled factor nonzero source apart)
    (readSource : (index : Nat) → {value : Gaussian //
      value = Process.Sampling.witnessAt source.name.process source.name.state index})
    (index : Nat) :
    let name := prepared.denominator.name
    {value : Gaussian // value = Process.Sampling.witnessAt name.process name.state index} := by
  let name := prepared.denominator.name
  let final := name.process.refine name.state (Process.Sampling.refinementTarget index)
    (Process.Sampling.refinementTarget_pos index)
  let reading := preparedScaleWitnessWith factor nonzero source apart prepared owner readSource final
  refine ⟨reading.val, reading.property.trans ?_⟩
  cases owner
  exact (prepareScaled_witnessAt factor nonzero source apart _ index).symm

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
