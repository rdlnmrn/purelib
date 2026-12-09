module

public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
public import Purelib.Approximation.Gaussian.Sequence.Tail
public import Purelib.Approximation.Gaussian.Name.Coherent.Apart
public import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Data.Nat.Order
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Geometry.Rational.Box.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Dense.Gaussian.Derivative

/-!
# Division-safe derivatives at original winding-track coordinates

The original polynomial residual determines a finite sampling floor.
Local derivative separation gives candidate apartness on the same cached
samples; whole-ball preparation supplies a division-safe derivative name.
The root coordinate and its derivative evaluation share one retained cache.
-/

public section

namespace Purelib.RootIsolation.Track.Derivative

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Rational
open Purelib.Riemann.RootContinuation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}

/-- Compute the first original residual index below the retained derivative-separation threshold. -/
@[expose] def baseIndex (track : Basic.WindingOneTrack polynomial ambient)
    (separation : Separation.Basic.Certificate polynomial ambient) : Nat :=
  Geometric.Search.firstQuarterBelow (CoherentRoot.residualScale polynomial ambient track) 0 separation.threshold

/-- Evaluate the original derivative on the supplied root samples beyond the same retained residual floor. -/
@[expose] def approximation (track : Basic.WindingOneTrack polynomial ambient)
    (separation : Separation.Basic.Certificate polynomial ambient)
    (input : GeometricApproximation) : ApproximationData :=
  (Geometric.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) input).toApproximation.tail
    (baseIndex track separation)

/-- The same derivative approximation reads the supplied root sample at its original retained maximum index. -/
theorem approximation_sample (track : Basic.WindingOneTrack polynomial ambient)
    (separation : Separation.Basic.Certificate polynomial ambient)
    (input : GeometricApproximation) (index : Nat) :
    (approximation track separation input).sample index =
      (Dense.Gaussian.GCD.derivative polynomial).eval (input.sample (max (baseIndex track separation) index)) :=
  Geometric.polynomialEval_sample _ input _

/-- Local derivative separation gives a positive candidate bound on those same original tailed evaluations. -/
@[expose] def possibleApart (track : Basic.WindingOneTrack polynomial ambient)
    (degreePositive : 0 < polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial ambient)
    (input : GeometricApproximation)
    (samples : ∀ index, input.sample index = (CoherentRoot.approximation track).sample index) :
    Process.Apart.Possible.PossibleApart (approximation track separation input).toProcess where
  lowerSq := separation.margin
  positive := separation.margin_pos
  lower := by
    intro state value possible
    rcases possible with ⟨later, _order, rfl⟩
    rw [approximation_sample, samples]
    apply separation.lower
    · rw [CoherentRoot.approximation_sample]
      exact (CoherentRoot.state track _).refinesAmbient.contains (CoherentRoot.state track _).box.contains_anchor
    · have residual := CoherentRoot.sample_residual_le track degreePositive (max (baseIndex track separation) later)
      have floorSmall := Geometric.Search.firstQuarterBelow_accurate
        (CoherentRoot.residualScale polynomial ambient track)
        (CoherentRoot.residualScale_nonneg polynomial ambient track) 0 separation.threshold separation.threshold_pos
      exact (residual.trans_lt ((quarterRadius_antitone
        (CoherentRoot.residualScale_nonneg polynomial ambient track)
        ((Nat.Order.max_eq_natMax (baseIndex track separation) later).symm ▸
          Nat.Order.le_max_left (baseIndex track separation) later)).trans_lt floorSmall)).le

set_option genInjectivity false in
/-- A prepared division-safe derivative paired with its retained residual sampling floor.

The source track, local separation certificate and root name index the
computed floor, whole-ball apartness and operational agreement with actual
Horner derivative evaluation.
-/
structure PreparedDerivative (source : Basic.WindingOneTrack polynomial ambient)
    (separation : Separation.Basic.Certificate polynomial ambient) (value : CoherentNamed) where
  /-- The computed original residual floor retained for derivative sampling. -/
  floor : Nat
  /-- The retained sampling floor is the original source-track residual search result. -/
  floor_eq : floor = baseIndex source separation
  /-- The derivative name prepared from the same retained root samples. -/
  derivative : CoherentNamed
  /-- The actual prepared derivative process is safe for division. -/
  apart : Name.Basic.Named.Apart derivative.name
  /-- The prepared whole-ball floor retains one eighth of the original derivative margin. -/
  lowerSq_eq : apart.certificate.lowerSq = separation.margin / 8
  /-- Actual derivative evaluation at the retained root agrees with the prepared derivative. -/
  equation : NamedEquivalent (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) value).name
    derivative.name

constructive_injectivity PreparedDerivative

set_option genInjectivity false in
/-- Source, state-cache, root-name and geometric-input laws for `Coordinate`. -/
structure CoordinateLaws (track : Basic.WindingOneTrack polynomial ambient)
    (source : Basic.WindingOneTrack polynomial ambient)
    (states : List (CoherentRoot.StateCache.Entry source))
    (value : CoherentNamed) (input : GeometricApproximation) : Prop where
  /-- The retained source is exactly the original indexing track. -/
  source_eq : source = track
  /-- The state prefix is the same original canonical shared cache. -/
  states_eq : states = CoherentRoot.StateCache.ofTrack source
  /-- The coordinate is the exact original track name. -/
  value_eq : value = CoherentRoot.named track
  /-- The geometric samples are the original track's geometric view. -/
  input_eq : input = CoherentRoot.geometric track

set_option genInjectivity false in
/-- An original root coordinate with a prepared derivative from the same retained sampling cache.

The track and its local separation certificate remain indices. The root
name retains its original identity, and the prepared derivative has both
whole-ball apartness and operational agreement with actual Horner evaluation.
-/
structure Coordinate (track : Basic.WindingOneTrack polynomial ambient)
    (separation : Separation.Basic.Certificate polynomial ambient) where
  /-- The same original source track retained for subsequent finite requests. -/
  source : Basic.WindingOneTrack polynomial ambient
  /-- The shared original prefix used by both root samples and retained state queries. -/
  states : List (CoherentRoot.StateCache.Entry source)
  /-- The original cached root coordinate. -/
  value : CoherentNamed
  /-- The geometric root samples sharing that same original retained cache. -/
  input : GeometricApproximation
  /-- The retained root name agrees with that same geometric sampling process. -/
  value_equivalent_input : NamedEquivalent value.name input.toApproximation.toNamed
  /-- The prepared division-safe derivative and retained residual sampling floor. -/
  prepared : PreparedDerivative source separation value
  /-- Source, state-cache, root-name and geometric-input laws. -/
  laws : CoordinateLaws track source states value input

constructive_injectivity Coordinate

namespace Coordinate

/-- Construct the original root and its division-safe derivative with one shared retained approximation.

The root name and synchronized derivative fold consume the same cached
sample function. Residual search retains its original index floor, and
whole-ball preparation preserves the actual derivative's operational value.
-/
@[expose] def ofTrack (track : Basic.WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (separation : Separation.Basic.Certificate polynomial ambient) :
    Coordinate track separation :=
  let states := CoherentRoot.StateCache.ofTrack track
  let retained := CoherentRoot.StateCache.approximation track states
  let value := CoherentNamed.ofApproximation retained
  let input := CoherentRoot.geometricOfApproximation track retained rfl
  let evaluated := Geometric.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) input
  let floor := baseIndex track separation
  let tailed := evaluated.toApproximation.tail floor
  let raw := CoherentNamed.ofApproximation tailed
  let possible := possibleApart track degreePositive separation input (by intro index; rfl)
  let derivative := raw.apartify possible
  { source := track
    states := states
    value := value
    input := input
    value_equivalent_input := NamedEquivalent.refl value.name
    prepared :=
      { floor := floor
        floor_eq := rfl
        derivative := derivative
        apart := { certificate := Process.Apart.Preparation.apartifyApart possible }
        lowerSq_eq := rfl
        equation :=
          (Geometric.polynomialEval_equivalent _ value input (NamedEquivalent.refl value.name)).trans
            ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
              (evaluated.toApproximation.tail_equivalent floor)).trans
                (raw.apartifyEquivalent possible)) }
    laws :=
      { source_eq := rfl
        states_eq := rfl
        value_eq := rfl
        input_eq := rfl } }

variable {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Separation.Basic.Certificate polynomial ambient}

/-- The retained source is exactly the original indexing track. -/
theorem source_eq (coordinate : Coordinate track separation) : coordinate.source = track :=
  coordinate.laws.source_eq

/-- The state prefix is the same original canonical shared cache. -/
theorem states_eq (coordinate : Coordinate track separation) :
    coordinate.states = CoherentRoot.StateCache.ofTrack coordinate.source :=
  coordinate.laws.states_eq

/-- The coordinate is the exact original track name. -/
theorem value_eq (coordinate : Coordinate track separation) : coordinate.value = CoherentRoot.named track :=
  coordinate.laws.value_eq

/-- The geometric samples are the original track's geometric view. -/
theorem input_eq (coordinate : Coordinate track separation) : coordinate.input = CoherentRoot.geometric track :=
  coordinate.laws.input_eq

/-- Read the computed original residual floor retained for derivative sampling. -/
@[expose] def floor (coordinate : Coordinate track separation) : Nat :=
  coordinate.prepared.floor

/-- The retained sampling floor is the original source-track residual search result. -/
theorem floor_eq (coordinate : Coordinate track separation) :
    coordinate.floor = baseIndex coordinate.source separation :=
  coordinate.prepared.floor_eq

/-- Read the derivative name prepared from the same retained root samples. -/
@[expose] def derivative (coordinate : Coordinate track separation) : CoherentNamed :=
  coordinate.prepared.derivative

/-- Read the whole-ball apartness certificate of the prepared derivative. -/
@[expose] def apart (coordinate : Coordinate track separation) : Name.Basic.Named.Apart coordinate.derivative.name :=
  coordinate.prepared.apart

/-- The prepared whole-ball floor retains one eighth of the original derivative margin. -/
theorem lowerSq_eq (coordinate : Coordinate track separation) :
    coordinate.apart.certificate.lowerSq = separation.margin / 8 :=
  coordinate.prepared.lowerSq_eq

/-- Actual derivative evaluation at the retained root agrees with the prepared derivative. -/
@[expose] def equation (coordinate : Coordinate track separation) :
    NamedEquivalent (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.value).name
      coordinate.derivative.name :=
  coordinate.prepared.equation

/-- Read an original root state through the same cache retained by the coordinate's input program.

The actual source and its shared thunk prefix are supplied as retained
values. A matching entry returns that same cached state; a missing entry
uses the original total track calculation.
-/
def state (coordinate : Coordinate track separation) (index : Nat) : WindingOneState polynomial ambient :=
  CoherentRoot.StateCache.read coordinate.source index coordinate.states

/-- The cached state is the exact original deterministic state at the requested index. -/
theorem state_eq (coordinate : Coordinate track separation) (index : Nat) :
    coordinate.state index = CoherentRoot.state coordinate.source index :=
  CoherentRoot.StateCache.read_eq coordinate.source index coordinate.states

/-- The coordinate's zeroth cached state is its same original initial occurrence. -/
theorem state_zero (coordinate : Coordinate track separation) :
    coordinate.state 0 = coordinate.source.initial := coordinate.state_eq 0

/-- Later cached root states refine every earlier cached state of the same coordinate. -/
theorem state_refines_of_le (coordinate : Coordinate track separation) {earlier later : Nat}
    (order : earlier ≤ later) : (coordinate.state later).box.Refines (coordinate.state earlier).box := by
  rewrite [coordinate.state_eq later, coordinate.state_eq earlier]
  exact CoherentRoot.state_refines_of_le coordinate.source order

/-- Every positive cached state is strictly inside its retained predecessor. -/
theorem state_succ_strict (coordinate : Coordinate track separation) (index : Nat) :
    (coordinate.state (index + 1)).box.StrictInterior (coordinate.state index).box := by
  rewrite [coordinate.state_eq (index + 1), coordinate.state_eq index]
  exact CoherentRoot.state_succ_strict coordinate.source index

/-- The squared half-gap from the original first strict cached box to its retained initial box.

Both boxes come from the same shared state cache. The four coordinate
margins supply one positive rational displacement budget without another
root refinement or a polynomial-bound calculation.
-/
def interiorClearance (coordinate : Coordinate track separation) : Rat.Fraction.Rational :=
  (Box.Interior.strictBoxGap (coordinate.state 1).box coordinate.source.initial.box / 2) ^ 2

/-- The cached strict root box has positive squared clearance inside its original initial box. -/
theorem interiorClearance_positive (coordinate : Coordinate track separation) :
    0 < coordinate.interiorClearance := by
  have strict := coordinate.state_succ_strict 0
  rewrite [coordinate.state_zero] at strict
  have gap := Box.Interior.strictBoxGap_pos strict
  exact Rat.Fraction.Order.Arithmetic.pow_pos_direct
    (Rat.Fraction.Order.Field.div_pos_direct gap (by decide)) 2

/-- A reading near the same cached strict root box remains in the original initial box.

The reference retains its actual cached-box membership, and the squared
displacement spends the coordinate's own positive half-gap budget.
-/
theorem contains_of_near (coordinate : Coordinate track separation)
    {reference point : Gaussian.Basic.Canonical}
    (inside : (coordinate.state 1).box.Contains reference)
    (near : Gaussian.Norm.Basic.normSq (point - reference) ≤ coordinate.interiorClearance) :
    coordinate.source.initial.box.Contains point := by
  have strict := coordinate.state_succ_strict 0
  rewrite [coordinate.state_zero] at strict
  exact Box.Interior.contains_of_normSq_sub_le_halfGap strict inside near

/-- The retained geometric input reads the same original source cache at every index. -/
theorem input_sample (coordinate : Coordinate track separation) (index : Nat) :
    coordinate.input.sample index = (CoherentRoot.approximation coordinate.source).sample index := by
  have inputSample := congrArg (fun input => input.sample index) coordinate.input_eq
  have sourceSample := congrArg (fun source => (CoherentRoot.approximation source).sample index)
    coordinate.source_eq
  exact inputSample.trans sourceSample.symm

/-- The retained input sample is the anchor of the same original cached state. -/
theorem input_state (coordinate : Coordinate track separation) (index : Nat) :
    coordinate.input.sample index = (coordinate.state index).box.anchor :=
  (coordinate.input_sample index).trans ((CoherentRoot.approximation_sample coordinate.source index).trans
    (congrArg (fun state : WindingOneState polynomial ambient => state.box.anchor) (coordinate.state_eq index)).symm)

/-- Every later input reading remains in each earlier retained cached root box.

The original state order and the exact input-anchor identity keep both the
reading and its enclosing state in the same original coordinate cache.
-/
theorem input_inside_state (coordinate : Coordinate track separation) {earlier later : Nat}
    (order : earlier ≤ later) : (coordinate.state earlier).box.Contains (coordinate.input.sample later) := by
  rewrite [coordinate.input_state later]
  exact (coordinate.state_refines_of_le order).contains (coordinate.state later).box.contains_anchor

/-- Every retained input sample stays inside the original ambient occurrence. -/
theorem input_inside (coordinate : Coordinate track separation) (index : Nat) :
    ambient.Contains (coordinate.input.sample index) := by
  rw [input_sample, CoherentRoot.approximation_sample]
  exact (CoherentRoot.state coordinate.source index).refinesAmbient.contains
    (CoherentRoot.state coordinate.source index).box.contains_anchor

/-- The original polynomial residual bound applies to the exact retained input sample. -/
theorem input_residual (coordinate : Coordinate track separation) (degreePositive : 0 < polynomial.natDegree)
    (index : Nat) :
    Gaussian.Norm.Basic.normSq (polynomial.eval (coordinate.input.sample index)) ≤
      quarterRadius (CoherentRoot.residualScale polynomial ambient coordinate.source) index := by
  rw [input_sample]
  exact CoherentRoot.sample_residual_le coordinate.source degreePositive index

/-- Compute an input index paying the original derivative-residual floor and the requested starting index. -/
@[expose] def derivativeIndex (coordinate : Coordinate track separation) (start : Nat) : Nat :=
  max coordinate.floor start

/-- An index beyond the retained derivative floor is read without further clamping. -/
theorem derivativeIndex_eq_of_le (coordinate : Coordinate track separation) (index : Nat)
    (floor : coordinate.floor ≤ index) : coordinate.derivativeIndex index = index :=
  ite_eq_left floor

/-- Derivative preparation never samples before the requested starting index. -/
theorem derivativeIndex_ge (coordinate : Coordinate track separation) (start : Nat) :
    start ≤ coordinate.derivativeIndex start := by
  change start ≤ max coordinate.floor start
  rw [Nat.Order.max_eq_natMax]
  exact Nat.Order.le_max_right coordinate.floor start

/-- Samples beyond the computed residual floor retain the original positive derivative margin. -/
theorem input_derivative_lower (coordinate : Coordinate track separation)
    (degreePositive : 0 < polynomial.natDegree) (index : Nat) :
    separation.margin ≤ Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval
      (coordinate.input.sample (coordinate.derivativeIndex index))) := by
  rewrite [derivativeIndex, coordinate.floor_eq]
  apply separation.lower (coordinate.input_inside _)
  have residual := coordinate.input_residual degreePositive (max (baseIndex coordinate.source separation) index)
  have floorSmall := Geometric.Search.firstQuarterBelow_accurate
    (CoherentRoot.residualScale polynomial ambient coordinate.source)
    (CoherentRoot.residualScale_nonneg polynomial ambient coordinate.source) 0 separation.threshold
    separation.threshold_pos
  exact (residual.trans_lt ((quarterRadius_antitone
    (CoherentRoot.residualScale_nonneg polynomial ambient coordinate.source)
    ((Nat.Order.max_eq_natMax (baseIndex coordinate.source separation) index).symm ▸
      Nat.Order.le_max_left (baseIndex coordinate.source separation) index)).trans_lt floorSmall)).le

/-- Form the coherent reciprocal of the prepared actual derivative at the same original root coordinate. -/
@[expose] def inverseDerivative (coordinate : Coordinate track separation) : CoherentNamed :=
  CoherentNamed.div (CoherentNamed.Coherence.exact 1) coordinate.derivative coordinate.apart

/-- The retained reciprocal times its same prepared derivative is operationally one. -/
@[expose] def inverseDerivative_mul (coordinate : Coordinate track separation) :
    NamedEquivalent (CoherentNamed.mul coordinate.inverseDerivative coordinate.derivative).name
      (Name.Basic.Named.exact 1) :=
  Division.Cancellation.reciprocal_mul_cancel coordinate.derivative coordinate.apart

/-- The reciprocal cancels actual defining-polynomial derivative evaluation at the original retained root. -/
@[expose] def inverseDerivative_mul_eval (coordinate : Coordinate track separation) :
    NamedEquivalent
      (CoherentNamed.mul coordinate.inverseDerivative
        (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.value)).name
      (Name.Basic.Named.exact 1) :=
  (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects coordinate.inverseDerivative
    coordinate.inverseDerivative (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.value)
    coordinate.derivative (NamedEquivalent.refl coordinate.inverseDerivative.name)
    coordinate.equation).trans coordinate.inverseDerivative_mul

end Coordinate

end Purelib.RootIsolation.Track.Derivative
