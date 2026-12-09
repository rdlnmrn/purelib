module

import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.RootIsolation.Track.Inverse.Samples
public import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Data.Rat.Fraction

/-!
# Original local inverse coordinates over finite-request parameter streams

Each input stage retains a local coordinate of the same original winding
occurrence and a paid finite residual floor. The existing inverse movement
bound compares these actual cached readings across different input stages.
Their geometric stream satisfies the original polynomial equation at the
same input stream, without selecting another root occurrence.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}
  {neighborhood : Neighborhood track separation}

/-- One original inverse-coordinate cache with a retained floor paying its displayed geometric residual request.

The original source occurrence, target and its containment remain indices.
The pair retains the complete local coordinate cache and one computed
starting index; its derivative floor also applies to that same reading.
-/
@[expose] def Sample (neighborhood : Neighborhood track separation) (target : Gaussian.Basic.Canonical)
    (inside : neighborhood.fibre.box.Contains target) (index : Nat) : Type 1 :=
  (coordinate : Coordinate neighborhood.fibre target inside) ×
    { stage : Nat // residualAllowance coordinate (coordinate.derivativeIndex stage) ≤
        quarterRadius 1 index }

namespace Sample

variable {target : Gaussian.Basic.Canonical} {inside : neighborhood.fibre.box.Contains target} {index : Nat}

/-- Transport an original inverse sample along target equality, retaining its complete coordinate cache. -/
@[expose] def transport {other : Gaussian.Basic.Canonical} {otherInside : neighborhood.fibre.box.Contains other}
    (sample : Sample neighborhood target inside index) (same : target = other) :
    Sample neighborhood other otherInside index := by
  cases same
  exact sample

/-- Retain one supplied original inverse coordinate and compute a floor paying its requested residual allowance. -/
@[expose] def ofCoordinate (coordinate : Coordinate neighborhood.fibre target inside) (index : Nat) :
    Sample neighborhood target inside index :=
  let scale := CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial target)
    neighborhood.state.box coordinate.source
  let allowance := quarterRadius 1 index
  let stage := Geometric.Search.firstQuarterBelow scale 0 allowance
  ⟨coordinate, stage,
    (quarterRadius_antitone
      (CoherentRoot.residualScale_nonneg _ _ coordinate.source) (coordinate.derivativeIndex_ge stage)).trans
      (Geometric.Search.firstQuarterBelow_accurate scale
        (CoherentRoot.residualScale_nonneg _ _ coordinate.source) 0 allowance
        (quarterRadius_pos
          (show (0 : Fraction.Rational) < 1 by decide) index)).le⟩

/-- Read the retained inverse input at the same stored stage after its original derivative-floor clamping. -/
@[expose] def reading (sample : Sample neighborhood target inside index) : Gaussian.Basic.Canonical :=
  sample.1.input.sample (sample.1.derivativeIndex sample.2.val)

/-- Equality transport preserves the same retained inverse reading at its original paid stage. -/
theorem transport_reading {other : Gaussian.Basic.Canonical} {otherInside : neighborhood.fibre.box.Contains other}
    (sample : Sample neighborhood target inside index) (same : target = other) :
    (sample.transport (otherInside := otherInside) same).reading = sample.reading := by
  cases same
  rfl

/-- The retained inverse reading remains inside its original small source occurrence. -/
theorem reading_inside (sample : Sample neighborhood target inside index) :
    neighborhood.state.box.Contains sample.reading := sample.1.input_inside _

/-- The same retained reading satisfies its actual target equation up to the paid original geometric allowance. -/
theorem reading_residual (sample : Sample neighborhood target inside index) :
    Gaussian.Norm.Basic.normSq (polynomial.eval sample.reading - target) ≤
      quarterRadius 1 index :=
  (Owner.Local.Fibre.Neighborhood.Coordinate.input_residual sample.1 _).trans sample.2.property

/-- The same stored sample pays the original inverse source's derivative margin at its retained clamped stage. -/
theorem reading_derivative_lower (sample : Sample neighborhood target inside index) :
    separation.margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative polynomial).eval sample.reading) :=
  Owner.Local.Fibre.Neighborhood.Coordinate.input_derivative_lower sample.1 sample.2.val

/-- A geometric request below the original root diagonal forces a positive cached input index.

At index zero the retained residual allowance is at least that original
diagonal. The paid smaller request therefore excludes the unrefined
boundary anchor and enters the original strictly nested state tail.
-/
theorem index_positive (sample : Sample neighborhood target inside index)
    (small : quarterRadius 1 index < CoherentRoot.scale sample.1.source) :
    1 ≤ sample.1.derivativeIndex sample.2.val := by
  cases chosen : sample.1.derivativeIndex sample.2.val with
  | zero =>
    have paid := sample.2.property
    change quarterRadius
      (CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial target)
        neighborhood.state.box sample.1.source) (sample.1.derivativeIndex sample.2.val) ≤ _ at paid
    rewrite [chosen, quarterRadius_eq_mul_pow,
      pow_zero, Fraction.Field.mul_one_direct] at paid
    have impossible := (CoherentRoot.scale_le_residualScale _ _ sample.1.source).trans paid
    exact False.elim ((small.trans_le impossible).not_ge (Fraction.Order.Basic.le_refl _))
  | succ stage => exact Nat.succ_le_succ (Nat.zero_le stage)

/-- The same paid inverse reading belongs to its first retained strict root box. -/
theorem reading_inside_first_state (sample : Sample neighborhood target inside index)
    (small : quarterRadius 1 index < CoherentRoot.scale sample.1.source) :
    (sample.1.state 1).box.Contains sample.reading :=
  sample.1.input_inside_state (sample.index_positive small)

end Sample

/-- Original local inverse coordinate caches and paid floors for the stages of one finite-request target stream.

The input stream and all its displayed containment witnesses remain indices.
Every entry retains the same original inverse neighborhood and source owner;
the caches and paid stages are consumed directly by the output procedure.
-/
@[expose] def CoordinateSamples (neighborhood : Neighborhood track separation) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index)) : Type 1 :=
  (index : Nat) → Sample neighborhood (input.sample index) (inside index) index

namespace CoordinateSamples

variable {input : GeometricApproximation}
  {inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index)}

/-- Construct original inverse-coordinate caches and paid floors at requested stages of the retained input stream. -/
@[expose] def ofInput (neighborhood : Neighborhood track separation) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index)) :
    CoordinateSamples neighborhood input inside :=
  fun index => Sample.ofCoordinate (neighborhood.fibre.coordinate (input.sample index) (inside index)) index

/-- Retain one existing exact-target coordinate cache at every requested stage of its constant target stream. -/
@[expose] def ofCoordinate {target : Gaussian.Basic.Canonical} {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) :
    CoordinateSamples neighborhood (GeometricApproximation.exact target) (fun _ => targetInside) :=
  fun index => Sample.ofCoordinate coordinate index

/-- Reuse one original coordinate cache for a retained stream with constant actual target samples.

The original exact-target family supplies every paid stage. Pointwise
target equality transports those same samples to the supplied input;
no inverse coordinate is constructed inside the stage callback.
-/
@[expose] def ofConstantCoordinate {target : Gaussian.Basic.Canonical}
    {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index))
    (constant : ∀ index, input.sample index = target) : CoordinateSamples neighborhood input inside :=
  let original := ofCoordinate coordinate
  fun index => (original index).transport (constant index).symm

/-- A retained constant-input family reads its same original coordinate cache at every paid stage. -/
theorem ofConstantCoordinate_reading {target : Gaussian.Basic.Canonical}
    {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index))
    (constant : ∀ index, input.sample index = target) (index : Nat) :
    (ofConstantCoordinate coordinate input inside constant index).reading = (ofCoordinate coordinate index).reading :=
  Sample.transport_reading (ofCoordinate coordinate index) (constant index).symm

/-- The original input movement scale and derivative margin give one inverse-output movement scale. -/
@[expose] def errorScale (_samples : CoordinateSamples neighborhood input inside) : Fraction.Rational :=
  16 * (input.errorScale + 2) / separation.margin

/-- The inverse-output movement scale is nonnegative. -/
theorem errorScale_nonnegative (samples : CoordinateSamples neighborhood input inside) : 0 ≤ samples.errorScale := by
  have sumNonnegative : 0 ≤ input.errorScale + 2 :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct input.errorScale_nonneg (show (0 : Fraction.Rational) ≤ 2 by decide))
  exact Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 16 by decide) sumNonnegative)
    separation.margin_pos.le

/-- Actual cached inverse readings obey one geometric movement bound at independent input stages. -/
theorem readings_close (samples : CoordinateSamples neighborhood input inside) {earlier later : Nat}
    (order : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq ((samples later).reading - (samples earlier).reading) ≤
      quarterRadius samples.errorScale earlier := by
  have movement := sample_inverse_bound (samples later).1 (samples earlier).1
    ((samples later).1.derivativeIndex (samples later).2.val) (samples earlier).2.val
  have firstResidual := ((samples later).2.property).trans
    (quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide) order)
  have values := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct (input.later_close order) firstResidual) (samples earlier).2.property
  have bound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct values (show (0 : Fraction.Rational) ≤ 16 by decide))
    (Fraction.Order.Field.inv_pos_direct separation.margin_pos).le
  have scalar : 16 * (quarterRadius input.errorScale earlier +
      quarterRadius 1 earlier +
      quarterRadius 1 earlier) / separation.margin =
        quarterRadius samples.errorScale earlier := by
    rw [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, errorScale]
    change 16 * (_ + _ + _) * separation.margin⁻¹ =
      (16 * (input.errorScale + 2) * separation.margin⁻¹) * _
    ring1
  exact (movement.trans bound).trans_eq scalar

/-- Construct the original inverse output stream using the exact retained coordinate caches and paid stages. -/
@[expose] def geometric (samples : CoordinateSamples neighborhood input inside) : GeometricApproximation where
  sample index := (samples index).reading
  errorScale := samples.errorScale
  errorScale_nonneg := samples.errorScale_nonnegative
  later_close := samples.readings_close
  centerBound := neighborhood.state.box.normSqBound
  centerBound_nonneg := neighborhood.state.box.normSqBound_nonneg
  sample_bounded index := Box.normSq_le_normSqBound (samples index).reading_inside

/-- Every original inverse output sample reads the same retained coordinate input at its stored paid stage. -/
theorem geometric_sample (samples : CoordinateSamples neighborhood input inside) (index : Nat) :
    samples.geometric.sample index = (samples index).1.input.sample
      ((samples index).1.derivativeIndex (samples index).2.val) := rfl

/-- Every retained inverse output sample remains in the same original source box. -/
theorem geometric_inside (samples : CoordinateSamples neighborhood input inside) (index : Nat) :
    neighborhood.state.box.Contains (samples.geometric.sample index) := (samples index).reading_inside

/-- Compute one bounded request entering the original coordinate's strict cached tail.

The request reads only the retained source's positive squared diagonal.
Its complete finite search receipt supplies all later sampling stages;
no polynomial coefficient bound or root refinement is recomputed.
-/
def interiorRequest {target : Gaussian.Basic.Canonical}
    {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) :
    Geometric.Search.Selection 1 0 (CoherentRoot.scale coordinate.source) :=
  Geometric.Search.Selection.build 1 (by decide) 0
    (CoherentRoot.scale coordinate.source) (CoherentRoot.scale_positive coordinate.source)

/-- The coordinate's first cached box is strictly inside its same original inverse source box. -/
theorem first_state_strict {target : Gaussian.Basic.Canonical}
    {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) :
    (coordinate.state 1).box.StrictInterior neighborhood.state.box := by
  have strict := coordinate.state_succ_strict 0
  rewrite [coordinate.state_zero, coordinate.source_initial_box_eq] at strict
  exact strict

/-- A constant-target inverse family enters the same retained strict box at every paid later stage.

Target equality transports the original samples without changing their
coordinate cache. The retained search receipt excludes the zeroth anchor,
and all later readings stay in that same first strict root state.
-/
theorem ofConstantCoordinate_inside_first_state {target : Gaussian.Basic.Canonical}
    {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) (input : GeometricApproximation)
    (inside : ∀ index, neighborhood.fibre.box.Contains (input.sample index))
    (constant : ∀ index, input.sample index = target)
    (request : Geometric.Search.Selection 1 0 (CoherentRoot.scale coordinate.source))
    {index : Nat} (later : request.stage ≤ index) :
    (coordinate.state 1).box.Contains
      ((ofConstantCoordinate coordinate input inside constant).geometric.sample index) := by
  change (coordinate.state 1).box.Contains ((ofConstantCoordinate coordinate input inside constant index).reading)
  rewrite [ofConstantCoordinate_reading]
  exact (Sample.ofCoordinate coordinate index).reading_inside_first_state (request.later_accurate later)

open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)

/-- A paid actual inverse reading has one uniform near-point allowance in its original source box.

The source clearance, box slope and both scalar identities remain actual
inputs. The retained inverse target radius pays one eighth of its boundary
bound, and the independent reading request pays one sixteenth. The same
pointwise root cache supplies both residual and source membership.
-/
theorem source_contains_of_near_uniform
    (samples : CoordinateSamples neighborhood input inside)
    (bound : Fraction.Rational) (bound_eq : bound = neighborhood.state.localOwner.clearance.bound)
    (slope : Fraction.Rational) (slope_eq : slope = denseLipschitzBound polynomial neighborhood.state.box)
    (index : Nat) (paid : quarterRadius 1 index ≤ bound / 16)
    {point : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (point - samples.geometric.sample index) ≤ (bound / 16) / slope) :
    neighborhood.state.box.Contains point := by
  have target := (neighborhood.fibre.target_norm_le_eighth (inside index)).trans_eq
    (congrArg (fun value : Fraction.Rational => value / 8) bound_eq.symm)
  have original := (samples index).reading_residual
  have residual : Gaussian.Norm.Basic.normSq
      (polynomial.eval (samples.geometric.sample index) - input.sample index) ≤ bound / 16 := by
    change Gaussian.Norm.Basic.normSq
      (polynomial.eval (samples.geometric.sample index) - input.sample index) ≤ _ at original
    exact original.trans paid
  have identity (value target : Gaussian.Basic.Canonical) : value = target + (value - target) := by ring1
  have upper := Gaussian.Norm.Bounds.normSq_add_le_two (input.sample index)
    (polynomial.eval (samples.geometric.sample index) - input.sample index)
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct target residual) (by decide : (0 : Fraction.Rational) ≤ 2)
  have scalar (value : Fraction.Rational) : 2 * (value / 8 + value / 16) = 3 * value / 8 := by
    have regroup (value left right : Fraction.Rational) :
        2 * (value * left + value * right) = value * (2 * (left + right)) := by ring1
    have coefficient : (2 : Fraction.Rational) * ((8 : Fraction.Rational)⁻¹ +
        (16 : Fraction.Rational)⁻¹) = 3 * (8 : Fraction.Rational)⁻¹ := by decide
    rewrite [Fraction.Field.div_eq_mul_inv_direct value 8, Fraction.Field.div_eq_mul_inv_direct value 16,
      Fraction.Field.div_eq_mul_inv_direct (3 * value) 8]
    exact (regroup value 8⁻¹ 16⁻¹).trans
      ((congrArg (fun factor => value * factor) coefficient).trans (by ring1))
  have low : Gaussian.Norm.Basic.normSq (polynomial.eval (samples.geometric.sample index)) ≤
      3 * neighborhood.state.localOwner.clearance.bound / 8 :=
    (congrArg Gaussian.Norm.Basic.normSq
      (identity (polynomial.eval (samples.geometric.sample index)) (input.sample index))).trans_le
        (upper.trans (scaled.trans_eq ((scalar bound).trans
          (congrArg (fun value : Fraction.Rational => 3 * value / 8) bound_eq))))
  have actualNear : Gaussian.Norm.Basic.normSq (point - samples.geometric.sample index) ≤
      (neighborhood.state.localOwner.clearance.bound / 16) / slope :=
    near.trans_eq (congrArg (fun value : Fraction.Rational => (value / 16) / slope) bound_eq)
  exact Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance.contains_of_near_low_residual
    neighborhood.state.localOwner.clearance slope slope_eq (samples.geometric_inside index) low actualNear

/-- Two original inverse cache families have a displacement bound retaining both target samples and residual payments.

The samples may use independent input streams and indices. Both belong to
the same original small source, and the second reading pays its retained
derivative floor. The bound keeps each actual target difference and both
geometric residual allowances.
-/
theorem readings_bound {otherInput : GeometricApproximation}
    {otherInside : ∀ index, neighborhood.fibre.box.Contains (otherInput.sample index)}
    (first : CoordinateSamples neighborhood input inside)
    (second : CoordinateSamples neighborhood otherInput otherInside) (firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex - second.geometric.sample secondIndex) ≤
      16 * (Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) / separation.margin := by
  have movement := sample_inverse_bound (first firstIndex).1 (second secondIndex).1
    ((first firstIndex).1.derivativeIndex (first firstIndex).2.val) (second secondIndex).2.val
  have paid := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct
      (Fraction.Order.Basic.le_refl
        (Gaussian.Norm.Basic.normSq (input.sample firstIndex - otherInput.sample secondIndex)))
      (first firstIndex).2.property) (second secondIndex).2.property
  exact movement.trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid (by decide))
      (Fraction.Order.Field.inv_pos_direct separation.margin_pos).le)

/-- Read the geometric inverse output as its own coherent finite-request name. -/
@[expose] def value (samples : CoordinateSamples neighborhood input inside) : CoherentNamed :=
  CoherentNamed.ofApproximation samples.geometric.toApproximation

/-- The original polynomial at the retained inverse output agrees with the original finite-request target input.

Synchronized Horner evaluation consumes the same original inverse samples.
The paid residual at each stored stage gives a geometric comparison to the
same input stream, then transports it to their actual persistent names.
-/
@[expose] def equation (samples : CoordinateSamples neighborhood input inside) :
    NamedEquivalent (Horner.polynomialEval polynomial samples.value).name input.toApproximation.toNamed :=
  (Geometric.polynomialEval_equivalent polynomial samples.value samples.geometric (NamedEquivalent.refl _)).trans
    (Name.Equivalence.approximationEquivalent_toNamed
      ((Geometric.polynomialEval polynomial samples.geometric).equivalent_of_residual input 1
        (show (0 : Fraction.Rational) ≤ 1 by decide) (by
          intro index
          rw [Geometric.polynomialEval_sample]
          exact (samples index).reading_residual)))

/-- Equivalent original input streams give equivalent inverse names in the same retained source occurrence.

The comparison retains both actual coordinate-cache families and both input
comparison indices. Its finite target request pays the original derivative
margin and both independently stored root residual allowances. The optional
output pair consumes supplied cached geometric programs with their original
identities; the default constructs each original output once. Both forms
keep the original `(target / 4) * margin / 16` input budget and the same
two independently selected residual floors.
-/
@[expose] def equivalent_of_inputs {otherInput : GeometricApproximation}
    {otherInside : ∀ index, neighborhood.fibre.box.Contains (otherInput.sample index)}
    (first : CoordinateSamples neighborhood input inside)
    (second : CoordinateSamples neighborhood otherInput otherInside)
    (equivalent : Equivalent input.toApproximation otherInput.toApproximation)
    (outputs : {value : GeometricApproximation // value = first.geometric} ×
        {value : GeometricApproximation // value = second.geometric} :=
      ⟨⟨first.geometric, rfl⟩, ⟨second.geometric, rfl⟩⟩) :
    NamedEquivalent (CoherentNamed.ofApproximation outputs.1.val.toApproximation).name
      (CoherentNamed.ofApproximation outputs.2.val.toApproximation).name :=
  Name.Equivalence.approximationEquivalent_toNamed
    { compare := by
        intro firstStart secondStart target positive
        let budget := (target / 4) * separation.margin / 16
        have budgetPositive : 0 < budget := Fraction.Order.Field.div_pos_direct
          (Order.Arithmetic.mul_pos_direct
            (Fraction.Order.Field.div_pos_direct positive (show (0 : Fraction.Rational) < 4 by decide))
            separation.margin_pos) (show (0 : Fraction.Rational) < 16 by decide)
        let inputComparison := equivalent.compare firstStart secondStart budget budgetPositive
        let firstFloor := Geometric.Search.firstQuarterBelow 1 inputComparison.leftIndex budget
        let secondFloor := Geometric.Search.firstQuarterBelow 1 inputComparison.rightIndex budget
        have firstExtended := Geometric.Search.firstQuarterBelow_ge
          1 inputComparison.leftIndex budget
        have secondExtended := Geometric.Search.firstQuarterBelow_ge
          1 inputComparison.rightIndex budget
        have firstAccurate := Geometric.Search.firstQuarterBelow_accurate
          1 (show (0 : Fraction.Rational) ≤ 1 by decide) inputComparison.leftIndex budget budgetPositive
        have secondAccurate := Geometric.Search.firstQuarterBelow_accurate
          1 (show (0 : Fraction.Rational) ≤ 1 by decide) inputComparison.rightIndex budget budgetPositive
        exact
          { leftIndex := firstFloor
            rightIndex := secondFloor
            left_ge := inputComparison.left_ge.trans firstExtended
            right_ge := inputComparison.right_ge.trans secondExtended
            close := by
              intro firstLater secondLater firstOrder secondOrder
              have targetClose := inputComparison.close
                (firstExtended.trans firstOrder) (secondExtended.trans secondOrder)
              have firstResidual := ((first firstLater).2.property).trans_lt
                ((quarterRadius_antitone
                  (show (0 : Fraction.Rational) ≤ 1 by decide) firstOrder).trans_lt firstAccurate)
              have secondResidual := ((second secondLater).2.property).trans_lt
                ((quarterRadius_antitone
                  (show (0 : Fraction.Rational) ≤ 1 by decide) secondOrder).trans_lt secondAccurate)
              have sumSmall := Order.Arithmetic.add_lt_add_direct
                (Order.Arithmetic.add_lt_add_direct targetClose firstResidual) secondResidual
              have movement := sample_inverse_bound (first firstLater).1 (second secondLater).1
                ((first firstLater).1.derivativeIndex (first firstLater).2.val) (second secondLater).2.val
              have strict := Order.Arithmetic.mul_lt_mul_of_pos_right_direct
                (Order.Arithmetic.mul_lt_mul_of_pos_left_direct
                  (show (0 : Fraction.Rational) < 16 by decide) sumSmall)
                (Fraction.Order.Field.inv_pos_direct separation.margin_pos)
              have scalar : 16 * (budget + budget + budget) / separation.margin = target * (3 / 4) := by
                have sixteenCancel : (16 : Fraction.Rational) * 16⁻¹ = 1 := by decide
                have marginCancel := Fraction.Field.mul_inv_cancel separation.margin separation.margin_pos.ne'
                unfold budget
                change 16 * ((target * (4 : Fraction.Rational)⁻¹ * separation.margin * (16 : Fraction.Rational)⁻¹) +
                  (target * (4 : Fraction.Rational)⁻¹ * separation.margin * (16 : Fraction.Rational)⁻¹) +
                  (target * (4 : Fraction.Rational)⁻¹ * separation.margin * (16 : Fraction.Rational)⁻¹)) *
                    separation.margin⁻¹ = _
                calc
                  _ = (16 * (16 : Fraction.Rational)⁻¹) * (separation.margin * separation.margin⁻¹) *
                      (target * (1 / 4 + 1 / 4 + 1 / 4)) := by
                    rw [show (4 : Fraction.Rational)⁻¹ = 1 / 4 by decide]
                    ring1
                  _ = _ := by
                    rw [sixteenCancel, marginCancel,
                      show (1 / 4 + 1 / 4 + 1 / 4 : Fraction.Rational) = 3 / 4 by decide]
                    ring1
              have paid : 16 * (budget + budget + budget) / separation.margin < target :=
                scalar.trans_lt
                  ((Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive
                    (show (3 / 4 : Fraction.Rational) < 1 by decide)).trans_eq (Fraction.Field.mul_one_direct _))
              have firstOutput :=
                (GeometricApproximation.toApproximation_sample outputs.1.val firstLater).trans
                  ((congrArg (fun output : GeometricApproximation => output.sample firstLater)
                    outputs.1.property).trans (first.geometric_sample firstLater))
              have secondOutput :=
                (GeometricApproximation.toApproximation_sample outputs.2.val secondLater).trans
                  ((congrArg (fun output : GeometricApproximation => output.sample secondLater)
                    outputs.2.property).trans (second.geometric_sample secondLater))
              have samples := congrArg₂ (fun left right : Gaussian.Basic.Canonical =>
                Gaussian.Norm.Basic.normSq (left - right)) firstOutput secondOutput
              exact samples.trans_lt ((movement.trans_lt strict).trans paid) } }

/-- Equal actual polynomial-value programs identify a geometric program with the original small-source inverse.

Every incoming sample lies in the retained inverse source box. The same
Taylor budget and the original inverse sample's paid derivative margin
bound displacement by polynomial-value displacement. The finite comparison
reuses both value-program indices and pays that retained margin directly.
The optional output is the actual retained geometric program; its identity
supplies only scalar sample readbacks and preserves the original defaults.
-/
def equivalent_of_values (samples : CoordinateSamples neighborhood input inside)
    (candidate : GeometricApproximation)
    (contained : ∀ index, neighborhood.state.box.Contains (candidate.sample index))
    (values : Equivalent (Geometric.polynomialEval polynomial candidate).toApproximation
      (Geometric.polynomialEval polynomial samples.geometric).toApproximation)
    (output : {value : GeometricApproximation // value = samples.geometric} := ⟨samples.geometric, rfl⟩) :
    NamedEquivalent (CoherentNamed.ofApproximation candidate.toApproximation).name
      (CoherentNamed.ofApproximation output.val.toApproximation).name :=
  let actualValues : Equivalent (Geometric.polynomialEval polynomial candidate).toApproximation
      (Geometric.polynomialEval polynomial output.val).toApproximation :=
    Eq.mp (congrArg (fun current : GeometricApproximation =>
      Equivalent (Geometric.polynomialEval polynomial candidate).toApproximation
        (Geometric.polynomialEval polynomial current).toApproximation) output.property.symm) values
  Name.Equivalence.approximationEquivalent_toNamed
    { compare := by
        intro firstStart secondStart target positive
        let budget := target * separation.margin / 4
        have budgetPositive : 0 < budget := Fraction.Order.Field.div_pos_direct
          (Order.Arithmetic.mul_pos_direct positive separation.margin_pos)
          (show (0 : Fraction.Rational) < 4 by decide)
        let comparison := actualValues.compare firstStart secondStart budget budgetPositive
        exact
          { leftIndex := comparison.leftIndex
            rightIndex := comparison.rightIndex
            left_ge := comparison.left_ge
            right_ge := comparison.right_ge
            close := by
              intro firstLater secondLater firstOrder secondOrder
              change Gaussian.Norm.Basic.normSq
                (candidate.sample firstLater - output.val.sample secondLater) < target
              have difference := comparison.close firstOrder secondOrder
              change Gaussian.Norm.Basic.normSq
                ((Geometric.polynomialEval polynomial candidate).sample firstLater -
                  (Geometric.polynomialEval polynomial output.val).sample secondLater) < budget at difference
              rw [Geometric.polynomialEval_sample, Geometric.polynomialEval_sample] at difference
              have diagonal : neighborhood.state.box.diagonalSq ≤ separation.margin /
                  (4 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient) := by
                rw [← neighborhood.remainder_eq]
                exact neighborhood.diagonal
              have movement := Dense.Gaussian.Bounds.Box.Inverse.normSq_sub_le polynomial
                neighborhood.state.refinesAmbient separation.margin_pos diagonal
                (contained firstLater) (samples secondLater).reading_inside
                (samples secondLater).reading_derivative_lower
              have originalReading : output.val.sample secondLater = (samples secondLater).reading :=
                (congrArg (fun current : GeometricApproximation => current.sample secondLater)
                  output.property).trans (samples.geometric_sample secondLater)
              have originalDifference :=
                (congrArg (fun current : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
                  (polynomial.eval (candidate.sample firstLater) - polynomial.eval current))
                  originalReading).symm.trans_lt difference
              have scaled := Order.Arithmetic.mul_lt_mul_of_pos_right_direct
                (Order.Arithmetic.mul_lt_mul_of_pos_left_direct
                  (show (0 : Fraction.Rational) < 4 by decide) originalDifference)
                (Fraction.Order.Field.inv_pos_direct separation.margin_pos)
              have scalar : 4 * budget / separation.margin = target := by
                have marginCancel := Fraction.Field.mul_inv_cancel separation.margin separation.margin_pos.ne'
                unfold budget
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
                calc
                  _ = target * ((4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹) *
                      (separation.margin * separation.margin⁻¹) := by ring1
                  _ = _ := by
                    rw [show (4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹ = 1 by decide, marginCancel]
                    ring1
              exact ((congrArg (fun current : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
                (candidate.sample firstLater - current)) originalReading).trans_le movement).trans_lt
                  (scaled.trans_eq scalar) } }

/-- Eventual source containment identifies an original candidate program with the same saved inverse output.

The supplied tail is retained as an actual geometric value with its exact
clamped-sample identity. Every tail sample lies in the original source
box, and pointwise polynomial readbacks transfer the original value
comparison to that same tail. The final comparison returns to the
original candidate through its existing cofinal-tail agreement. No new
root, inverse coordinate or sample function equality is constructed.
-/
def equivalent_of_values_after (samples : CoordinateSamples neighborhood input inside)
    (candidate : GeometricApproximation) (floor : Nat)
    (retained : {value : GeometricApproximation // value = candidate.tail floor})
    (contained : ∀ index, floor ≤ index → neighborhood.state.box.Contains (candidate.sample index))
    (values : Equivalent (Geometric.polynomialEval polynomial candidate).toApproximation
      (Geometric.polynomialEval polynomial samples.geometric).toApproximation)
    (output : {value : GeometricApproximation // value = samples.geometric} := ⟨samples.geometric, rfl⟩) :
    NamedEquivalent (CoherentNamed.ofApproximation candidate.toApproximation).name
      (CoherentNamed.ofApproximation output.val.toApproximation).name := by
  let originalValues := Geometric.polynomialEval polynomial candidate
  let retainedValues := Geometric.polynomialEval polynomial retained.val
  let valuesTail := originalValues.tail floor
  have reading (index : Nat) : retained.val.sample index = candidate.sample (max floor index) :=
    (congrArg (fun program : GeometricApproximation => program.sample index) retained.property).trans
      (candidate.tail_sample floor index)
  have tailContained (index : Nat) : neighborhood.state.box.Contains (retained.val.sample index) := by
    have later : floor ≤ max floor index := by
      rewrite [Nat.Order.max_eq_natMax]
      exact Nat.Order.le_max_left floor index
    exact Eq.mpr (congrArg neighborhood.state.box.Contains (reading index)) (contained _ later)
  have valueReading (index : Nat) : retainedValues.sample index = valuesTail.sample index :=
    (Geometric.polynomialEval_sample polynomial retained.val index).trans
      ((congrArg polynomial.eval (reading index)).trans
        ((Geometric.polynomialEval_sample polynomial candidate (max floor index)).symm.trans
          (originalValues.tail_sample floor index).symm))
  let tailValues : Equivalent retainedValues.toApproximation valuesTail.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq
      retainedValues.toApproximation valuesTail.toApproximation valueReading
  let originalAgreement : Equivalent retainedValues.toApproximation originalValues.toApproximation :=
    tailValues.trans (originalValues.tail_equivalent floor).symm
  let tailAgreement := samples.equivalent_of_values retained.val tailContained
    (originalAgreement.trans values) output
  let originalTail : Equivalent (candidate.tail floor).toApproximation retained.val.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (candidate.tail floor).toApproximation retained.val.toApproximation (fun index =>
        (candidate.tail_sample floor index).trans (reading index).symm)
  exact (Name.Equivalence.approximationEquivalent_toNamed
    ((candidate.tail_equivalent floor).trans originalTail)).trans tailAgreement

/-- The constant-stream construction preserves the original cached inverse coordinate's operational name.

The new sampling floor and the original derivative floor retain their own
indices. The original inverse movement bound compares their actual samples
at the same target, then the cofinal tail comparison recovers the same
original coordinate name. The original root cache is used directly.
-/
@[expose] def ofCoordinate_equivalent {target : Gaussian.Basic.Canonical}
    {targetInside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target targetInside) :
    NamedEquivalent (ofCoordinate coordinate).value.name coordinate.value.name := by
  let samples := ofCoordinate coordinate
  let retained := coordinate.input.tail coordinate.floor
  let scale := CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial target)
    neighborhood.state.box coordinate.source
  have nonnegative : 0 ≤ scale := CoherentRoot.residualScale_nonneg _ _ coordinate.source
  let comparisonScale := 16 * (1 + scale) / separation.margin
  have sumNonnegative : 0 ≤ 1 + scale :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct (show (0 : Fraction.Rational) ≤ 1 by decide) nonnegative)
  have comparisonNonnegative : 0 ≤ comparisonScale := Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 16 by decide) sumNonnegative)
    separation.margin_pos.le
  have residual : ∀ index, Gaussian.Norm.Basic.normSq (samples.geometric.sample index - retained.sample index) ≤
      quarterRadius comparisonScale index := by
    intro index
    have movement := sample_inverse_bound (samples index).1 coordinate
      ((samples index).1.derivativeIndex (samples index).2.val) index
    change Gaussian.Norm.Basic.normSq (samples.geometric.sample index - retained.sample index) ≤
      16 * (Gaussian.Norm.Basic.normSq (target - target) +
        residualAllowance (samples index).1 ((samples index).1.derivativeIndex (samples index).2.val) +
        residualAllowance coordinate (coordinate.derivativeIndex index)) / separation.margin at movement
    rw [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero, Fraction.Field.zero_add] at movement
    have originalResidual : residualAllowance coordinate (coordinate.derivativeIndex index) ≤
        quarterRadius scale index :=
      quarterRadius_antitone nonnegative (coordinate.derivativeIndex_ge index)
    have paid := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct (samples index).2.property originalResidual)
        (show (0 : Fraction.Rational) ≤ 16 by decide))
      (Fraction.Order.Field.inv_pos_direct separation.margin_pos).le
    have scalar : 16 * (quarterRadius 1 index +
        quarterRadius scale index) / separation.margin =
          quarterRadius comparisonScale index := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      change 16 * (_ + _) * separation.margin⁻¹ = (16 * (1 + scale) * separation.margin⁻¹) * _
      ring1
    exact (movement.trans paid).trans_eq scalar
  exact (Name.Equivalence.approximationEquivalent_toNamed
    (samples.geometric.equivalent_of_residual retained comparisonScale comparisonNonnegative residual)).trans
      ((Name.Equivalence.approximationEquivalent_toNamed
        (coordinate.input.tail_equivalent coordinate.floor)).symm.trans coordinate.value_equivalent_input.symm)

end CoordinateSamples

end Purelib.RootIsolation.Track.Inverse.Neighborhood
