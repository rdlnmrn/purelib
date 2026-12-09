module
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Interval

public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Sum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Integration.Path.Primitive
import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.List.Map
public import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Arithmetic.Neg

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Comparison
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Arithmetic.Mul

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic

/-!
# Retained endpoint source observations

Each anchor keeps its actual canonical prefix, completed head and both raw
and cut-normalized folds. Operational arithmetic preserves those same
anchors when consecutive words are joined or genuinely reversed.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

set_option genInjectivity false in
/-- An endpoint observation retains its genuine prefix and both original source folds.

Only constructor provenance is stored. The normalized fold retains the
original included-positive-cut subtraction against the same supplied
period; no source reading or winding is included as a premise.
-/
structure Observation (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (phase : Direction parameter) where
  /-- The actual retained canonical endpoint prefix. -/
  initial : Prefix canonical phase
  /-- The same already completed original prefix output. -/
  head : CoherentNamed
  /-- The saved prefix head belongs to the same actual original program. -/
  head_eq : head = initial.program.output
  /-- Both same retained original raw prefix-source folds. -/
  raw : CoherentNamed × GeometricApproximation
  /-- The raw output retains the original exhaustive quarter and prefix word. -/
  raw_output : raw.1 = RefinementProgram.outputSum
    ((occurrences initial.quadrant).map (program canonical initial.program))
  /-- The raw geometric observation retains that same ordered original word. -/
  raw_geometric : raw.2 = RefinementProgram.geometricSum
    ((occurrences initial.quadrant).map (program canonical initial.program))
  /-- Both same original included-cut endpoint observations. -/
  fold : CoherentNamed × GeometricApproximation
  /-- The saved normalized fold is the same original included-cut operation. -/
  fold_eq : fold = ofFolds initial.quadrant initial.time raw period

namespace Observation

variable {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
  {phase : Direction parameter}

/-- Transport only the endpoint index of the complete supplied source observation. -/
def cast {other : Direction parameter} (same : phase = other)
    (actual : Observation canonical period phase) : Observation canonical period other := by
  cases same
  exact actual

/-- Endpoint-index transport preserves the same complete retained normalized fold. -/
theorem cast_fold {other : Direction parameter} (same : phase = other)
    (actual : Observation canonical period phase) : (actual.cast same).fold = actual.fold := by
  cases same
  rfl

/-- Adopt the complete retained endpoint observation at an exactly equal determinant parameter.

The original canonical bank, Prefix, completed head and both folds are
retained by equality elimination. No source or observation factory runs.
-/
def castParameter {target : Rational} (same : parameter = target)
    (actual : Observation canonical period phase) :
    Observation (canonical.cast same) period (Eq.ndrec (motive := Direction) phase same) := by
  cases same
  exact Eq.ndrec (motive := fun selected : Source parameter => Observation selected period phase)
    actual (eq_of_heq (canonical.cast_original rfl)).symm

/-- Parameter transport retains the complete original endpoint observation and every indexed cache. -/
theorem castParameter_original {target : Rational} (same : parameter = target)
    (actual : Observation canonical period phase) : HEq (actual.castParameter same) actual := by
  cases same
  dsimp only [castParameter]
  have transport (selected : Source parameter) (same : canonical = selected) :
      HEq (Eq.ndrec (motive := fun source : Source parameter => Observation source period phase)
        actual same) actual := by
    cases same
    exact HEq.rfl
  exact transport _ _

/-- Parameter transport retains the same Prefix, completed head and raw and normalized folds. -/
theorem castParameter_caches {target : Rational} (same : parameter = target)
    (actual : Observation canonical period phase) :
    HEq (actual.castParameter same).initial actual.initial ∧
      (actual.castParameter same).head = actual.head ∧
      (actual.castParameter same).raw = actual.raw ∧
      (actual.castParameter same).fold = actual.fold := by
  cases same
  dsimp only [castParameter]
  have transport (selected : Source parameter) (same : canonical = selected) :
      let adopted := Eq.ndrec (motive := fun source : Source parameter =>
        Observation source period phase) actual same
      HEq adopted.initial actual.initial ∧ adopted.head = actual.head ∧
        adopted.raw = actual.raw ∧ adopted.fold = actual.fold := by
    cases same
    exact ⟨HEq.rfl, rfl, rfl, rfl⟩
  exact transport _ _

end Observation

/-- The exact operational reading of a source observation between two retained anchors and an integer period count.

This is the original NamedEquivalent relation at its four supplied scalar
observations. The alias preserves the complete signed integer coefficient
without retaining any geometric or source-balance premise.
-/
@[expose] def Reading (output first last period : CoherentNamed) (count : Int) :=
  NamedEquivalent output.name
    (CoherentNamed.add (subtractName last first)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period)).name

/-- Negating an actual endpoint-plus-period reading reverses both its endpoints and its retained scalar coefficient. -/
def reverseAnchored (first last period : CoherentNamed) (count : Canonical) :
    NamedEquivalent
      (CoherentNamed.neg (CoherentNamed.add (subtractName last first)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact count) period))).name
      (CoherentNamed.add (subtractName first last)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (-count)) period)).name := by
  have endpoints : NamedEquivalent (CoherentNamed.neg (subtractName last first)).name
      (subtractName first last).name := (coherentSub_swap last first).symm
  have product := (Mul.coherentNeg_mul (CoherentNamed.Coherence.exact count) period).symm.trans
    (Product.Congruence.coherentMul_respects _ _ period period (Neg.exactNeg count) (NamedEquivalent.refl period.name))
  exact (coherentNeg_add (subtractName last first)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact count) period)).symm.trans
      (Congruence.coherentAdd_respects _ _ _ _ endpoints product)

/-- Consecutive saved endpoint readings cancel their same middle anchor and add the actual period coefficients. -/
def joinedAnchored (first middle last period : CoherentNamed) (left right : Canonical) :
    NamedEquivalent
      (CoherentNamed.add
        (CoherentNamed.add (subtractName middle first)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact left) period))
        (CoherentNamed.add (subtractName last middle)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact right) period))).name
      (CoherentNamed.add (subtractName last first)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (left + right)) period)).name := by
  have product := (Distributive.coherentAdd_mul_right
    (CoherentNamed.Coherence.exact left) (CoherentNamed.Coherence.exact right) period).symm.trans
      (Product.Congruence.coherentMul_respects
        (CoherentNamed.add (CoherentNamed.Coherence.exact left) (CoherentNamed.Coherence.exact right))
        (CoherentNamed.Coherence.exact (left + right)) period period
        (Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic.exact_add left right)
        (NamedEquivalent.refl period.name))
  exact (coherentAdd_interchange (subtractName middle first)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact left) period)
    (subtractName last middle) (CoherentNamed.mul (CoherentNamed.Coherence.exact right) period)).trans
      (Congruence.coherentAdd_respects
        (CoherentNamed.add (subtractName middle first) (subtractName last middle))
        (subtractName last first)
        (CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact left) period)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact right) period))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (left + right)) period)
        (coherentSub_add first middle last) product)

namespace Observation

/-- A supplied endpoint view is the exact original index transport of the same complete source observation.

The proposition identifies the entire retained prefix, completed head and
raw and normalized fold caches; it supplies no new source reading.
-/
@[expose] def Cast {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase other : Direction parameter} (same : phase = other)
    (actual : Observation canonical period phase) (view : Observation canonical period other) : Prop :=
  view = actual.cast same

/-- The original opaque cast is identity at the exact same endpoint index. -/
private theorem cast_rfl_proof {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (actual : Observation canonical period phase) : actual.cast rfl = actual := rfl

/-- Identity endpoint transport retains the same complete prefix, head and raw and normalized fold caches. -/
theorem cast_rfl {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (actual : Observation canonical period phase) : actual.cast rfl = actual :=
  cast_rfl_proof actual

end Observation

namespace Observation

open Purelib.Data renaming Vector → VectorData

/-- Adopt the complete original endpoint observation from its already retained prefix, head and two folds.

Each equation identifies an actual original construction: the head is the
same prefix program output, the raw pair folds its exhaustive source word,
and the normalized pair uses the same included-cut and period convention.
The adopter builds only the original typed tuple; it runs no source,
Prefix, program, output or fold factory and assumes no angular reading.
-/
def ofCaches {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (initial : Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initial.program.output) (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = ofFolds initial.quadrant initial.time raw period) : Observation canonical period phase :=
  ⟨initial, head, headOriginal, raw, rawOutput, rawGeometric, fold, foldOriginal⟩

/-- Exact cache adoption is the complete original endpoint structure with every supplied proof and value retained. -/
private theorem ofCaches_original_proof {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (initial : Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initial.program.output) (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = ofFolds initial.quadrant initial.time raw period) :
    ofCaches initial head headOriginal raw rawOutput rawGeometric fold foldOriginal =
      ⟨initial, head, headOriginal, raw, rawOutput, rawGeometric, fold, foldOriginal⟩ := rfl

/-- Exact cache adoption is the complete original endpoint structure with every supplied proof and value retained. -/
theorem ofCaches_original {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (initial : Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initial.program.output) (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = ofFolds initial.quadrant initial.time raw period) :
    ofCaches initial head headOriginal raw rawOutput rawGeometric fold foldOriginal =
      ⟨initial, head, headOriginal, raw, rawOutput, rawGeometric, fold, foldOriginal⟩ :=
  ofCaches_original_proof initial head headOriginal raw rawOutput rawGeometric fold foldOriginal

/-- Every original endpoint cache reader returns its same supplied prefix, head, raw pair and normalized pair. -/
private theorem ofCaches_readback_proof {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (initial : Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initial.program.output) (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = ofFolds initial.quadrant initial.time raw period) :
    let actual := ofCaches initial head headOriginal raw rawOutput rawGeometric fold foldOriginal
    actual.initial = initial ∧ actual.head = head ∧ actual.raw = raw ∧ actual.fold = fold :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Every original endpoint cache reader returns its same supplied prefix, head, raw pair and normalized pair. -/
theorem ofCaches_readback {canonical : Source parameter} {period : CoherentNamed × GeometricApproximation}
    {phase : Direction parameter} (initial : Prefix canonical phase) (head : CoherentNamed)
    (headOriginal : head = initial.program.output) (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((occurrences initial.quadrant).map (program canonical initial.program)))
    (fold : CoherentNamed × GeometricApproximation)
    (foldOriginal : fold = ofFolds initial.quadrant initial.time raw period) :
    let actual := ofCaches initial head headOriginal raw rawOutput rawGeometric fold foldOriginal
    actual.initial = initial ∧ actual.head = head ∧ actual.raw = raw ∧ actual.fold = fold :=
  ofCaches_readback_proof initial head headOriginal raw rawOutput rawGeometric fold foldOriginal

/-- Construct one genuine endpoint prefix and retain its completed head and both original endpoint folds.

The supplied quarter heads and period remain shared caches. Only this
endpoint's missing prefix, head, raw fold and included-cut normalized fold
are materialized; their original constructor identities form the result.
-/
def prepare (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (phase : Direction parameter) : Observation canonical period phase :=
  let initial := Prefix.ofDirection canonical phase
  let head := initial.program.output
  let raw := folds canonical initial.quadrant initial.program quarterHeads head
  let normalized := ofFolds initial.quadrant initial.time raw period
  ofCaches initial head rfl raw
    (folds_output canonical initial.quadrant initial.program quarterHeads head quartersOriginal rfl)
    (folds_geometric canonical initial.quadrant initial.program quarterHeads head) normalized rfl

end Observation

/-- Subtracting two actual readings with the same endpoint anchors leaves their signed period-coefficient difference.

The operational endpoint residual cancels against its own negation. Both
retained scalar coefficients remain signed, and no source or winding
identification is supplied to this arithmetic operation.
-/
def differenceAnchored (first last period : CoherentNamed) (left right : Canonical) :
    NamedEquivalent
      (subtractName
        (CoherentNamed.add (subtractName last first)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact left) period))
        (CoherentNamed.add (subtractName last first)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact right) period))).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (left + -right)) period).name := by
  let leftReading := CoherentNamed.add (subtractName last first)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact left) period)
  let rightReading := CoherentNamed.add (subtractName last first)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact right) period)
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact (left + -right)) period
  have reverse := reverseAnchored first last period right
  have swapped := Congruence.coherentAdd_respects leftReading leftReading
    (CoherentNamed.neg rightReading)
    (CoherentNamed.add (subtractName first last)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (-right)) period))
    (NamedEquivalent.refl leftReading.name) reverse
  have joined := joinedAnchored first last first period left (-right)
  have zero : NamedEquivalent (subtractName first first).name
      (CoherentNamed.Coherence.exact 0).name := Neg.coherentAdd_neg_right first
  have cancel := Congruence.coherentAdd_respects (subtractName first first)
    (CoherentNamed.Coherence.exact 0) increment increment zero (NamedEquivalent.refl increment.name)
  exact swapped.trans (joined.trans (cancel.trans (Add.coherentAdd_zero_left increment)))

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Riemann.Periods
open Purelib.Integration.Program

variable {parameter : Rational}

/-- Two independent prefixes at the same direction have a genuine shared-primitive discrepancy bound. -/
private theorem sample_sub_le (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstPhase lastPhase : Direction parameter) (same : firstPhase = lastPhase)
    (first : Observation canonical periodFold firstPhase) (last : Observation canonical periodFold lastPhase)
    (stage : Nat) :
    Norm.Basic.normSq (first.fold.2.sample stage - last.fold.2.sample stage) ≤
      quarterRadius (2 *
        (4 * ((first.initial.time - 0) ^ 2 * (canonical.programs first.initial.quadrant).errorScale +
          first.initial.program.errorScale) +
        4 * ((last.initial.time - 0) ^ 2 * (canonical.programs last.initial.quadrant).errorScale +
          last.initial.program.errorScale))) stage := by
  let cache := period.stage stage
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 := by
    have actual := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) radius
    exact (show radius = radius + 0 by ring1).trans_lt actual
  have positive : 0 < radius + 1 :=
    (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  let prepared := CertifiedProgram.Program.Prepared.ofCache period stage cache rfl (radius + 1) positive fine
  let primitive := Primitive.ofPrepared canonical period periodOriginal prepared
  have periodSample : periodFold.2.sample prepared.index = prepared.cache.sample := by
    change periodFold.2.sample stage = (period.stage stage).sample
    rewrite [periodGeometricOriginal]
    exact ((congrArg (fun original : CertifiedProgram.Program periodOperations => (original.stage stage).sample)
      periodOriginal).trans (canonical.periodProgram_sample stage)).symm
  have firstPaid := point_sample_le canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
    ⟨firstPhase.value.re, firstPhase.value.im⟩ first.initial.quadrant first.initial.contains
    first.initial.point_nonzero first.initial.time first.initial.parameter_eq
    first.initial.prepared first.initial.program first.initial.admitted first.raw periodFold first.fold
    first.raw_geometric periodSample first.fold_eq
  have lastPaid := point_sample_le canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
    ⟨lastPhase.value.re, lastPhase.value.im⟩ last.initial.quadrant last.initial.contains
    last.initial.point_nonzero last.initial.time last.initial.parameter_eq
    last.initial.prepared last.initial.program last.initial.admitted last.raw periodFold last.fold
    last.raw_geometric periodSample last.fold_eq
  have samePoint : (⟨firstPhase.value.re, firstPhase.value.im⟩ : Point Rational) =
      ⟨lastPhase.value.re, lastPhase.value.im⟩ :=
    congrArg (fun phase : Direction parameter => (⟨phase.value.re, phase.value.im⟩ : Point Rational)) same
  rewrite [← samePoint] at lastPaid
  change Norm.Basic.normSq (Primitive.pointValue primitive.2 prepared
    ⟨firstPhase.value.re, firstPhase.value.im⟩ - first.fold.2.sample stage) ≤ _ at firstPaid
  change Norm.Basic.normSq (Primitive.pointValue primitive.2 prepared
    ⟨firstPhase.value.re, firstPhase.value.im⟩ - last.fold.2.sample stage) ≤ _ at lastPaid
  have indexOriginal : prepared.index = stage := rfl
  rewrite [indexOriginal] at firstPaid lastPaid
  have reverseFirst := (Norm.Bounds.normSq_sub_symm (first.fold.2.sample stage)
    (Primitive.pointValue primitive.2 prepared ⟨firstPhase.value.re, firstPhase.value.im⟩)).trans_le firstPaid
  have paid := (Norm.Bounds.normSq_sub_le_via (first.fold.2.sample stage)
    (Primitive.pointValue primitive.2 prepared ⟨firstPhase.value.re, firstPhase.value.im⟩)
    (last.fold.2.sample stage)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct reverseFirst lastPaid) (by decide : (0 : Rational) ≤ 2))
  exact paid.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- The two prefix sample allowances are nonnegative on their original scalar bounds. -/
private theorem discrepancy_allowance_nonnegative
    (firstTime firstKernel firstError lastTime lastKernel lastError : Rational)
    (firstKernelNonnegative : 0 ≤ firstKernel) (firstErrorNonnegative : 0 ≤ firstError)
    (lastKernelNonnegative : 0 ≤ lastKernel) (lastErrorNonnegative : 0 ≤ lastError) :
    0 ≤ 2 * (4 * ((firstTime - 0) ^ 2 * firstKernel + firstError) +
      4 * ((lastTime - 0) ^ 2 * lastKernel + lastError)) := by
  have addNonnegative (left right : Rational) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
      0 ≤ left + right :=
    (Purelib.Data.Rat.Fraction.Field.zero_add (0 : Rational)).symm.trans_le
      (Arithmetic.add_le_add_direct leftNonnegative rightNonnegative)
  have scaleNonnegative (time kernel error : Rational) (kernelNonnegative : 0 ≤ kernel)
      (errorNonnegative : 0 ≤ error) :
      0 ≤ 4 * ((time - 0) ^ 2 * kernel + error) := by
    have weighted : 0 ≤ (time - 0) ^ 2 * kernel :=
      Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (time - 0)) kernelNonnegative
    exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (addNonnegative ((time - 0) ^ 2 * kernel) error weighted errorNonnegative)
  have first := scaleNonnegative firstTime firstKernel firstError firstKernelNonnegative firstErrorNonnegative
  have last := scaleNonnegative lastTime lastKernel lastError lastKernelNonnegative lastErrorNonnegative
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (addNonnegative _ _ first last)

/-- Compare two independently retained endpoint observations through their actual shared canonical primitive.

Each original prefix supplies its own preparation and admission. Their
actual direction identity identifies the primitive point; the finite
sample bounds derive equality of the two complete normalized source folds.
The saved output-to-geometry controllers remain inputs, so no prefix,
head, source fold, period or completed comparison is prepared again.
-/
def equivalent_ofComparisons (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (firstPhase lastPhase : Direction parameter) (same : firstPhase = lastPhase)
    (first : Observation canonical periodFold firstPhase) (last : Observation canonical periodFold lastPhase)
    (firstCompared : NamedEquivalent first.fold.1.name (PeriodMatrix.geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (PeriodMatrix.geometricNamed last.fold.2).name) :
    NamedEquivalent first.fold.1.name last.fold.1.name := by
  let firstScale := 4 * ((first.initial.time - 0) ^ 2 *
    (canonical.programs first.initial.quadrant).errorScale + first.initial.program.errorScale)
  let lastScale := 4 * ((last.initial.time - 0) ^ 2 *
    (canonical.programs last.initial.quadrant).errorScale + last.initial.program.errorScale)
  have nonnegative : 0 ≤ 2 * (firstScale + lastScale) :=
    discrepancy_allowance_nonnegative first.initial.time (canonical.programs first.initial.quadrant).errorScale
      first.initial.program.errorScale last.initial.time (canonical.programs last.initial.quadrant).errorScale
      last.initial.program.errorScale (canonical.programs first.initial.quadrant).errorScale_nonneg
      first.initial.program.errorScale_nonneg (canonical.programs last.initial.quadrant).errorScale_nonneg
      last.initial.program.errorScale_nonneg
  have sampleBound (stage : Nat) :
      Norm.Basic.normSq (first.fold.2.sample stage - last.fold.2.sample stage) ≤
        quarterRadius (2 * (firstScale + lastScale)) stage :=
    sample_sub_le canonical period periodOriginal periodFold periodGeometricOriginal firstPhase lastPhase same
      first last stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close first.fold.2 last.fold.2
    (2 * (firstScale + lastScale)) nonnegative sampleBound
  exact firstCompared.trans (compared.trans lastCompared.symm)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

end

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Algebra

/-- Consecutive completed endpoint readings cancel their shared anchor and add their actual signed coefficients.

The supplied output comparison and both completed source controllers stay
retained. Operational arithmetic changes only their expression grouping;
no source observation, scanner or desired whole-reading relation is built
or accepted as an input.
-/
def joined (first middle last period left right output : CoherentNamed) (leftCount rightCount : Int)
    (outputOriginal : NamedEquivalent output.name (CoherentNamed.add left right).name)
    (leftReading : Reading left first middle period leftCount)
    (rightReading : Reading right middle last period rightCount) :
    Reading output first last period (leftCount + rightCount) := by
  dsimp only [Reading] at leftReading rightReading ⊢
  have count : ((leftCount + rightCount : Int) : Canonical) =
      (leftCount : Canonical) + (rightCount : Canonical) := Ring.IntCast.add leftCount rightCount
  rewrite [count]
  exact outputOriginal.trans
    ((Congruence.coherentAdd_respects _ _ _ _ leftReading rightReading).trans
      (joinedAnchored first middle last period (leftCount : Canonical) (rightCount : Canonical)))

/-- The shared constructor preserves the complete previous two-reading arithmetic value on every input. -/
theorem joined_original (first middle last period left right output : CoherentNamed) (leftCount rightCount : Int)
    (outputOriginal : NamedEquivalent output.name (CoherentNamed.add left right).name)
    (leftReading : Reading left first middle period leftCount)
    (rightReading : Reading right middle last period rightCount) :
    joined first middle last period left right output leftCount rightCount outputOriginal leftReading rightReading =
      (by
        dsimp only [Reading] at leftReading rightReading ⊢
        have count : ((leftCount + rightCount : Int) : Canonical) =
            (leftCount : Canonical) + (rightCount : Canonical) := Ring.IntCast.add leftCount rightCount
        rewrite [count]
        exact outputOriginal.trans
          ((Congruence.coherentAdd_respects _ _ _ _ leftReading rightReading).trans
            (joinedAnchored first middle last period (leftCount : Canonical) (rightCount : Canonical)))) := by
  exact Eq.trans rfl rfl

/-- The empty original source fold reads the unchanged endpoint and signed coefficient zero. -/
def empty (anchor period : CoherentNamed) :
    Reading (CoherentNamed.Coherence.exact 0) anchor anchor period 0 := by
  dsimp only [Reading]
  rewrite [Ring.IntCast.cast_zero]
  change NamedEquivalent (CoherentNamed.Coherence.exact 0).name
    (CoherentNamed.add (CoherentNamed.add anchor (CoherentNamed.neg anchor))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (0 : Canonical)) period)).name
  exact ((Congruence.coherentAdd_respects
    (CoherentNamed.add anchor (CoherentNamed.neg anchor)) (CoherentNamed.Coherence.exact 0)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (0 : Canonical)) period) (CoherentNamed.Coherence.exact 0)
    (Neg.coherentAdd_neg_right anchor) (Mul.coherentMul_zero_left period)).trans
      (Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 0))).symm

universe u v

/-- Construct only missing proper-tail output and count summaries from the same retained endpoint controllers. -/
private def properTails {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (anchor : Vertex → CoherentNamed) (period : CoherentNamed)
    (outputs : ∀ {first last}, Step first last → CoherentNamed)
    (counts : ∀ {first last}, Step first last → Int)
    (readings : ∀ {first last} (step : Step first last),
      Reading (outputs step) (anchor first) (anchor last) period (counts step)) :
    {first : Vertex} → {vertices : List Vertex} → (path : List.Path Step Included first vertices) →
      (last : Vertex) → path.terminal = last →
      (output : {value : CoherentNamed // value = Sum.sumList (path.readSteps outputs)}) ×
      (count : {value : Int // value = (path.readSteps counts).foldr Int.add 0}) ×
      Reading output.val (anchor first) (anchor last) period count.val
  | _, _, .nil first _, _, same =>
      same ▸ ⟨⟨CoherentNamed.Coherence.exact 0, rfl⟩, ⟨⟨0, rfl⟩, empty (anchor first) period⟩⟩
  | _, _, @List.Path.cons _ _ _ first middle _ step tail, last, same =>
      let retained := properTails anchor period outputs counts readings tail last same
      let headOutput := outputs step
      let headCount := counts step
      let headReading := readings step
      let output := CoherentNamed.add headOutput retained.1.val
      let count := headCount + retained.2.1.val
      have outputOriginal : output = Sum.sumList ((List.Path.cons step tail).readSteps outputs) :=
        congrArg (CoherentNamed.add headOutput) retained.1.property
      have countOriginal : count = ((List.Path.cons step tail).readSteps counts).foldr Int.add 0 :=
        congrArg (Int.add headCount) retained.2.1.property
      let compared := joined (anchor first) (anchor middle) (anchor last) period
        headOutput retained.1.val output headCount retained.2.1.val (NamedEquivalent.refl _)
        headReading retained.2.2
      ⟨⟨output, outputOriginal⟩, ⟨⟨count, countOriginal⟩, compared⟩⟩

/-- Adopt a saved whole output against one retained terminal without rereading suffix endpoints or observations. -/
private def pathTo {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (anchor : Vertex → CoherentNamed) (period : CoherentNamed)
    (outputs : ∀ {first last}, Step first last → CoherentNamed)
    (counts : ∀ {first last}, Step first last → Int)
    (readings : ∀ {first last} (step : Step first last),
      Reading (outputs step) (anchor first) (anchor last) period (counts step)) :
    {first : Vertex} → {vertices : List Vertex} → (path : List.Path Step Included first vertices) →
      (last : Vertex) → path.terminal = last → (output : CoherentNamed) →
      output = Sum.sumList (path.readSteps outputs) →
      Reading output (anchor first) (anchor last) period ((path.readSteps counts).foldr Int.add 0)
  | _, _, .nil first _, _, same, output, outputOriginal =>
      same ▸
        let outputCompared : NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
          Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent output.name target.name)
            (NamedEquivalent.refl output.name) outputOriginal
        outputCompared.trans (empty (anchor first) period)
  | _, _, @List.Path.cons _ _ _ first middle _ step tail, last, same, output, outputOriginal =>
      let retained := properTails anchor period outputs counts readings tail last same
      let headOutput := outputs step
      let headCount := counts step
      let headReading := readings step
      have actualOutput : output = CoherentNamed.add headOutput retained.1.val :=
        outputOriginal.trans (congrArg (CoherentNamed.add headOutput) retained.1.property).symm
      have actualCount : headCount + retained.2.1.val =
          ((List.Path.cons step tail).readSteps counts).foldr Int.add 0 :=
        congrArg (Int.add headCount) retained.2.1.property
      let outputCompared : NamedEquivalent output.name (CoherentNamed.add headOutput retained.1.val).name :=
        Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent output.name target.name)
          (NamedEquivalent.refl output.name) actualOutput
      let compared := joined (anchor first) (anchor middle) (anchor last) period
        headOutput retained.1.val output headCount retained.2.1.val outputCompared headReading retained.2.2
      Eq.ndrec (motive := fun count : Int => Reading output (anchor first) (anchor last) period count)
        compared actualCount

/-- Telescope genuine completed endpoint readings along the same ordered original path.

Each source chunk retains its own output, independently derived signed
coefficient and completed comparison controller. The supplied path gives
actual shared-anchor incidence, including signed, repeated and empty
occurrences. Its saved whole output is adopted; only missing proper-tail
summaries and arithmetic comparisons are constructed. Inner programme
lengths may differ, and the original terminal is read once.
-/
def path_ofObservations {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (anchor : Vertex → CoherentNamed) (period : CoherentNamed)
    (outputs : ∀ {first last}, Step first last → CoherentNamed)
    (counts : ∀ {first last}, Step first last → Int)
    (readings : ∀ {first last} (step : Step first last),
      Reading (outputs step) (anchor first) (anchor last) period (counts step))
    {first : Vertex} {vertices : List Vertex} (path : List.Path Step Included first vertices)
    (output : CoherentNamed) (outputOriginal : output = Sum.sumList (path.readSteps outputs)) :
    Reading output (anchor first) (anchor path.terminal) period ((path.readSteps counts).foldr Int.add 0) :=
  let last := path.terminal
  pathTo anchor period outputs counts readings path last rfl output outputOriginal

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

end

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

open Purelib.Data
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive

universe u v

/-- Fold the original proper tail against retained occurrence anchors and independently supplied count entries. -/
private def indexedProperTails {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (period : CoherentNamed) (outputs : ∀ {first last}, Step first last → CoherentNamed) :
    {first : Vertex} → {vertices : List Vertex} → (path : List.Path Step Included first vertices) →
    (anchors : Fin (vertices.length + 1) → CoherentNamed) → (counts : Fin vertices.length → Int) →
    (readings : ∀ index, Reading (outputs (path.step index)) (anchors index.castSucc) (anchors index.succ)
      period (counts index)) → (firstAnchor lastAnchor : CoherentNamed) →
    firstAnchor = anchors ⟨0, Nat.succ_pos vertices.length⟩ → lastAnchor = anchors (Fin.last vertices.length) →
    (output : {value : CoherentNamed // value = Sum.sumList (path.readSteps outputs)}) ×
    (count : {value : Int // value = (List.ofFn counts).foldr Int.add 0}) ×
    Reading output.val firstAnchor lastAnchor period count.val
  | _, _, .nil _ _, _, _, _, firstAnchor, lastAnchor, firstOriginal, lastOriginal =>
      let same : firstAnchor = lastAnchor := firstOriginal.trans lastOriginal.symm
      let compared := Eq.ndrec (motive := fun endpoint : CoherentNamed =>
        Reading (CoherentNamed.Coherence.exact 0) firstAnchor endpoint period 0) (empty firstAnchor period) same
      ⟨⟨CoherentNamed.Coherence.exact 0, rfl⟩, ⟨⟨0, rfl⟩, compared⟩⟩
  | _, _, @List.Path.cons _ _ _ first middle remaining step tail,
      anchors, counts, readings, firstAnchor, lastAnchor, firstOriginal, lastOriginal =>
      let headIndex : Fin (remaining.length + 1) := ⟨0, Nat.succ_pos remaining.length⟩
      let middleAnchor := anchors headIndex.succ
      let tailAnchors := fun index : Fin (remaining.length + 1) => anchors index.succ
      let tailCounts := fun index : Fin remaining.length => counts index.succ
      let tailReadings := fun index : Fin remaining.length => readings index.succ
      let retained := indexedProperTails period outputs tail tailAnchors tailCounts tailReadings
        middleAnchor lastAnchor rfl lastOriginal
      let headOutput := outputs step
      let headCount := counts headIndex
      let headReading := Eq.ndrec (motive := fun endpoint : CoherentNamed =>
        Reading headOutput endpoint middleAnchor period headCount) (readings headIndex) firstOriginal.symm
      let output := CoherentNamed.add headOutput retained.1.val
      let count := headCount + retained.2.1.val
      have outputOriginal : output = Sum.sumList ((List.Path.cons step tail).readSteps outputs) :=
        congrArg (CoherentNamed.add headOutput) retained.1.property
      have countOrder : (List.ofFn counts).foldr Int.add 0 =
          headCount + (List.ofFn tailCounts).foldr Int.add 0 := by
        rewrite [List.OfFn.Basic.ofFn_succ]
        rfl
      have countOriginal : count = (List.ofFn counts).foldr Int.add 0 :=
        (congrArg (Int.add headCount) retained.2.1.property).trans countOrder.symm
      let compared := joined firstAnchor middleAnchor lastAnchor period headOutput retained.1.val output
        headCount retained.2.1.val (NamedEquivalent.refl output.name) headReading retained.2.2
      ⟨⟨output, outputOriginal⟩, ⟨⟨count, countOriginal⟩, compared⟩⟩

/-- Adopt the saved whole output and retain the computed integer while following the same original cons spine. -/
private def indexedPathTo {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (period : CoherentNamed) (outputs : ∀ {first last}, Step first last → CoherentNamed) :
    {first : Vertex} → {vertices : List Vertex} → (path : List.Path Step Included first vertices) →
    (anchors : Fin (vertices.length + 1) → CoherentNamed) → (counts : Fin vertices.length → Int) →
    (readings : ∀ index, Reading (outputs (path.step index)) (anchors index.castSucc) (anchors index.succ)
      period (counts index)) → (firstAnchor lastAnchor : CoherentNamed) →
    firstAnchor = anchors ⟨0, Nat.succ_pos vertices.length⟩ → lastAnchor = anchors (Fin.last vertices.length) →
    (output : CoherentNamed) → output = Sum.sumList (path.readSteps outputs) →
    (count : {value : Int // value = (List.ofFn counts).foldr Int.add 0}) ×
    Reading output firstAnchor lastAnchor period count.val
  | _, _, .nil _ _, _, _, _, firstAnchor, lastAnchor, firstOriginal, lastOriginal, output, outputOriginal =>
      let same : firstAnchor = lastAnchor := firstOriginal.trans lastOriginal.symm
      let emptyCompared := Eq.ndrec (motive := fun endpoint : CoherentNamed =>
        Reading (CoherentNamed.Coherence.exact 0) firstAnchor endpoint period 0) (empty firstAnchor period) same
      let outputCompared : NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
        Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent output.name target.name)
          (NamedEquivalent.refl output.name) outputOriginal
      ⟨⟨0, rfl⟩, outputCompared.trans emptyCompared⟩
  | _, _, @List.Path.cons _ _ _ first middle remaining step tail,
      anchors, counts, readings, firstAnchor, lastAnchor, firstOriginal, lastOriginal, output, outputOriginal =>
      let headIndex : Fin (remaining.length + 1) := ⟨0, Nat.succ_pos remaining.length⟩
      let middleAnchor := anchors headIndex.succ
      let tailAnchors := fun index : Fin (remaining.length + 1) => anchors index.succ
      let tailCounts := fun index : Fin remaining.length => counts index.succ
      let tailReadings := fun index : Fin remaining.length => readings index.succ
      let retained := indexedProperTails period outputs tail tailAnchors tailCounts tailReadings
        middleAnchor lastAnchor rfl lastOriginal
      let headOutput := outputs step
      let headCount := counts headIndex
      let headReading := Eq.ndrec (motive := fun endpoint : CoherentNamed =>
        Reading headOutput endpoint middleAnchor period headCount) (readings headIndex) firstOriginal.symm
      have actualOutput : output = CoherentNamed.add headOutput retained.1.val :=
        outputOriginal.trans (congrArg (CoherentNamed.add headOutput) retained.1.property).symm
      let outputCompared : NamedEquivalent output.name (CoherentNamed.add headOutput retained.1.val).name :=
        Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent output.name target.name)
          (NamedEquivalent.refl output.name) actualOutput
      let count := headCount + retained.2.1.val
      have countOrder : (List.ofFn counts).foldr Int.add 0 =
          headCount + (List.ofFn tailCounts).foldr Int.add 0 := by
        rewrite [List.OfFn.Basic.ofFn_succ]
        rfl
      have countOriginal : count = (List.ofFn counts).foldr Int.add 0 :=
        (congrArg (Int.add headCount) retained.2.1.property).trans countOrder.symm
      let compared := joined firstAnchor middleAnchor lastAnchor period headOutput retained.1.val output
        headCount retained.2.1.val outputCompared headReading retained.2.2
      ⟨⟨count, countOriginal⟩, compared⟩

/-- Adopt genuine occurrence-indexed endpoint readings on the same original path and retain its terminal and count.

The anchor bank records each actual occurrence, so repeated vertices may
retain distinct original observations. Per-position controllers consume
the same source-target-indexed step; their counts need not agree with any
inner programme length. The supplied whole output remains the native
source operand, including an empty path. Only missing proper-tail sums
and comparisons are built. The actual terminal is read once, and both
finite-index and original-position count orders are certified internally.
-/
def path_ofIndexedObservations {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    (period : CoherentNamed) (outputs : ∀ {first last}, Step first last → CoherentNamed)
    {first : Vertex} {vertices : List Vertex} (path : List.Path Step Included first vertices)
    (anchors : Fin (vertices.length + 1) → CoherentNamed) (counts : Fin vertices.length → Int)
    (readings : ∀ index, Reading (outputs (path.step index)) (anchors index.castSucc) (anchors index.succ)
      period (counts index))
    (output : CoherentNamed) (outputOriginal : output = Sum.sumList (path.readSteps outputs)) :
    {value : Vertex // value = path.terminal} ×
    (count : {value : Int // value = (List.ofFn counts).foldr Int.add 0 ∧
      value = (path.positions.map counts).foldr Int.add 0}) ×
    Reading output (anchors ⟨0, Nat.succ_pos vertices.length⟩) (anchors (Fin.last vertices.length)) period count.val :=
  let last := path.terminal
  let firstAnchor := anchors ⟨0, Nat.succ_pos vertices.length⟩
  let size := path.length
  let lastIndex : Fin (vertices.length + 1) := ⟨size, path.length_eq ▸ Nat.lt_succ_self size⟩
  let lastAnchor := anchors lastIndex
  have lastOriginal : lastAnchor = anchors (Fin.last vertices.length) :=
    congrArg anchors (Fin.ext path.length_eq)
  let retained := indexedPathTo period outputs path anchors counts readings firstAnchor lastAnchor rfl lastOriginal
    output outputOriginal
  have positionsOriginal : path.positions.map counts = List.ofFn counts := by
    rewrite [path.positions_eq, List.OfFn.Basic.map_ofFn]
    rfl
  have countOriginal : retained.1.val = (path.positions.map counts).foldr Int.add 0 :=
    retained.1.property.trans (congrArg (fun values : List Int => values.foldr Int.add 0) positionsOriginal).symm
  let compared := Eq.ndrec (motive := fun endpoint : CoherentNamed =>
    Reading output firstAnchor endpoint period retained.1.val) retained.2 lastOriginal
  ⟨⟨last, rfl⟩, ⟨⟨retained.1.val, retained.1.property, countOriginal⟩, compared⟩⟩

open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Read the saved phase comparison with the actual retained branch's change in winding.

The dependent path selects the same scan occurrence used by the sequential
branch. The saved whole reading and its two chronological anchors remain
the original operands. The signed winding difference is derived from the
branch's original ordered crossings, so the controller itself is reused.
-/
def ofSequential {Item : Type} {parameter : Rational} {edges : Item → PolynomialEdge}
    (scans : ∀ item, Winding.Comparison (edges item) parameter)
    {Vertex : Type u} {Step : Vertex → Vertex → Type v} {Included : Vertex → Prop}
    {first : Vertex} {vertices : List Vertex} (walk : List.Path Step Included first vertices)
    (occurrence : ∀ {start finish}, Step start finish → Item)
    {anchor : Lifted parameter} (branches : Branch.Sequential scans (walk.readSteps occurrence) anchor)
    (output firstHead lastHead period : CoherentNamed) (count : Int)
    (original : count = (walk.positions.map (fun index =>
      (scans (occurrence (walk.step index))).traversal.crossings)).foldr Int.add 0)
    (reading : Reading output firstHead lastHead period count) :
    Reading output firstHead lastHead period (branches.final.winding - anchor.winding) := by
  let crossings := fun item => (scans item).traversal.crossings
  have ordered := (walk.map_positions (fun step => crossings (occurrence step))).trans
    (walk.map_readSteps occurrence crossings).symm
  have winding := (original.trans (congrArg (fun values : List Int => values.foldr Int.add 0) ordered)).trans
    branches.winding_change_eq.symm
  exact Eq.ndrec (motive := fun count => Reading output firstHead lastHead period count) reading winding

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

end
public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Riemann.Periods
open Purelib.Integration.Program

/-- A retained positive-axis endpoint has the original zero-based canonical primitive sample bound. -/
private theorem zero_sample_le {parameter : Rational} (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (phase : Direction parameter) (initial : phase.value = ⟨1, 0⟩)
    (actual : Observation canonical periodFold phase) (stage : Nat) :
    Norm.Basic.normSq (actual.fold.2.sample stage - 0) ≤
      quarterRadius (4 * ((actual.initial.time - 0) ^ 2 *
        (canonical.programs actual.initial.quadrant).errorScale + actual.initial.program.errorScale)) stage := by
  let cache := period.stage stage
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 := by
    have paid := Arithmetic.add_lt_add_left_direct (of_decide_eq_true rfl : (0 : Rational) < 1) radius
    exact (show radius = radius + 0 by ring1).trans_lt paid
  have positive : 0 < radius + 1 := (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  let prepared := CertifiedProgram.Program.Prepared.ofCache period stage cache rfl (radius + 1) positive fine
  let primitive := Primitive.ofPrepared canonical period periodOriginal prepared
  have periodSample : periodFold.2.sample prepared.index = prepared.cache.sample := by
    change periodFold.2.sample stage = (period.stage stage).sample
    rewrite [periodGeometricOriginal]
    exact ((congrArg (fun original : CertifiedProgram.Program periodOperations => (original.stage stage).sample)
      periodOriginal).trans (canonical.periodProgram_sample stage)).symm
  have paid := point_sample_le canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
    ⟨phase.value.re, phase.value.im⟩ actual.initial.quadrant actual.initial.contains actual.initial.point_nonzero
    actual.initial.time actual.initial.parameter_eq actual.initial.prepared actual.initial.program
    actual.initial.admitted
    actual.raw periodFold actual.fold actual.raw_geometric periodSample actual.fold_eq
  have zero : Primitive.pointValue primitive.2 prepared ⟨phase.value.re, phase.value.im⟩ = 0 := by
    rewrite [initial]
    have point := Primitive.pointValue_quadrant canonical period periodOriginal prepared primitive.1
      (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
      (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
      0 ⟨1, 0⟩ (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have fraction : (Purelib.Geometry.Plane.Quadrant.unrotate 0 ⟨(1 : Rational), 0⟩).y /
        ((Purelib.Geometry.Plane.Quadrant.unrotate 0 ⟨(1 : Rational), 0⟩).x +
          (Purelib.Geometry.Plane.Quadrant.unrotate 0 ⟨(1 : Rational), 0⟩).y) = 0 := of_decide_eq_true rfl
    rewrite [fraction] at point
    exact point.trans (Primitive.branchValue_zero primitive.2 prepared)
  rewrite [zero] at paid
  exact (Norm.Bounds.normSq_sub_symm (actual.fold.2.sample stage) 0).trans_le paid

/-- A saved endpoint on the genuine positive-axis phase reads zero through its original canonical primitive.

The complete original Prefix, head, raw and included-cut endpoint folds
remain retained. A supplied completed output-to-geometric controller is
consumed directly; the geometric phase and original primitive sample
laws establish zero without rebuilding an endpoint observation.
-/
def zero_ofComparison {parameter : Rational} (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (phase : Direction parameter) (initial : phase.value = ⟨1, 0⟩)
    (actual : Observation canonical periodFold phase)
    (compared : NamedEquivalent actual.fold.1.name (PeriodMatrix.geometricNamed actual.fold.2).name) :
    NamedEquivalent actual.fold.1.name (CoherentNamed.Coherence.exact 0).name := by
  let scale := 4 * ((actual.initial.time - 0) ^ 2 *
    (canonical.programs actual.initial.quadrant).errorScale + actual.initial.program.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 4)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
        (canonical.programs actual.initial.quadrant).errorScale_nonneg) actual.initial.program.errorScale_nonneg)
  have geometric := Comparison.geometricNamed_equivalent_of_samples_close actual.fold.2
    (GeometricApproximation.exact 0) scale nonnegative (fun stage => by
      rewrite [GeometricApproximation.exact_sample]
      exact zero_sample_le canonical period periodOriginal periodFold periodGeometricOriginal
        phase initial actual stage)
  exact compared.trans (geometric.trans Geometric.Coherent.Comparison.geometricZero_equivalent_exact)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

end
public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Integration.Path
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

/-- Calibrate a genuine source reading to the original terminal output through its saved endpoint controller.

The original start output is operationally calibrated to the actual first
potential. The retained source reading and completed FTC determine the
terminal output with its computed signed period coefficient. Both
controllers and the initial calibration remain operands; no exponential
identity or desired terminal discrepancy is supplied.
-/
def finish_ofComparisons (head first last period start finish : CoherentNamed) (count : Int)
    (reading : Reading head first last period count)
    (endpoint : NamedEquivalent head.name (subtractName finish start).name)
    (initial : NamedEquivalent start.name first.name) :
    Reading finish (CoherentNamed.Coherence.exact 0) last period count := by
  let increment := CoherentNamed.mul
    (CoherentNamed.Coherence.exact (count : Purelib.Data.Gaussian.Basic.Canonical)) period
  let residual := subtractName last first
  let negative := CoherentNamed.neg first
  let zero := CoherentNamed.Coherence.exact 0
  have reconstructed := Primitive.PrimitivePath.reconstructComparison start finish head
    (endpoint.trans (Add.coherentAdd_comm finish (CoherentNamed.neg start)))
  have source := Congruence.coherentAdd_respects start first head (CoherentNamed.add residual increment)
    initial reading
  have order := (Congruence.coherentAdd_respects first first residual (CoherentNamed.add negative last)
    (NamedEquivalent.refl first.name) (Add.coherentAdd_comm last negative)).trans
      (Add.coherentAdd_assoc first negative last).symm
  have cancel := (Congruence.coherentAdd_respects (CoherentNamed.add first negative) zero last last
    (Neg.coherentAdd_neg_right first) (NamedEquivalent.refl last.name)).trans
      (Add.coherentAdd_zero_left last)
  have finish := Congruence.coherentAdd_respects (CoherentNamed.add first residual) last increment increment
    (order.trans cancel) (NamedEquivalent.refl increment.name)
  have negativeZero : NamedEquivalent (CoherentNamed.neg zero).name zero.name := Neg.exactNeg 0
  have zeroResidual := (Congruence.coherentAdd_respects last last (CoherentNamed.neg zero) zero
    (NamedEquivalent.refl last.name) negativeZero).trans (Add.coherentAdd_zero_right last)
  have absolute := Congruence.coherentAdd_respects last (subtractName last zero) increment increment
    zeroResidual.symm (NamedEquivalent.refl increment.name)
  exact reconstructed.symm.trans
    (source.trans ((Add.coherentAdd_assoc first residual increment).symm.trans (finish.trans absolute)))

/-- Continue a retained initial endpoint reading through the genuine saved source increment.

The initial branch already carries its signed period coefficient. Its
completed controller, the new source reading and the actual endpoint FTC
derive the terminal reading with the sum of both integers. The shared
potential cancels without preparing either source or either endpoint.
-/
def continue_ofComparisons (head first last period start finish : CoherentNamed)
    (initialCount count : Int)
    (initial : Reading start (CoherentNamed.Coherence.exact 0) first period initialCount)
    (reading : Reading head first last period count)
    (endpoint : NamedEquivalent head.name (subtractName finish start).name) :
    Reading finish (CoherentNamed.Coherence.exact 0) last period (initialCount + count) :=
  joined (CoherentNamed.Coherence.exact 0) first last period start head finish initialCount count
    (Primitive.PrimitivePath.reconstructComparison start finish head
      (endpoint.trans (Add.coherentAdd_comm finish (CoherentNamed.neg start)))).symm initial reading

/-- Add a retained integer-period increment to the same completed endpoint reading.

The original head, both endpoint anchors and the supplied operational
controller remain operands. Finite distributivity and the actual signed
integer cast derive the new coefficient; no geometric count is assumed
or selected by this arithmetic operation.
-/
def addPeriod (head first last period : CoherentNamed) (count increment : Int)
    (reading : Reading head first last period count) :
    Reading (CoherentNamed.add head
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (increment : Canonical)) period))
      first last period (count + increment) := by
  dsimp only [Reading] at reading ⊢
  have countOriginal : ((count + increment : Int) : Canonical) =
      (count : Canonical) + (increment : Canonical) := Ring.IntCast.add count increment
  rewrite [countOriginal]
  let residual := subtractName last first
  let left := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period
  let right := CoherentNamed.mul (CoherentNamed.Coherence.exact (increment : Canonical)) period
  have product := (Distributive.coherentAdd_mul_right
    (CoherentNamed.Coherence.exact (count : Canonical))
    (CoherentNamed.Coherence.exact (increment : Canonical)) period).symm.trans
      (Product.Congruence.coherentMul_respects
        (CoherentNamed.add (CoherentNamed.Coherence.exact (count : Canonical))
          (CoherentNamed.Coherence.exact (increment : Canonical)))
        (CoherentNamed.Coherence.exact ((count : Canonical) + (increment : Canonical))) period period
        (Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic.exact_add
          (count : Canonical) (increment : Canonical)) (NamedEquivalent.refl period.name))
  exact (Congruence.coherentAdd_respects head (CoherentNamed.add residual left) right right
    reading (NamedEquivalent.refl right.name)).trans
      ((Add.coherentAdd_assoc residual left right).trans
        (Congruence.coherentAdd_respects residual residual (CoherentNamed.add left right)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact
            ((count : Canonical) + (increment : Canonical))) period)
          (NamedEquivalent.refl residual.name) product))

/-- Negate a supplied scalar endpoint expression through its actual retained negative head.

The supplied factory equation retains the original negative channel. The
same endpoint order and comparison factors determine the negated scalar
coefficient.
-/
private def negate_coefficient (head first last period negativeHead : CoherentNamed) (coefficient : Canonical)
    (negativeOriginal : negativeHead = CoherentNamed.neg head)
    (reading : NamedEquivalent head.name (CoherentNamed.add (subtractName last first)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact coefficient) period)).name) :
    NamedEquivalent negativeHead.name
      (CoherentNamed.add (subtractName (CoherentNamed.neg last) (CoherentNamed.neg first))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (-coefficient)) period)).name := by
  let residual := subtractName last first
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact coefficient) period
  have endpoints : NamedEquivalent (CoherentNamed.neg residual).name
      (subtractName (CoherentNamed.neg last) (CoherentNamed.neg first)).name :=
    (coherentNeg_add last (CoherentNamed.neg first)).symm
  have product := (Mul.coherentNeg_mul (CoherentNamed.Coherence.exact coefficient) period).symm.trans
    (Product.Congruence.coherentMul_respects
      (CoherentNamed.neg (CoherentNamed.Coherence.exact coefficient))
      (CoherentNamed.Coherence.exact (-coefficient)) period period
      (Neg.exactNeg coefficient) (NamedEquivalent.refl period.name))
  exact (coherentNeg_respects_ofCaches head (CoherentNamed.add residual increment)
    negativeHead (CoherentNamed.neg (CoherentNamed.add residual increment)) negativeOriginal rfl reading).trans
    ((coherentNeg_add residual increment).symm.trans
      (Congruence.coherentAdd_respects (CoherentNamed.neg residual)
        (subtractName (CoherentNamed.neg last) (CoherentNamed.neg first)) (CoherentNamed.neg increment)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (-coefficient)) period)
        endpoints product))

/-- Negate the saved head and both anchors while preserving their chronological order.

The retained controller determines the negated signed coefficient. Both
original endpoint observations stay in the same order under simultaneous
negation; the operation constructs no path, scan, source or observation.
-/
def negate (head first last period : CoherentNamed) (count : Int)
    (reading : Reading head first last period count) :
    Reading (CoherentNamed.neg head) (CoherentNamed.neg first) (CoherentNamed.neg last) period (-count) := by
  dsimp only [Reading] at reading ⊢
  have countOriginal : ((-count : Int) : Canonical) = -(count : Canonical) := Ring.IntCast.neg count
  rewrite [countOriginal]
  exact negate_coefficient head first last period (CoherentNamed.neg head) (count : Canonical) rfl reading

/-- Negate an actual reading through its same retained negative source head.

The supplied head has its genuine original negation equation. Both
endpoint anchors keep their chronological order, the signed coefficient
negates, and the original comparison factors retain their association.
No negative source head, source programme or observation is prepared.
-/
def negate_ofHead (head first last period : CoherentNamed) (count : Int)
    (negativeHead : CoherentNamed) (negativeOriginal : negativeHead = CoherentNamed.neg head)
    (reading : Reading head first last period count) :
    Reading negativeHead (CoherentNamed.neg first) (CoherentNamed.neg last) period (-count) := by
  dsimp only [Reading] at reading ⊢
  have countOriginal : ((-count : Int) : Canonical) = -(count : Canonical) := Ring.IntCast.neg count
  rewrite [countOriginal]
  exact negate_coefficient head first last period negativeHead (count : Canonical) negativeOriginal reading

/-- The original negation operation selects its same negative head and complete comparison value. -/
theorem negate_original (head first last period : CoherentNamed) (count : Int)
    (reading : Reading head first last period count) :
    negate head first last period count reading =
      negate_ofHead head first last period count (CoherentNamed.neg head) rfl reading := by rfl

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

end

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

/-- Read the signed included-positive-cut jump of an original directed canonical quarter interval. -/
@[expose] def quarterCount (entry : Purelib.Geometry.Plane.Quadrant) (first last : Rational) : Int :=
  (if entry.val = 3 then (if last = 1 then 1 else 0) else 0) -
    (if entry.val = 3 then (if first = 1 then 1 else 0) else 0)

/-- The same directed quarter cut jump scales its actual retained period sample. -/
private theorem quarterCount_scale (entry : Purelib.Geometry.Plane.Quadrant) (first last : Rational)
    (period : Canonical) : Primitive.branchCorrection period entry last -
      Primitive.branchCorrection period entry first = (quarterCount entry first last : Canonical) * period := by
  by_cases third : entry.val = 3
  · by_cases before : first = 1 <;> by_cases after : last = 1
    · simp only [quarterCount, Primitive.branchCorrection_eq, ite_eq_left third, ite_eq_left before, ite_eq_left after]
      change period - period = (0 : Canonical) * period
      ring1
    · simp only [quarterCount, Primitive.branchCorrection_eq, ite_eq_left third, ite_eq_left before, ite_eq_right after]
      change (0 : Canonical) - period = (-1 : Canonical) * period
      ring1
    · simp only [quarterCount, Primitive.branchCorrection_eq, ite_eq_left third, ite_eq_right before, ite_eq_left after]
      change period - 0 = (1 : Canonical) * period
      ring1
    · simp only [quarterCount, Primitive.branchCorrection_eq, ite_eq_left third, ite_eq_right before,
      ite_eq_right after]
      change (0 : Canonical) - 0 = (0 : Canonical) * period
      ring1
  · simp only [quarterCount, Primitive.branchCorrection_eq, ite_eq_right third]
    change (0 : Canonical) - 0 = (0 : Canonical) * period
    ring1

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Riemann.Periods
open Purelib.Integration.Program

variable {parameter : Rational}

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Rat
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Projective.Homography
open Purelib.Approximation.Gaussian
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- A weighted canonical-quarter point reads the same retained primitive and included-cut branch. -/
private theorem weighted_point_value (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Primitive.Cells)
    (cellsOriginal : ∀ entry, cells entry = canonical.preparedCell period periodOriginal prepared entry)
    (bank : Primitive.Bank cells) (bankOriginal : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) (time weight : Rational) (inside : 0 ≤ time ∧ time ≤ 1) (positive : 0 < weight)
    (point : Canonical) (pointOriginal : point =
      ⟨weight * ((canonical.curves entry).point time).re, weight * ((canonical.curves entry).point time).im⟩) :
    Primitive.pointValue bank prepared ⟨point.re, point.im⟩ = Primitive.branchValue bank prepared entry time := by
  let base : Point Rational :=
    ⟨((canonical.curves entry).point time).re, ((canonical.curves entry).point time).im⟩
  have localCoordinates : Quadrant.unrotate entry base = ⟨1 - time, time⟩ := by
    dsimp only [base]
    rewrite [canonical.curves_eq]
    exact Radial.diamondSide_local entry time
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  have nonzero : base ≠ ⟨0, 0⟩ := by
    intro zero
    have vanished := congrArg (Quadrant.unrotate entry) zero
    rewrite [localCoordinates] at vanished
    have first := congrArg Point.x vanished
    have second := congrArg Point.y vanished
    have sum := congrArg₂ (fun x y : Rational => x + y) first second
    have impossible : (1 : Rational) = 0 := (show (1 : Rational) = (1 - time) + time by ring1).trans
      (sum.trans (by rcases cases entry with rfl | rfl | rfl | rfl <;> decide))
    exact (by decide : (1 : Rational) ≠ 0) impossible
  have contains : Quadrant.Contains entry base := by
    change 0 ≤ (Quadrant.unrotate entry base).x ∧ 0 ≤ (Quadrant.unrotate entry base).y
    rewrite [localCoordinates]
    exact ⟨Arithmetic.sub_nonneg_direct inside.2, inside.1⟩
  have coordinate : (Quadrant.unrotate entry base).y /
      ((Quadrant.unrotate entry base).x + (Quadrant.unrotate entry base).y) = time := by
    rewrite [localCoordinates, show (1 : Rational) - time + time = 1 by ring1]
    change time * (1 : Rational) = time
    exact Fraction.Field.mul_one_direct time
  have original := Primitive.pointValue_quadrant canonical period periodOriginal prepared cells cellsOriginal
    bank bankOriginal entry base contains nonzero
  have scaled := Primitive.pointValue_scale canonical period periodOriginal prepared cells cellsOriginal
    bank bankOriginal base nonzero weight positive
  have pointEquation : (⟨point.re, point.im⟩ : Point Rational) = Point.Vector.scale weight base := by
    rewrite [pointOriginal]
    rfl
  rewrite [coordinate] at original
  exact (congrArg (Primitive.pointValue bank prepared) pointEquation).trans (scaled.trans original)

/-- A retained endpoint observation reads the same original primitive on any genuine positive ray representative. -/
private theorem pair_sample_le (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (cells : Primitive.Cells)
    (cellsOriginal : ∀ entry, cells entry = canonical.preparedCell period periodOriginal prepared entry)
    (bank : Primitive.Bank cells) (bankOriginal : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodSample : periodFold.2.sample prepared.index = prepared.cache.sample)
    (phase : Direction parameter) (actual : Observation canonical periodFold phase)
    (point : Pair Rational parameter) (nonzero : point ≠ 0)
    (pointOriginal : phase.value = Direction.normalizedPair point) :
    Norm.Basic.normSq (Primitive.pointValue bank prepared ⟨point.re, point.im⟩ -
      actual.fold.2.sample prepared.index) ≤
      quarterRadius (4 * ((actual.initial.time - 0) ^ 2 *
        (canonical.programs actual.initial.quadrant).errorScale + actual.initial.program.errorScale))
        prepared.index := by
  have paid := point_sample_le canonical period periodOriginal prepared cells cellsOriginal bank bankOriginal
    ⟨phase.value.re, phase.value.im⟩ actual.initial.quadrant actual.initial.contains
    actual.initial.point_nonzero actual.initial.time actual.initial.parameter_eq
    actual.initial.prepared actual.initial.program actual.initial.admitted actual.raw periodFold actual.fold
    actual.raw_geometric periodSample actual.fold_eq
  have original := Primitive.pointValue_ofPair canonical period periodOriginal prepared cells cellsOriginal
    bank bankOriginal point nonzero
  have same : (⟨phase.value.re, phase.value.im⟩ : Point Rational) =
      ⟨(Direction.ofPair point nonzero).value.re, (Direction.ofPair point nonzero).value.im⟩ :=
    congrArg (fun value : Pair Rational parameter => (⟨value.re, value.im⟩ : Point Rational)) pointOriginal
  have value := (congrArg (Primitive.pointValue bank prepared) same).trans original
  rewrite [value] at paid
  exact paid

set_option genInjectivity false in
/-- Retained canonical quadrant, interval parameters, endpoint weights and weighted points. -/
structure WeightedEndpoints where
  /-- The canonical diamond quadrant containing the weighted interval. -/
  entry : Quadrant
  /-- The starting parameter on the canonical side. -/
  startParam : Rational
  /-- The ending parameter on the canonical side. -/
  stopParam : Rational
  /-- The positive radial weight at the starting endpoint. -/
  startWeight : Rational
  /-- The positive radial weight at the ending endpoint. -/
  stopWeight : Rational
  /-- The weighted starting point. -/
  startPoint : Canonical
  /-- The weighted ending point. -/
  stopPoint : Canonical

set_option genInjectivity false in
/-- Retained homography matrix, denominator floor, tangent bound and remainder bound. -/
structure HomographyBounds where
  /-- The endpoint-weight homography matrix. -/
  matrix : Matrix2 Rational
  /-- The closed-cell denominator floor. -/
  floor : Rational
  /-- The squared derivative bound on the closed unit interval. -/
  tangentBound : Rational
  /-- The squared remainder bound on the closed unit interval. -/
  remainderBound : Rational

/-- Genuine weighted affine geometry pays the original open source against both saved endpoint observations. -/
private theorem weighted_interval_sample_le (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    (periodFold : CoherentNamed × GeometricApproximation)
    (endpoints : WeightedEndpoints)
    {curve : RationalCurve} {start stop : Rational} (part : Prepared curve start stop)
    (bounds : HomographyBounds) (program : RefinementProgram)
    (firstPhase lastPhase : Direction parameter)
    (initialObservation : Observation canonical periodFold firstPhase)
    (terminalObservation : Observation canonical periodFold lastPhase)
    (stage : Nat) :
    period = canonical.periodProgram →
    periodFold.2 = RefinementProgram.geometricSum canonical.word →
    (0 ≤ endpoints.startParam ∧ endpoints.startParam ≤ 1) →
    (0 ≤ endpoints.stopParam ∧ endpoints.stopParam ≤ 1) →
    endpoints.startPoint = ⟨endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).re,
      endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).im⟩ →
    endpoints.stopPoint = ⟨endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).re,
      endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).im⟩ →
    bounds.matrix = Parameter.endpointWeights endpoints.startWeight endpoints.stopWeight →
    0 < endpoints.startWeight → 0 < endpoints.stopWeight →
    bounds.floor = min endpoints.startWeight endpoints.stopWeight →
    bounds.tangentBound = bounds.matrix.determinant ^ 2 / bounds.floor ^ 4 →
    bounds.remainderBound = (bounds.matrix.determinant * bounds.matrix.c) ^ 2 / bounds.floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨endpoints.startPoint.re + time * (endpoints.stopPoint.re - endpoints.startPoint.re),
          endpoints.startPoint.im + time * (endpoints.stopPoint.im - endpoints.startPoint.im)⟩) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨endpoints.stopPoint.re - endpoints.startPoint.re, endpoints.stopPoint.im - endpoints.startPoint.im⟩) →
    (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    firstPhase.value = Direction.normalizedPair
      (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) →
    lastPhase.value = Direction.normalizedPair
      (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) →
    Norm.Basic.normSq (terminalObservation.fold.2.sample stage - initialObservation.fold.2.sample stage +
      (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam : Canonical) * periodFold.2.sample stage -
        (program.model stage).integralSample) ≤
      quarterRadius (2 * (4 * ((endpoints.stopParam - endpoints.startParam) ^ 2 * bounds.tangentBound *
          (canonical.programs endpoints.entry).errorScale + program.errorScale) +
        2 * (4 * ((terminalObservation.initial.time - 0) ^ 2 *
            (canonical.programs terminalObservation.initial.quadrant).errorScale +
              terminalObservation.initial.program.errorScale) +
          4 * ((initialObservation.initial.time - 0) ^ 2 *
            (canonical.programs initialObservation.initial.quadrant).errorScale +
              initialObservation.initial.program.errorScale)))) stage := by
  intro periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
  let cache := period.stage stage
  let radius := quarterRadius period.errorScale stage
  have fine : radius < radius + 1 := by
    have actual := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) radius
    exact (show radius = radius + 0 by ring1).trans_lt actual
  have positive : 0 < radius + 1 := (quarterRadius_nonneg period.errorScale_nonneg stage).trans_lt fine
  let prepared := CertifiedProgram.Program.Prepared.ofCache period stage cache rfl (radius + 1) positive fine
  let primitive := Primitive.ofPrepared canonical period periodOriginal prepared
  have periodSample : periodFold.2.sample prepared.index = prepared.cache.sample := by
    change periodFold.2.sample stage = (period.stage stage).sample
    rewrite [periodGeometricOriginal]
    exact ((congrArg (fun original : CertifiedProgram.Program periodOperations => (original.stage stage).sample)
      periodOriginal).trans (canonical.periodProgram_sample stage)).symm
  have initialPaid := pair_sample_le canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared) periodFold periodSample firstPhase
    initialObservation ⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ firstNonzero firstPhaseOriginal
  have terminalPaid := pair_sample_le canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared) periodFold periodSample lastPhase
    terminalObservation ⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ lastNonzero lastPhaseOriginal
  have sourcePaid := Primitive.weighted_interval_sample_le_of_geometry canonical period prepared
    primitive.1 primitive.2 endpoints.entry endpoints.startParam endpoints.stopParam
    endpoints.startWeight endpoints.stopWeight endpoints.startPoint endpoints.stopPoint
    part bounds.matrix bounds.floor bounds.tangentBound bounds.remainderBound program
    periodOriginal (Primitive.ofPrepared_cells canonical period periodOriginal prepared)
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
    firstInside lastInside firstOriginal lastOriginal matrixOriginal initialPositive terminalPositive
    floorOriginal tangentOriginal remainderOriginal admitted pointOriginal velocityOriginal
  have firstPoint := weighted_point_value canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
    endpoints.entry endpoints.startParam endpoints.startWeight firstInside initialPositive
    endpoints.startPoint firstOriginal
  have lastPoint := weighted_point_value canonical period periodOriginal prepared primitive.1
    (Primitive.ofPrepared_cells canonical period periodOriginal prepared) primitive.2
    (Primitive.ofPrepared_bank canonical period periodOriginal prepared)
    endpoints.entry endpoints.stopParam endpoints.stopWeight lastInside terminalPositive
    endpoints.stopPoint lastOriginal
  have increment : (primitive.2.get endpoints.entry).value.eval (⟨endpoints.stopParam, 0⟩ : Canonical) -
      (primitive.2.get endpoints.entry).value.eval (⟨endpoints.startParam, 0⟩ : Canonical) =
      Primitive.pointValue primitive.2 prepared ⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ -
        Primitive.pointValue primitive.2 prepared ⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ +
        (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam : Canonical) *
          periodFold.2.sample prepared.index := by
    rewrite [firstPoint, lastPoint, Primitive.branchValue_eq, Primitive.branchValue_eq, periodSample]
    have cut := quarterCount_scale endpoints.entry endpoints.startParam endpoints.stopParam prepared.cache.sample
    rewrite [← cut]
    ring1
  have indexOriginal : prepared.index = stage := rfl
  rewrite [indexOriginal] at initialPaid terminalPaid sourcePaid increment
  let firstError := Primitive.pointValue primitive.2 prepared ⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ -
    initialObservation.fold.2.sample stage
  let lastError := Primitive.pointValue primitive.2 prepared ⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ -
    terminalObservation.fold.2.sample stage
  let sourceError := (primitive.2.get endpoints.entry).value.eval (⟨endpoints.stopParam, 0⟩ : Canonical) -
    (primitive.2.get endpoints.entry).value.eval (⟨endpoints.startParam, 0⟩ : Canonical) -
      (program.model stage).integralSample
  have endpointsPaid := (Norm.Bounds.normSq_sub_le_two lastError firstError).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct terminalPaid initialPaid) (by decide : (0 : Rational) ≤ 2))
  have total := (Norm.Bounds.normSq_sub_le_two sourceError (lastError - firstError)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct sourcePaid endpointsPaid) (by decide : (0 : Rational) ≤ 2))
  have actual : terminalObservation.fold.2.sample stage - initialObservation.fold.2.sample stage +
      (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam : Canonical) * periodFold.2.sample stage -
      (program.model stage).integralSample = sourceError - (lastError - firstError) := by
    dsimp only [sourceError, firstError, lastError]
    rewrite [increment]
    ring1
  exact (congrArg Norm.Basic.normSq actual).trans_le (total.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1))

/-- Reuse four saved output-to-geometry controllers for an actual weighted canonical-quarter source.

The original admitted affine geometry derives the same finite sample bound
and signed endpoint/period reading. The supplied source, canonical-period,
initial-endpoint and terminal-endpoint controllers are the actual retained
values; this operation constructs none of those four factors. All original
programme, preparation, fold and output/geometric provenance remain inputs.
-/
def weighted_interval_output_equivalent_ofComparisons (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    (periodFold : CoherentNamed × GeometricApproximation)
    (endpoints : WeightedEndpoints)
    {curve : RationalCurve} {start stop : Rational} (part : Prepared curve start stop)
    (bounds : HomographyBounds) (program : RefinementProgram)
    (firstPhase lastPhase : Direction parameter)
    (initialObservation : Observation canonical periodFold firstPhase)
    (terminalObservation : Observation canonical periodFold lastPhase)
    (_quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (source : NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name)
    (canonicalSource : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name)
    (before : NamedEquivalent initialObservation.fold.1.name
      (PeriodMatrix.geometricNamed initialObservation.fold.2).name)
    (after : NamedEquivalent terminalObservation.fold.1.name
      (PeriodMatrix.geometricNamed terminalObservation.fold.2).name) :
    period = canonical.periodProgram →
    periodFold.2 = RefinementProgram.geometricSum canonical.word →
    (0 ≤ endpoints.startParam ∧ endpoints.startParam ≤ 1) →
    (0 ≤ endpoints.stopParam ∧ endpoints.stopParam ≤ 1) →
    endpoints.startPoint = ⟨endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).re,
      endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).im⟩ →
    endpoints.stopPoint = ⟨endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).re,
      endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).im⟩ →
    bounds.matrix = Parameter.endpointWeights endpoints.startWeight endpoints.stopWeight →
    0 < endpoints.startWeight → 0 < endpoints.stopWeight →
    bounds.floor = min endpoints.startWeight endpoints.stopWeight →
    bounds.tangentBound = bounds.matrix.determinant ^ 2 / bounds.floor ^ 4 →
    bounds.remainderBound = (bounds.matrix.determinant * bounds.matrix.c) ^ 2 / bounds.floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨endpoints.startPoint.re + time * (endpoints.stopPoint.re - endpoints.startPoint.re),
          endpoints.startPoint.im + time * (endpoints.stopPoint.im - endpoints.startPoint.im)⟩) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨endpoints.stopPoint.re - endpoints.startPoint.re, endpoints.stopPoint.im - endpoints.startPoint.im⟩) →
    (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    firstPhase.value = Direction.normalizedPair
      (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) →
    lastPhase.value = Direction.normalizedPair
      (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) →
    (∀ position, _quarterHeads position = (canonical.programs position).output) →
    periodFold.1 = RefinementProgram.outputSum canonical.word →
    output = program.output → geometric = program.geometric →
    Reading output initialObservation.fold.1 terminalObservation.fold.1 periodFold.1
      (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam) := by
  intro periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    _ _ _ geometricOriginal
  let factor : Canonical := (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam : Canonical)
  let product := (GeometricApproximation.exact factor).mul periodFold.2
  let difference := terminalObservation.fold.2.sub initialObservation.fold.2
  let result := difference.add product
  let scale := 2 * (4 * ((endpoints.stopParam - endpoints.startParam) ^ 2 * bounds.tangentBound *
      (canonical.programs endpoints.entry).errorScale + program.errorScale) +
    2 * (4 * ((terminalObservation.initial.time - 0) ^ 2 *
        (canonical.programs terminalObservation.initial.quadrant).errorScale +
          terminalObservation.initial.program.errorScale) +
      4 * ((initialObservation.initial.time - 0) ^ 2 *
        (canonical.programs initialObservation.initial.quadrant).errorScale +
          initialObservation.initial.program.errorScale)))
  have paid (stage : Nat) : Norm.Basic.normSq (result.sample stage - geometric.sample stage) ≤
      quarterRadius scale stage := by
    dsimp only [result, difference, product]
    rewrite [GeometricApproximation.add_sample, GeometricApproximation.sub_sample,
      GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      geometricOriginal, RefinementProgram.geometric_sample]
    exact weighted_interval_sample_le canonical period periodFold endpoints part bounds program
      firstPhase lastPhase initialObservation terminalObservation stage
      periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
      matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
      admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
  have nonnegative : 0 ≤ scale := by
    have actual := (Norm.Basic.normSq_nonneg (result.sample 0 - geometric.sample 0)).trans (paid 0)
    rewrite [quarterRadius_eq_mul_pow] at actual
    exact actual.trans_eq (by ring1)
  let subtraction := Geometric.Coherent.Comparison.coherentSub_equivalent_geometricSub
    terminalObservation.fold.1 initialObservation.fold.1
    terminalObservation.fold.2 initialObservation.fold.2 after before
  let multiplication := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
    (CoherentNamed.Coherence.exact factor) periodFold.1 (GeometricApproximation.exact factor) periodFold.2
    (Geometric.Coherent.Comparison.geometricExact_equivalent_exact factor).symm canonicalSource
  let operation := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    (Purelib.Approximation.Gaussian.Coherent.Additive.subtractName terminalObservation.fold.1 initialObservation.fold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact factor) periodFold.1)
    difference product subtraction multiplication
  let compared := Comparison.geometricNamed_equivalent_of_samples_close result geometric scale nonnegative paid
  exact source.trans (compared.symm.trans operation.symm)

/-- An admitted original affine quotient source reads both saved endpoints and its genuine quarter cut.

The actual normalized point and formal tangent equations give the weighted
quarter geometry on either original span orientation. Same-bank finite
primitive estimates derive the output comparison with both supplied
endpoint observations and their actual included-positive-cut jump. All
original programmes, heads, geometric folds and canonical period remain
input caches; no output, scanner or integer relation is assumed.
-/
def weighted_interval_output_equivalent_ofObservations (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    (periodFold : CoherentNamed × GeometricApproximation)
    (endpoints : WeightedEndpoints)
    {curve : RationalCurve} {start stop : Rational} (part : Prepared curve start stop)
    (bounds : HomographyBounds) (program : RefinementProgram)
    (firstPhase lastPhase : Direction parameter)
    (initialObservation : Observation canonical periodFold firstPhase)
    (terminalObservation : Observation canonical periodFold lastPhase)
    (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (output : CoherentNamed) (geometric : GeometricApproximation) :
    period = canonical.periodProgram →
    periodFold.2 = RefinementProgram.geometricSum canonical.word →
    (0 ≤ endpoints.startParam ∧ endpoints.startParam ≤ 1) →
    (0 ≤ endpoints.stopParam ∧ endpoints.stopParam ≤ 1) →
    endpoints.startPoint = ⟨endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).re,
      endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).im⟩ →
    endpoints.stopPoint = ⟨endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).re,
      endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).im⟩ →
    bounds.matrix = Parameter.endpointWeights endpoints.startWeight endpoints.stopWeight →
    0 < endpoints.startWeight → 0 < endpoints.stopWeight →
    bounds.floor = min endpoints.startWeight endpoints.stopWeight →
    bounds.tangentBound = bounds.matrix.determinant ^ 2 / bounds.floor ^ 4 →
    bounds.remainderBound = (bounds.matrix.determinant * bounds.matrix.c) ^ 2 / bounds.floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨endpoints.startPoint.re + time * (endpoints.stopPoint.re - endpoints.startPoint.re),
          endpoints.startPoint.im + time * (endpoints.stopPoint.im - endpoints.startPoint.im)⟩) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨endpoints.stopPoint.re - endpoints.startPoint.re, endpoints.stopPoint.im - endpoints.startPoint.im⟩) →
    (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    firstPhase.value = Direction.normalizedPair
      (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) →
    lastPhase.value = Direction.normalizedPair
      (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) →
    (∀ position, quarterHeads position = (canonical.programs position).output) →
    periodFold.1 = RefinementProgram.outputSum canonical.word →
    output = program.output → geometric = program.geometric →
    Reading output initialObservation.fold.1 terminalObservation.fold.1 periodFold.1
      (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam) := by
  intro periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    quartersOriginal periodOutputOriginal outputOriginal geometricOriginal
  let source := Comparison.output_equivalent_geometric_ofObservations program output geometric
    outputOriginal geometricOriginal
  let canonicalSource := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    canonical.programs quarterHeads quartersOriginal [0, 1, 2, 3] periodFold.1 periodFold.2
    periodOutputOriginal periodGeometricOriginal
  let before := Endpoint.equivalent initialObservation.initial.quadrant initialObservation.initial.time
    initialObservation.raw periodFold initialObservation.fold initialObservation.fold_eq
    (Endpoint.folds_equivalent canonical initialObservation.initial.quadrant initialObservation.initial.program
      quarterHeads initialObservation.head quartersOriginal initialObservation.head_eq initialObservation.raw
      initialObservation.raw_output initialObservation.raw_geometric) canonicalSource
  let after := Endpoint.equivalent terminalObservation.initial.quadrant terminalObservation.initial.time
    terminalObservation.raw periodFold terminalObservation.fold terminalObservation.fold_eq
    (Endpoint.folds_equivalent canonical terminalObservation.initial.quadrant terminalObservation.initial.program
      quarterHeads terminalObservation.head quartersOriginal terminalObservation.head_eq terminalObservation.raw
      terminalObservation.raw_output terminalObservation.raw_geometric) canonicalSource
  exact weighted_interval_output_equivalent_ofComparisons
    canonical period periodFold endpoints part bounds program firstPhase lastPhase
    initialObservation terminalObservation quarterHeads output geometric source canonicalSource before after
    periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    quartersOriginal periodOutputOriginal outputOriginal geometricOriginal

open Purelib.Data renaming Vector → VectorData
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The included negative-real endpoint uses its original second-quarter terminal Prefix. -/
private theorem half_prefix (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (actual : Observation canonical period (Direction.one.opposite : Direction parameter)) :
    actual.initial.quadrant = 1 ∧ actual.initial.time = 1 := by
  have quadrant := actual.initial.quadrant_eq
  have selected : (Quadrant.select (⟨(Direction.one.opposite : Direction parameter).value.re,
      (Direction.one.opposite : Direction parameter).value.im⟩ : Point Rational)).val = 1 := by
    change (Quadrant.select (⟨-1, 0⟩ : Point Rational)).val = 1
    decide
  have quadrantOriginal := quadrant.trans selected
  refine ⟨quadrantOriginal, ?_⟩
  apply actual.initial.time_eq.trans
  rewrite [quadrantOriginal]
  rfl

/-- The same inherited full Prefix admits its original retained second-quarter coefficient. -/
private theorem half_prefix_admitted (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (actual : Observation canonical period (Direction.one.opposite : Direction parameter)) :
    actual.initial.program.Admits ((canonical.preparations.get 1).turningCoefficient parameter) := by
  apply actual.initial.admitted.congr
  intro time lower upper
  have sameCoefficient {curve : RationalCurve} {stop : Rational}
      (part : Prepared curve 0 stop) (whole : Prepared curve 0 1)
      (terminal : stop = 1) (retained : part.differential = whole.differential) :
      part.turningCoefficient parameter time = whole.turningCoefficient parameter time := by
    cases terminal
    dsimp only [Prepared.turningCoefficient, Prepared.position, Prepared.tangent]
    rewrite [retained]
    rfl
  exact (sameCoefficient actual.initial.prepared (canonical.preparations.get actual.initial.quadrant)
    (half_prefix canonical period actual).2 actual.initial.differential_eq).trans
      (congrArg (fun selected : Quadrant =>
        (canonical.preparations.get selected).turningCoefficient parameter time)
        (half_prefix canonical period actual).1)

/-- Read the genuine negative-real Prefix as half of the same retained positive-parameter source period.

The original Prefix and second-quarter programmes admit the same actual
coefficient. Opposite side pairs have equal genuine parameter-weighted
coefficients, although adjacent sides need not agree. Supplied heads and geometric views are reused throughout;
the actual closed-quadrant selector keeps the second full quarter at its
terminal endpoint. Finite addition and scalar multiplication derive the
half-period reading without a count, output balance or new observation.
-/
def half_output_ofObservations (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation)
    (actual : Observation canonical period (Direction.one.opposite : Direction parameter))
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (quarterGeometries : VectorData GeometricApproximation 4)
    (geometriesOriginal : ∀ entry, quarterGeometries entry = (canonical.programs entry).geometric)
    (prefixGeometric : GeometricApproximation)
    (prefixGeometricOriginal : prefixGeometric = actual.initial.program.geometric)
    (periodOriginal : period = (RefinementProgram.outputSum canonical.word,
      RefinementProgram.geometricSum canonical.word)) :
    NamedEquivalent actual.fold.1.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 / 2)) period.1).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let first := quarterHeads 0
  let last := quarterHeads 1
  let half := CoherentNamed.add first last
  let two := CoherentNamed.Coherence.exact 2
  let scalar := CoherentNamed.Coherence.exact (1 / 2)
  let prefixCompared := RefinementProgram.Admits.output_equivalent_ofObservations
    (half_prefix_admitted canonical period actual) (canonical.admitted 1)
    actual.head last actual.head_eq (quartersOriginal 1) prefixGeometric (quarterGeometries 1)
    prefixGeometricOriginal (geometriesOriginal 1)
  let oppositeFirst := RefinementProgram.Admits.output_equivalent_ofObservations
    ((canonical.admitted 2).congr (fun time lower upper =>
      canonical.opposite_coefficient 0 time lower upper)) (canonical.admitted 0)
    (quarterHeads 2) first (quartersOriginal 2) (quartersOriginal 0)
    (quarterGeometries 2) (quarterGeometries 0) (geometriesOriginal 2) (geometriesOriginal 0)
  let oppositeLast := RefinementProgram.Admits.output_equivalent_ofObservations
    ((canonical.admitted 3).congr (fun time lower upper =>
      canonical.opposite_coefficient 1 time lower upper)) (canonical.admitted 1)
    (quarterHeads 3) last (quartersOriginal 3) (quartersOriginal 1)
    (quarterGeometries 3) (quarterGeometries 1) (geometriesOriginal 3) (geometriesOriginal 1)
  have word : (occurrences actual.initial.quadrant).map (program canonical actual.initial.program) =
      [canonical.programs 0, actual.initial.program] := by
    rewrite [(half_prefix canonical period actual).1]
    rfl
  have rawOriginal : actual.raw.1 = CoherentNamed.add first (CoherentNamed.add actual.head zero) :=
    actual.raw_output.trans ((congrArg RefinementProgram.outputSum word).trans
      (congrArg₂ CoherentNamed.add (quartersOriginal 0).symm
        (congrArg (fun head => CoherentNamed.add head zero) actual.head_eq.symm)))
  have normalized : actual.fold.1 = actual.raw.1 := by
    have branch : ofFolds actual.initial.quadrant actual.initial.time actual.raw period = actual.raw := by
      rewrite [(half_prefix canonical period actual).1]
      rfl
    exact congrArg Prod.fst (actual.fold_eq.trans branch)
  let rawToHalf := (Congruence.coherentAdd_respects first first (CoherentNamed.add actual.head zero) last
    (NamedEquivalent.refl _) ((Add.coherentAdd_zero_right actual.head).trans prefixCompared))
  let actualHalf : NamedEquivalent actual.fold.1.name half.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name half.name)
      rawToHalf (normalized.trans rawOriginal).symm
  have periodHeads : period.1 = CoherentNamed.add first
      (CoherentNamed.add last (CoherentNamed.add (quarterHeads 2) (CoherentNamed.add (quarterHeads 3) zero))) := by
    apply (congrArg Prod.fst periodOriginal).trans
    exact congrArg₂ CoherentNamed.add (quartersOriginal 0).symm
      (congrArg₂ CoherentNamed.add (quartersOriginal 1).symm
        (congrArg₂ CoherentNamed.add (quartersOriginal 2).symm
          (congrArg (fun head => CoherentNamed.add head zero) (quartersOriginal 3).symm)))
  let rightPair := Congruence.coherentAdd_respects (quarterHeads 2) first
    (CoherentNamed.add (quarterHeads 3) zero) last oppositeFirst
    ((Add.coherentAdd_zero_right (quarterHeads 3)).trans oppositeLast)
  let folded := (Congruence.coherentAdd_respects first first
    (CoherentNamed.add last (CoherentNamed.add (quarterHeads 2) (CoherentNamed.add (quarterHeads 3) zero)))
    (CoherentNamed.add last half) (NamedEquivalent.refl _)
    (Congruence.coherentAdd_respects last last _ half (NamedEquivalent.refl _) rightPair)).trans
      ((Add.coherentAdd_assoc first last half).symm.trans (Mul.coherentMul_two_left half).symm)
  let doubled : NamedEquivalent period.1.name (CoherentNamed.mul two half).name :=
    Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent head.name (CoherentNamed.mul two half).name) folded periodHeads.symm
  let oneProduct : NamedEquivalent (CoherentNamed.mul scalar two).name (CoherentNamed.Coherence.exact 1).name :=
    Eq.ndrec (motive := fun value : Canonical => NamedEquivalent
      (CoherentNamed.mul scalar two).name (CoherentNamed.Coherence.exact value).name)
      (Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic.exact_mul (1 / 2) 2)
      (show (1 / 2 : Canonical) * 2 = 1 by decide)
  let calibration := (Product.Congruence.coherentMul_respects scalar scalar period.1
    (CoherentNamed.mul two half) (NamedEquivalent.refl _) doubled).trans
      ((Product.Laws.coherentMul_assoc scalar two half).symm.trans
        ((Product.Congruence.coherentMul_respects (CoherentNamed.mul scalar two)
          (CoherentNamed.Coherence.exact 1) half half oneProduct (NamedEquivalent.refl _)).trans
            (Mul.coherentMul_one_left half)))
  exact actualHalf.trans calibration.symm

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

end

public section
namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
variable {parameter : Rational}
/-- The actual third canonical side's weighted imaginary sign reads its included terminal cut. -/
private theorem third_indicator (canonical : Source parameter) (time weight : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) (positive : 0 < weight) :
    Cut.lowerIndicator (Sign.ofCoordinate (weight * ((canonical.curves 3).point time).im)) =
      1 - (if time = 1 then 1 else 0) := by
  have side := congrArg Point.x (Radial.diamondSide_local 3 time)
  change -((Radial.diamondSide 3).point time).im = 1 - time at side
  have imaginary : ((canonical.curves 3).point time).im = time - 1 := by
    rewrite [canonical.curves_eq]
    have negative := congrArg (fun value : Rational => -value) side
    exact (show ((Radial.diamondSide 3).point time).im =
      -(-((Radial.diamondSide 3).point time).im) by ring1).trans (negative.trans (by ring1))
  rewrite [imaginary]
  by_cases terminal : time = 1
  · rewrite [terminal, ite_eq_left rfl]
    have zero : weight * ((1 : Rational) - 1) = 0 := by ring1
    rewrite [zero, Sign.ofCoordinate_zero]
    rfl
  · have before : time < 1 := Arithmetic.lt_of_not_ge_direct (fun reverse =>
      terminal (Basic.le_antisymm time 1 inside.2 reverse))
    rewrite [Turn.Path.indicator_of_negative
      (Arithmetic.mul_neg_of_pos_of_neg_direct positive (Arithmetic.sub_neg_direct before)), ite_eq_right terminal]
    rfl

/-- Positive original canonical endpoint weights identify the same two cut indicators. -/
private theorem quarterCount_eq_indicators (canonical : Source parameter)
    (entry : Quadrant) (first last initial terminal : Rational)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    (before after : Purelib.Data.Gaussian.Basic.Canonical)
    (firstOriginal : before =
      ⟨initial * ((canonical.curves entry).point first).re,
        initial * ((canonical.curves entry).point first).im⟩)
    (lastOriginal : after =
      ⟨terminal * ((canonical.curves entry).point last).re,
        terminal * ((canonical.curves entry).point last).im⟩) :
    quarterCount entry first last = if entry.val = 3 then
      Cut.lowerIndicator (Sign.ofCoordinate before.im) - Cut.lowerIndicator (Sign.ofCoordinate after.im) else 0 := by
  by_cases third : entry.val = 3
  · have originalEntry : entry = 3 := Fin.ext third
    cases originalEntry
    rewrite [ite_eq_left third, firstOriginal, lastOriginal]
    change quarterCount 3 first last =
      Cut.lowerIndicator (Sign.ofCoordinate (initial * ((canonical.curves 3).point first).im)) -
        Cut.lowerIndicator (Sign.ofCoordinate (terminal * ((canonical.curves 3).point last).im))
    rewrite [third_indicator canonical first initial firstInside initialPositive,
      third_indicator canonical last terminal lastInside terminalPositive]
    simp only [quarterCount, ite_eq_left third]
    ring1
  · simp only [quarterCount, ite_eq_right third]
    rfl

/-- Actual quadrant geometry identifies the independently scanned count with its same canonical-quarter cut.

Both endpoints are positively weighted points of the supplied original
canonical side. The source comparison, its cover and its complete raw
normalization remain retained; containment and denominator domains derive
the signed integer, including the side's terminal positive-cut endpoint.
-/
theorem quarterCount_eq_crossings (canonical : Source parameter)
    {curve : RationalCurve} {start stop : Rational} (prepared : Prepared curve start stop)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter)
    (entry : Quadrant) (first last initial terminal : Rational)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    (firstOriginal : curve.point start =
      ⟨initial * ((canonical.curves entry).point first).re,
        initial * ((canonical.curves entry).point first).im⟩)
    (lastOriginal : curve.point stop =
      ⟨terminal * ((canonical.curves entry).point last).re,
        terminal * ((canonical.curves entry).point last).im⟩)
    (defined : ∀ time, comparison.interval.Contains time → curve.denominatorAt time ≠ 0)
    (contains : ∀ time, comparison.interval.Contains time →
      Quadrant.Contains entry (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    quarterCount entry first last = comparison.traversal.crossings := by
  have actual := prepared.quadrant_crossings comparison entry defined contains
  exact (quarterCount_eq_indicators canonical entry first last initial terminal firstInside lastInside
    initialPositive terminalPositive (curve.point start) (curve.point stop)
    firstOriginal lastOriginal).trans actual.symm

/-- A true covered subinterval reads its canonical cut count from the retained parent cover's two prefixes.

The original whole comparison remains supplied. Both queried endpoints
belong to its interval, and actual source containment and denominator
domains concern just that subinterval. No restricted cover or scanner is
constructed, including either axis or a zero-width query.
-/
theorem quarterCount_eq_prefix_difference (canonical : Source parameter)
    {curve : RationalCurve} {start stop : Rational} (prepared : Prepared curve start stop)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter)
    (firstTime lastTime : Rational)
    (firstTimeInside : comparison.interval.Contains firstTime)
    (lastTimeInside : comparison.interval.Contains lastTime) (ordered : firstTime ≤ lastTime)
    (entry : Quadrant) (first last initial terminal : Rational)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    (firstOriginal : curve.point firstTime =
      ⟨initial * ((canonical.curves entry).point first).re,
        initial * ((canonical.curves entry).point first).im⟩)
    (lastOriginal : curve.point lastTime =
      ⟨terminal * ((canonical.curves entry).point last).re,
        terminal * ((canonical.curves entry).point last).im⟩)
    (defined : ∀ time, firstTime ≤ time → time ≤ lastTime → curve.denominatorAt time ≠ 0)
    (contains : ∀ time, firstTime ≤ time → time ≤ lastTime →
      Quadrant.Contains entry (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)) :
    quarterCount entry first last =
      comparison.traversal.cover.prefixCount lastTime - comparison.traversal.cover.prefixCount firstTime := by
  have actual := prepared.quadrant_prefix_difference comparison entry firstTime lastTime
    firstTimeInside lastTimeInside ordered defined contains
  exact (quarterCount_eq_indicators canonical entry first last initial terminal firstInside lastInside
    initialPositive terminalPositive (curve.point firstTime) (curve.point lastTime)
    firstOriginal lastOriginal).trans actual.symm

namespace Observation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian
open Purelib.Integration
open Purelib.Geometry.Projective.Homography
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
/-- A retained negative angular source reads its canonical endpoints with its independently derived scan count.

The same source curve stays in a supplied closed quadrant and has true
positively weighted canonical endpoints. Its independent cover derives
the cut count. The supplied local analytic head comparison and the original
weighted interval engine retain both programmes, heads, geometric caches,
canonical endpoint observations and the same whole period.
-/
def negative_quadrant_output_equivalent_ofObservations (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    (periodFold : CoherentNamed × GeometricApproximation)
    (endpoints : WeightedEndpoints)
    {curve : RationalCurve} {start stop : Rational} (part : Prepared curve start stop)
    (bounds : HomographyBounds) (program : RefinementProgram)
    (firstPhase lastPhase : Direction parameter)
    (initialObservation : Observation canonical periodFold firstPhase)
    (terminalObservation : Observation canonical periodFold lastPhase)
    (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    {sourceCurve : RationalCurve} {sourceStart sourceStop : Rational}
    (sourcePart : Prepared sourceCurve sourceStart sourceStop)
    (sourceComparison : Turn.Path.Winding.Comparison sourcePart.edge parameter)
    (sourceOutput : CoherentNamed)
    (sourceCompared : NamedEquivalent sourceOutput.name (CoherentNamed.neg output).name) :
    period = canonical.periodProgram →
    periodFold.2 = RefinementProgram.geometricSum canonical.word →
    (0 ≤ endpoints.startParam ∧ endpoints.startParam ≤ 1) →
    (0 ≤ endpoints.stopParam ∧ endpoints.stopParam ≤ 1) →
    endpoints.startPoint = ⟨endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).re,
      endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).im⟩ →
    endpoints.stopPoint = ⟨endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).re,
      endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).im⟩ →
    bounds.matrix = Parameter.endpointWeights endpoints.startWeight endpoints.stopWeight →
    0 < endpoints.startWeight → 0 < endpoints.stopWeight →
    bounds.floor = min endpoints.startWeight endpoints.stopWeight →
    bounds.tangentBound = bounds.matrix.determinant ^ 2 / bounds.floor ^ 4 →
    bounds.remainderBound = (bounds.matrix.determinant * bounds.matrix.c) ^ 2 / bounds.floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨endpoints.startPoint.re + time * (endpoints.stopPoint.re - endpoints.startPoint.re),
          endpoints.startPoint.im + time * (endpoints.stopPoint.im - endpoints.startPoint.im)⟩) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨endpoints.stopPoint.re - endpoints.startPoint.re, endpoints.stopPoint.im - endpoints.startPoint.im⟩) →
    (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    firstPhase.value = Direction.normalizedPair
      (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) →
    lastPhase.value = Direction.normalizedPair
      (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) →
    (∀ position, quarterHeads position = (canonical.programs position).output) →
    periodFold.1 = RefinementProgram.outputSum canonical.word →
    output = program.output → geometric = program.geometric →
    sourceCurve.point sourceStart = endpoints.startPoint →
    sourceCurve.point sourceStop = endpoints.stopPoint →
    (∀ time, sourceComparison.interval.Contains time → sourceCurve.denominatorAt time ≠ 0) →
    (∀ time, sourceComparison.interval.Contains time →
      Quadrant.Contains endpoints.entry (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational)) →
    Reading sourceOutput (CoherentNamed.neg initialObservation.fold.1) (CoherentNamed.neg terminalObservation.fold.1)
      periodFold.1 (-sourceComparison.traversal.crossings) := by
  intro periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    quartersOriginal periodOutputOriginal outputOriginal geometricOriginal
    sourceFirst sourceLast sourceDefined sourceContains
  let actual := weighted_interval_output_equivalent_ofObservations canonical period periodFold endpoints
    part bounds program firstPhase lastPhase initialObservation terminalObservation quarterHeads output geometric
    periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    quartersOriginal periodOutputOriginal outputOriginal geometricOriginal
  let signed := Reading.negate output initialObservation.fold.1 terminalObservation.fold.1
    periodFold.1 (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam) actual
  have count := quarterCount_eq_crossings canonical sourcePart sourceComparison endpoints.entry
    endpoints.startParam endpoints.stopParam endpoints.startWeight endpoints.stopWeight
    firstInside lastInside initialPositive terminalPositive
    (sourceFirst.trans firstOriginal) (sourceLast.trans lastOriginal) sourceDefined sourceContains
  rewrite [count] at signed
  exact sourceCompared.trans signed

/-- A true restricted negative angular source adopts the same whole scan's derived canonical prefix increment.

The supplied restricted preparation is exactly the original endpoint-only
restriction. Actual subinterval quadrant geometry determines the parent
cover's two prefix readings. Both the saved analytic head comparison and
the original weighted interval controller retain their actual operands;
no restricted scan, source programme, head or endpoint observation is built.
-/
def negative_quadrant_prefix_output_equivalent_ofObservations (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations)
    (periodFold : CoherentNamed × GeometricApproximation)
    (endpoints : WeightedEndpoints)
    {curve : RationalCurve} {start stop : Rational} (part : Prepared curve start stop)
    (bounds : HomographyBounds) (program : RefinementProgram)
    (firstPhase lastPhase : Direction parameter)
    (initialObservation : Observation canonical periodFold firstPhase)
    (terminalObservation : Observation canonical periodFold lastPhase)
    (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    {sourceCurve : RationalCurve} {sourceStart sourceStop : Rational}
    (sourcePart : Prepared sourceCurve sourceStart sourceStop)
    (sourceComparison : Turn.Path.Winding.Comparison sourcePart.edge parameter)
    (firstTime lastTime : Rational) (restricted : Prepared sourceCurve firstTime lastTime)
    (sourceOutput : CoherentNamed)
    (sourceCompared : NamedEquivalent sourceOutput.name (CoherentNamed.neg output).name) :
    period = canonical.periodProgram →
    periodFold.2 = RefinementProgram.geometricSum canonical.word →
    (0 ≤ endpoints.startParam ∧ endpoints.startParam ≤ 1) →
    (0 ≤ endpoints.stopParam ∧ endpoints.stopParam ≤ 1) →
    endpoints.startPoint = ⟨endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).re,
      endpoints.startWeight * ((canonical.curves endpoints.entry).point endpoints.startParam).im⟩ →
    endpoints.stopPoint = ⟨endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).re,
      endpoints.stopWeight * ((canonical.curves endpoints.entry).point endpoints.stopParam).im⟩ →
    bounds.matrix = Parameter.endpointWeights endpoints.startWeight endpoints.stopWeight →
    0 < endpoints.startWeight → 0 < endpoints.stopWeight →
    bounds.floor = min endpoints.startWeight endpoints.stopWeight →
    bounds.tangentBound = bounds.matrix.determinant ^ 2 / bounds.floor ^ 4 →
    bounds.remainderBound = (bounds.matrix.determinant * bounds.matrix.c) ^ 2 / bounds.floor ^ 6 →
    program.Admits (part.turningCoefficient parameter) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨endpoints.startPoint.re + time * (endpoints.stopPoint.re - endpoints.startPoint.re),
          endpoints.startPoint.im + time * (endpoints.stopPoint.im - endpoints.startPoint.im)⟩) →
    (∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨endpoints.stopPoint.re - endpoints.startPoint.re, endpoints.stopPoint.im - endpoints.startPoint.im⟩) →
    (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) ≠ 0 →
    firstPhase.value = Direction.normalizedPair
      (⟨endpoints.startPoint.re, endpoints.startPoint.im⟩ : Pair Rational parameter) →
    lastPhase.value = Direction.normalizedPair
      (⟨endpoints.stopPoint.re, endpoints.stopPoint.im⟩ : Pair Rational parameter) →
    (∀ position, quarterHeads position = (canonical.programs position).output) →
    periodFold.1 = RefinementProgram.outputSum canonical.word →
    output = program.output → geometric = program.geometric →
    sourceComparison.interval.Contains firstTime → sourceComparison.interval.Contains lastTime →
    firstTime ≤ lastTime → restricted = sourcePart.restrict firstTime lastTime →
    sourceCurve.point firstTime = endpoints.startPoint →
    sourceCurve.point lastTime = endpoints.stopPoint →
    (∀ time, firstTime ≤ time → time ≤ lastTime → sourceCurve.denominatorAt time ≠ 0) →
    (∀ time, firstTime ≤ time → time ≤ lastTime →
      Quadrant.Contains endpoints.entry (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational)) →
    Reading sourceOutput (CoherentNamed.neg initialObservation.fold.1) (CoherentNamed.neg terminalObservation.fold.1)
      periodFold.1 (-(sourceComparison.traversal.cover.prefixCount lastTime -
        sourceComparison.traversal.cover.prefixCount firstTime)) := by
  intro periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    quartersOriginal periodOutputOriginal outputOriginal geometricOriginal
    firstTimeInside lastTimeInside ordered restrictedOriginal sourceFirst sourceLast sourceDefined sourceContains
  cases restrictedOriginal
  let actual := weighted_interval_output_equivalent_ofObservations canonical period periodFold endpoints
    part bounds program firstPhase lastPhase initialObservation terminalObservation quarterHeads output geometric
    periodOriginal periodGeometricOriginal firstInside lastInside firstOriginal lastOriginal
    matrixOriginal initialPositive terminalPositive floorOriginal tangentOriginal remainderOriginal
    admitted pointOriginal velocityOriginal firstNonzero lastNonzero firstPhaseOriginal lastPhaseOriginal
    quartersOriginal periodOutputOriginal outputOriginal geometricOriginal
  let signed := Reading.negate output initialObservation.fold.1 terminalObservation.fold.1
    periodFold.1 (quarterCount endpoints.entry endpoints.startParam endpoints.stopParam) actual
  have count := quarterCount_eq_prefix_difference canonical sourcePart sourceComparison firstTime lastTime
    firstTimeInside lastTimeInside ordered endpoints.entry endpoints.startParam endpoints.stopParam
    endpoints.startWeight endpoints.stopWeight firstInside lastInside initialPositive terminalPositive
    (sourceFirst.trans firstOriginal) (sourceLast.trans lastOriginal) sourceDefined sourceContains
  rewrite [count] at signed
  exact sourceCompared.trans signed

end Observation

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint

end

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Riemann.Periods

/-- A canonical endpoint observation adopts its original quarter, prefix and period comparison factors.

The actual observation retains both raw folds and its included-cut
correction. Supplied geometric views and their original programme
equations derive the ordered raw comparison; no head, fold, programme,
view or completed input controller is prepared by this operation.
-/
def compared_ofHeadComparisons {parameter : Rational} (canonical : Source parameter)
    (period : CoherentNamed × GeometricApproximation) (phase : Direction parameter)
    (actual : Observation canonical period phase)
    (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (quarterViews : Purelib.Data.Vector GeometricApproximation 4)
    (viewsOriginal : ∀ entry, quarterViews entry = (canonical.programs entry).geometric)
    (quarters : ∀ entry : Quadrant, NamedEquivalent (quarterHeads entry).name
      (PeriodMatrix.geometricNamed (quarterViews entry)).name)
    (prefixView : GeometricApproximation) (prefixOriginal : prefixView = actual.initial.program.geometric)
    (prefixCompared : NamedEquivalent actual.head.name (PeriodMatrix.geometricNamed prefixView).name)
    (whole : NamedEquivalent period.1.name (PeriodMatrix.geometricNamed period.2).name) :
    NamedEquivalent actual.fold.1.name (PeriodMatrix.geometricNamed actual.fold.2).name := by
  let programs := Endpoint.program canonical actual.initial.program
  let heads := Endpoint.observation quarterHeads actual.head
  let views : Option Quadrant → GeometricApproximation := fun item =>
    match item with
    | none => prefixView
    | some entry => quarterViews entry
  let word := Endpoint.occurrences actual.initial.quadrant
  have factors (item : Option Quadrant) : NamedEquivalent (heads item).name
      (PeriodMatrix.geometricNamed (views item)).name := by
    cases item with
    | none => exact prefixCompared
    | some entry => exact quarters entry
  have viewOriginal (item : Option Quadrant) : views item = (programs item).geometric := by
    cases item with
    | none => exact prefixOriginal
    | some entry => exact viewsOriginal entry
  have outputOriginal : Sum.sumList (word.map heads) = RefinementProgram.outputSum (word.map programs) := by
    rewrite [RefinementProgram.outputSum_eq_sumList, Map.map_map]
    exact congrArg Sum.sumList (Map.map_congr_left (fun item _ =>
      Endpoint.observation_original canonical actual.initial.program quarterHeads actual.head
        quartersOriginal actual.head_eq item))
  have geometricOriginal (items : List (Option Quadrant)) :
      Sum.geometricList (items.map views) = RefinementProgram.geometricSum (items.map programs) := by
    induction items with
    | nil => exact Sum.geometricList_nil
    | cons item tail retained =>
      exact (Sum.geometricList_cons _ _).trans
        (congrArg₂ GeometricApproximation.add (viewOriginal item) retained)
  let raw := Sum.equivalent_geometric_ofHeadComparisons heads views factors word actual.raw.1 actual.raw.2
    (actual.raw_output.trans outputOriginal.symm)
    (actual.raw_geometric.trans (geometricOriginal word).symm)
  exact Endpoint.equivalent actual.initial.quadrant actual.initial.time actual.raw period actual.fold
    actual.fold_eq raw whole

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

end

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Path

/-- Cached endpoint and remainder values retain the actual local reading's signed period contribution. -/
private def remainder (head endpoint corrected period : CoherentNamed) (count : Int)
    (correctedOriginal : corrected = subtractName head endpoint)
    (actual : NamedEquivalent head.name (CoherentNamed.add endpoint
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period)).name) :
    NamedEquivalent corrected.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name := by
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period
  have source := Congruence.coherentAdd_respects head (CoherentNamed.add endpoint multiple)
    (CoherentNamed.neg endpoint) (CoherentNamed.neg endpoint) actual (NamedEquivalent.refl _)
  have order := (Add.coherentAdd_assoc endpoint multiple (CoherentNamed.neg endpoint)).trans
    ((Congruence.coherentAdd_respects endpoint endpoint
      (CoherentNamed.add multiple (CoherentNamed.neg endpoint))
      (CoherentNamed.add (CoherentNamed.neg endpoint) multiple)
      (NamedEquivalent.refl _) (Add.coherentAdd_comm multiple (CoherentNamed.neg endpoint))).trans
        (Add.coherentAdd_assoc endpoint (CoherentNamed.neg endpoint) multiple).symm)
  have cancel := (Congruence.coherentAdd_respects (CoherentNamed.add endpoint (CoherentNamed.neg endpoint))
    (CoherentNamed.Coherence.exact 0) multiple multiple (Neg.coherentAdd_neg_right endpoint)
    (NamedEquivalent.refl _)).trans (Add.coherentAdd_zero_left multiple)
  have adopted : NamedEquivalent corrected.name (subtractName head endpoint).name :=
    Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent corrected.name value.name) correctedOriginal)
      (NamedEquivalent.refl corrected.name)
  exact adopted.trans (source.trans (order.trans cancel))

/-- Genuine local readings interpret the same supplied ordered source fold with its full endpoint correction.

Each endpoint and remainder head is supplied with its exact arithmetic
factory equation. The existing difference and signed-period sum engines
consume those same retained heads and whole folds. Local anchors need not
meet; no concatenation, closed-path integer or winding is assumed.
-/
def fold_ofObservations {Index : Type} (heads first last : Index → CoherentNamed)
    (counts : Index → Int) (period : CoherentNamed)
    (readings : ∀ index, Reading (heads index) (first index) (last index) period (counts index))
    (endpoints corrected : Index → CoherentNamed)
    (endpointsOriginal : ∀ index, endpoints index = subtractName (last index) (first index))
    (correctedOriginal : ∀ index, corrected index = subtractName (heads index) (endpoints index))
    (word : List Index) (source endpointFold correctedFold : CoherentNamed)
    (sourceOriginal : source = Sum.sumList (word.map heads))
    (endpointOriginal : endpointFold = Sum.sumList (word.map endpoints))
    (remainderOriginal : correctedFold = Sum.sumList (word.map corrected)) :
    NamedEquivalent source.name (CoherentNamed.add endpointFold
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((word.map counts).foldl Int.add 0 : Int) : Canonical)) period)).name := by
  have difference (index : Index) (head endpoint correctedHead : CoherentNamed)
      (headOriginal : head = heads index) (endpointOriginal : endpoint = endpoints index)
      (correctedHeadOriginal : correctedHead = corrected index) :
      NamedEquivalent correctedHead.name (CoherentNamed.add head (CoherentNamed.neg endpoint)).name := by
    have same : correctedHead = subtractName head endpoint := correctedHeadOriginal.trans
      ((correctedOriginal index).trans (congrArg₂ subtractName headOriginal.symm endpointOriginal.symm))
    exact Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent correctedHead.name value.name) same) (NamedEquivalent.refl correctedHead.name)
  let differenceFold := Sum.difference_ofObservations heads endpoints corrected difference word
    source endpointFold correctedFold sourceOriginal endpointOriginal remainderOriginal
  have periods (index : Index) : NamedEquivalent (corrected index).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (counts index : Canonical)) period).name := by
    have adopted : NamedEquivalent (heads index).name (CoherentNamed.add (endpoints index)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (counts index : Canonical)) period)).name :=
      Eq.mpr (congrArg (fun value : CoherentNamed => NamedEquivalent (heads index).name
        (CoherentNamed.add value
          (CoherentNamed.mul (CoherentNamed.Coherence.exact (counts index : Canonical)) period)).name)
        (endpointsOriginal index)) (readings index)
    exact remainder (heads index) (endpoints index) (corrected index) period (counts index)
      (correctedOriginal index) adopted
  let periodFold := Sum.periods_ofObservations corrected counts period periods word correctedFold remainderOriginal
  let reconstructed := Primitive.PrimitivePath.reconstructComparison endpointFold source correctedFold
    (differenceFold.trans (Add.coherentAdd_comm source (CoherentNamed.neg endpointFold)))
  exact reconstructed.symm.trans (Congruence.coherentAdd_respects endpointFold endpointFold correctedFold
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (((word.map counts).foldl Int.add 0 : Int) : Canonical)) period) (NamedEquivalent.refl _) periodFold)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

end

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

open Purelib.Data
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Replace both retained anchors through their actual operational comparisons.

The source head, period and signed count remain the same operands. The
supplied comparisons identify the complete endpoint observations,
including their cut normalization; equality of projected phases alone
is not an input to this arithmetic operation.
-/
def reanchor (head first last nextFirst nextLast period : CoherentNamed) (count : Int)
    (reading : Reading head first last period count)
    (firstCompared : NamedEquivalent first.name nextFirst.name)
    (lastCompared : NamedEquivalent last.name nextLast.name) :
    Reading head nextFirst nextLast period count :=
  reading.trans (Congruence.coherentAdd_respects _ _ _ _
    (Congruence.coherentAdd_respects last nextLast (CoherentNamed.neg first)
      (CoherentNamed.neg nextFirst) lastCompared (coherentNeg_respects first nextFirst firstCompared))
    (NamedEquivalent.refl _))

/-- A bounded occurrence reads its own initial anchor, followed by the supplied final anchor. -/
private def sequenceAnchor {count : Nat} (initials : Fin count → CoherentNamed)
    (terminal : CoherentNamed) (index : Fin (count + 1)) : CoherentNamed :=
  if bound : index.val < count then initials ⟨index.val, bound⟩ else terminal

/-- The initial occurrence selects its same stored anchor without a head factory. -/
private theorem sequenceAnchor_initial {count : Nat} (initials : Fin count → CoherentNamed)
    (terminal : CoherentNamed) (index : Fin count) :
    sequenceAnchor initials terminal index.castSucc = initials index := by
  change (if bound : index.val < count then initials ⟨index.val, bound⟩ else terminal) = initials index
  exact dite_eq_left index.isLt

/-- The final bounded vertex selects the supplied original terminal head. -/
private theorem sequenceAnchor_terminal {count : Nat} (initials : Fin count → CoherentNamed)
    (terminal : CoherentNamed) :
    sequenceAnchor initials terminal (Fin.last count) = terminal := by
  dsimp only [sequenceAnchor]
  exact dite_eq_right (Nat.lt_irrefl count)

/-- A step is the same bounded occurrence with its true adjacent position equations. -/
private abbrev StepAt (count : Nat) (first last : Fin (count + 1)) :=
  {index : Fin count // index.castSucc = first ∧ index.succ = last}

/-- Telescope supplied occurrence readings through their genuine analytic anchor comparisons.

The bounded vertices retain occurrence positions even when geometric
phases repeat. The saved full output is adopted by the original path
reading engine; only missing proper-tail sums and arithmetic comparison
factors are built. No source, observation, scan or whole fold is prepared.
-/
def ofFn {count : Nat} (outputs initials terminals : Fin count → CoherentNamed)
    (period : CoherentNamed) (counts : Fin count → Int) (first last : Fin count)
    (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
    (readings : ∀ index, Endpoint.Reading (outputs index) (initials index) (terminals index)
      period (counts index))
    (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
      NamedEquivalent (terminals left).name (initials right).name)
    (output : CoherentNamed) (outputOriginal : output = Sum.sumList (List.ofFn outputs)) :
    Endpoint.Reading output (initials first) (terminals last) period
      ((List.ofFn counts).foldr Int.add 0) := by
  let anchors := sequenceAnchor initials (terminals last)
  have terminalCompared (index : Fin count) :
      NamedEquivalent (terminals index).name (anchors index.succ).name := by
    by_cases bound : index.val + 1 < count
    · let next : Fin count := ⟨index.val + 1, bound⟩
      have target : anchors index.succ = initials next := by
        dsimp only [anchors, sequenceAnchor]
        exact dite_eq_left bound
      exact Eq.mp (congrArg (fun head : CoherentNamed =>
        NamedEquivalent (terminals index).name head.name) target.symm) (meetings index next rfl)
    · have same : index = last := by
        apply Fin.ext
        have upper := index.isLt
        omega0
      have target : anchors index.succ = terminals last := by
        dsimp only [anchors, sequenceAnchor]
        exact dite_eq_right bound
      have source := congrArg terminals same
      rewrite [source, target]
      exact NamedEquivalent.refl _
  have reading {source target : Fin (count + 1)} (step : StepAt count source target) :
      Endpoint.Reading (outputs step.val) (anchors source) (anchors target) period (counts step.val) := by
    rcases step with ⟨index, ⟨rfl, rfl⟩⟩
    change Endpoint.Reading (outputs index) (sequenceAnchor initials (terminals last) index.castSucc)
      (anchors index.succ) period (counts index)
    rewrite [sequenceAnchor_initial]
    exact Endpoint.Reading.reanchor (outputs index) (initials index) (terminals index)
      (initials index) (anchors index.succ) period (counts index) (readings index)
      (NamedEquivalent.refl _) (terminalCompared index)
  let vertices : Fin (count + 1) → Fin (count + 1) := fun index => index
  let steps : ∀ index : Fin count, StepAt count (vertices index.castSucc) (vertices index.succ) :=
    fun index => ⟨index, rfl, rfl⟩
  let path := List.Path.ofFn (Included := fun _ => True) vertices steps True.intro
  have outputsOriginal : path.readSteps (fun step => outputs step.val) = List.ofFn outputs :=
    List.Path.ofFn_readSteps vertices steps True.intro (fun step => outputs step.val)
  have countsOriginal : path.readSteps (fun step => counts step.val) = List.ofFn counts :=
    List.Path.ofFn_readSteps vertices steps True.intro (fun step => counts step.val)
  have initial : anchors (vertices 0) = initials first := by
    have same : (0 : Fin (count + 1)) = first.castSucc := Fin.ext firstOriginal.symm
    exact (congrArg anchors same).trans (sequenceAnchor_initial initials (terminals last) first)
  have terminal : anchors path.terminal = terminals last :=
    (congrArg anchors (List.Path.ofFn_terminal vertices steps True.intro)).trans
      (sequenceAnchor_terminal initials (terminals last))
  have retained := Endpoint.Reading.path_ofObservations anchors period (fun step => outputs step.val)
    (fun step => counts step.val) reading path output
    (outputOriginal.trans (congrArg Sum.sumList outputsOriginal).symm)
  rewrite [← initial, ← terminal, ← countsOriginal]
  exact retained

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Reading

end
