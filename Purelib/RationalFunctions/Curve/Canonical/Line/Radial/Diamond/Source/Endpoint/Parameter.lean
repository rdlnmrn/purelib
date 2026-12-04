module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Tactic.Ring

/-!
# Original canonical prefixes under positive parameter transport

Both actual retained prefix banks keep their original direction, side,
parameter, preparation and program owners. Positive diagonal geometry
derives the same selected side and the true weighted endpoint parameter;
neither a scanner count nor a source or normalized reading relation is
an input.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {source target : Rational}

/-- Two original prefixes of a direction and its positive transport retain the same actual selected quadrant.

The new direction's true positive normalization and the retained parameter
factor preserve the selector's two coordinate signs, including its axis
and included positive-cut conventions.
-/
theorem transport_quadrant (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    {sourceBank : Source source} {targetBank : Source target} {phase : Direction source}
    (first : Prefix sourceBank phase) (last : Prefix targetBank (Direction.transport change phase)) :
    last.quadrant = first.quadrant := by
  have length := (change.apply phase.value).l1Norm_pos (change.apply_nonzero phase.value phase.nonzero)
  have inverse := Field.inv_pos_direct length
  have coordinates :
      (⟨(Direction.transport change phase).value.re, (Direction.transport change phase).value.im⟩ : Point Rational) =
        ⟨(change.apply phase.value).l1Norm⁻¹ * phase.value.re,
          ((change.apply phase.value).l1Norm⁻¹ * change.factor) * phase.value.im⟩ := by
    apply Point.ext
    · rfl
    · change (change.apply phase.value).l1Norm⁻¹ * (change.factor * phase.value.im) = _
      ring1
  exact last.quadrant_eq.trans ((congrArg (fun point : Point Rational => (Quadrant.select point).val)
    coordinates).trans ((Quadrant.select_diagonal ⟨phase.value.re, phase.value.im⟩ _ _ inverse
      (Arithmetic.mul_pos_direct inverse positive)).trans first.quadrant_eq.symm))

/-- The actual transported prefix endpoint is the original side's weighted rational parameter image.

The same raw parameter-map image supplies the target radial fraction.
Original prefix normalization identifies its two source local coordinates,
while the actual axis weights give the exact numerator and denominator.
Both original prefix caches remain untouched.
-/
theorem transport_time (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    {sourceBank : Source source} {targetBank : Source target} {phase : Direction source}
    (first : Prefix sourceBank phase) (last : Prefix targetBank (Direction.transport change phase)) :
    last.time = Parameter.value (parameterWeights change first.quadrant) first.time := by
  have original := last.parameter_eq_pair (change.apply phase.value)
    (change.apply_nonzero phase.value phase.nonzero) rfl
  rewrite [transport_quadrant change positive first last] at original
  have coordinates := parameterWeight_local change first.quadrant
    (⟨phase.value.re, phase.value.im⟩ : Canonical)
  change Quadrant.unrotate first.quadrant
      ⟨(change.apply phase.value).re, (change.apply phase.value).im⟩ = _ at coordinates
  rewrite [coordinates] at original
  have initial : (Quadrant.unrotate first.quadrant ⟨phase.value.re, phase.value.im⟩).x = 1 - first.time := by
    calc
      _ = ((Quadrant.unrotate first.quadrant ⟨phase.value.re, phase.value.im⟩).x +
          (Quadrant.unrotate first.quadrant ⟨phase.value.re, phase.value.im⟩).y) -
            (Quadrant.unrotate first.quadrant ⟨phase.value.re, phase.value.im⟩).y := by ring1
      _ = _ := congrArg₂ (fun before after : Rational => before - after) first.radius_eq_one first.time_eq.symm
  rewrite [initial, ← first.time_eq] at original
  exact original.trans ((Parameter.endpointWeights_value (parameterWeight change first.quadrant)
    (parameterWeight change (Quadrant.next first.quadrant)) first.time).symm.trans
      (congrArg (fun matrix => Parameter.value matrix first.time) (parameterWeights_eq change first.quadrant)).symm)

/-- Genuine original prefix programs scale by the same retained positive parameter factor.

Both original Prefix values supply their true side selection, endpoint and
whole-cell admission. Their actual quotient image geometry derives the
comparison of the two independently retained prefix sources. The supplied
scaled program, three output heads and two geometric views are the actual
cached operands; no prefix, program, preparation or observer is replayed.
-/
def transport_output (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    {sourceBank : Source source} {targetBank : Source target} {phase : Direction source}
    (first : Prefix sourceBank phase) (last : Prefix targetBank (Direction.transport change phase))
    {image : RationalCurve}
    (image_eq : image = parameterSegment change ⟨(Quadrant.axis first.quadrant).x,
      (Quadrant.axis first.quadrant).y⟩ ⟨(Quadrant.axis (Quadrant.next first.quadrant)).x,
        (Quadrant.axis (Quadrant.next first.quadrant)).y⟩)
    (wholeImage : Prepared image 0 1) (imageInterval : Prepared image 0 first.time)
    (matrix : Matrix2 Rational) (matrix_eq : matrix = parameterWeights change first.quadrant)
    (floor : Rational) (floor_eq : floor = min (parameterWeight change first.quadrant)
      (parameterWeight change (Quadrant.next first.quadrant)))
    (restricted : Matrix2 Rational) (restricted_eq : restricted = Parameter.restrict matrix 0 first.time)
    (tangent remainder : Rational) (tangent_eq : tangent = restricted.determinant ^ 2 / floor ^ 4)
    (remainder_eq : remainder = (restricted.determinant * restricted.c) ^ 2 / floor ^ 6)
    (factor : Canonical) (factor_eq : factor = ⟨change.factor, 0⟩)
    (scaled : RefinementProgram) (scaled_eq : scaled = first.program.scale factor)
    (sourceOutput targetOutput scaledOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = first.program.output) (targetOriginal : targetOutput = last.program.output)
    (scaledOriginal : scaledOutput = scaled.output) (sourceGeometric scaledGeometric : GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = first.program.geometric)
    (scaledGeometricOriginal : scaledGeometric = scaled.geometric) :
    NamedEquivalent targetOutput.name (Arithmetic.Mul.scaleName factor sourceOutput).name := by
  have sameQuadrant := transport_quadrant change positive first last
  let targetInterval := last.prepared.cast (congrArg targetBank.curves sameQuadrant)
  have targetAdmitted : last.program.Admits (targetInterval.turningCoefficient target) :=
    last.admitted.congr (fun time _lower _upper => last.prepared.turningCoefficient_congr targetInterval
      (congrArg targetBank.curves sameQuadrant) rfl rfl target time)
  have endpoints := Parameter.endpointWeights_endpoints (parameterWeight change first.quadrant)
    (parameterWeight change (Quadrant.next first.quadrant))
    (parameterWeight_positive change positive first.quadrant)
    (parameterWeight_positive change positive (Quadrant.next first.quadrant))
  have initial : (0 : Rational) = Parameter.value matrix 0 :=
    endpoints.1.symm.trans (congrArg (fun actual => Parameter.value actual 0)
      (matrix_eq.trans (parameterWeights_eq change first.quadrant))).symm
  have terminal : last.time = Parameter.value matrix first.time :=
    (transport_time change positive first last).trans
      (congrArg (fun actual => Parameter.value actual first.time) matrix_eq).symm
  let comparison := parameter_weighted_interval change sourceBank targetBank positive first.quadrant image_eq
    wholeImage matrix matrix_eq floor floor_eq 0 first.time ⟨by decide, by decide⟩ first.bounds 0 last.time
    initial terminal first.prepared targetInterval imageInterval restricted restricted_eq tangent remainder
    tangent_eq remainder_eq first.program last.program scaled
    (scaled_eq.trans (congrArg (fun scalar => first.program.scale scalar) factor_eq)) first.admitted targetAdmitted
    targetOutput scaledOutput targetOriginal scaledOriginal
  let scaleComparison := Program.Comparison.scaleProgram_output_equivalent_ofObservations factor first.program
    scaled scaled_eq sourceOutput scaledOutput sourceGeometric scaledGeometric
    sourceOriginal scaledOriginal sourceGeometricOriginal scaledGeometricOriginal
  exact comparison.trans scaleComparison.symm

/-- Genuine quarter and prefix comparisons scale both retained raw endpoint folds in their original occurrence order.

The two actual Prefix values derive their selected-quadrant equality. Each
materialized quarter comparison and the one actual prefix comparison act
on the supplied original head banks. The same supplied occurrence word and
both independently retained whole folds remain operands; only paired proper
tails are constructed. No whole-source, period, count or reading relation is
an input, and no source program or observation is replayed.
-/
def transport_raw_output (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    {sourceBank : Source source} {targetBank : Source target} {phase : Direction source}
    (first : Prefix sourceBank phase) (last : Prefix targetBank (Direction.transport change phase))
    (factor : CoherentNamed) (sourceHeads targetHeads : VectorData CoherentNamed 4)
    (sourcePrefix targetPrefix : CoherentNamed)
    (quarters : DependentVector (fun side : Quadrant => NamedEquivalent (targetHeads side).name
      (CoherentNamed.mul factor (sourceHeads side)).name))
    (prefixMeaning : NamedEquivalent targetPrefix.name (CoherentNamed.mul factor sourcePrefix).name)
    (word : List (Option Quadrant)) (wordOriginal : word = occurrences first.quadrant)
    (sourceRaw targetRaw : CoherentNamed)
    (sourceOriginal : sourceRaw = (folds sourceBank first.quadrant first.program sourceHeads sourcePrefix).1)
    (targetOriginal : targetRaw = (folds targetBank last.quadrant last.program targetHeads targetPrefix).1) :
    NamedEquivalent targetRaw.name (CoherentNamed.mul factor sourceRaw).name := by
  have same := transport_quadrant change positive first last
  have before : sourceRaw = Sum.sumList (word.map (observation sourceHeads sourcePrefix)) :=
    sourceOriginal.trans ((folds_observations sourceBank first.quadrant first.program sourceHeads sourcePrefix).trans
      (congrArg (fun items => Sum.sumList (items.map (observation sourceHeads sourcePrefix))) wordOriginal).symm)
  have targetWord : word = occurrences last.quadrant :=
    wordOriginal.trans (congrArg occurrences same).symm
  have after : targetRaw = Sum.sumList (word.map (observation targetHeads targetPrefix)) :=
    (targetOriginal.trans (folds_observations targetBank last.quadrant last.program targetHeads targetPrefix)).trans
      (congrArg (fun items => Sum.sumList (items.map (observation targetHeads targetPrefix))) targetWord).symm
  let compare : ∀ item, NamedEquivalent (observation targetHeads targetPrefix item).name
      (CoherentNamed.mul factor (observation sourceHeads sourcePrefix item)).name := fun item =>
    match item with
    | none => prefixMeaning
    | some side => quarters.get side
  exact Sum.scaled_ofObservations (observation sourceHeads sourcePrefix) (observation targetHeads targetPrefix)
    factor compare word sourceRaw targetRaw before after

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
