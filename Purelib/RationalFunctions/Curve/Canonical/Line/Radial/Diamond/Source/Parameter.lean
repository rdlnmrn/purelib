module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Parameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Integration.Program.Gaussian.Name
import Purelib.Integration.Program.Gaussian.Approximation
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction

/-!
# Retained original parameter-image source caches

The original Source and pair-parameter map index an exact tuple of their
actual image curves/preparations and weighted parameter tables, followed by
the same scaled programs, output heads and geometric views. Only literal
construction equations are stored. A builder materializes each missing
cache once; an adopter retains independently supplied caches without
constructing a Source, period, quotient or observation.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {sourceParameter targetParameter : Rational}

namespace ParameterImages

/-- Exact construction provenance for the original image curves, maps and scaled source caches.

These equations identify the actual source/map inputs of every supplied
cache. They contain no source comparison, period equality, reading or
integer-count condition.
-/
@[expose] def Conditions (change : Pair.ParameterMap Rational sourceParameter targetParameter)
    (bank : Source sourceParameter) (curves : VectorData RationalCurve 4)
    (matrices : VectorData (Matrix2 Rational) 4) (floors tangents remainders : VectorData Rational 4)
    (factor : Canonical) (coefficient : CoherentNamed) (programs : VectorData RefinementProgram 4)
    (heads : VectorData CoherentNamed 4) (sourceViews scaledViews : VectorData GeometricApproximation 4) : Prop :=
  (∀ side, curves side = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
    ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩) ∧
  (∀ side, matrices side = parameterWeights change side) ∧
  (∀ side, floors side = min (parameterWeight change side) (parameterWeight change (Quadrant.next side))) ∧
  (∀ side, tangents side = (matrices side).determinant ^ 2 / (floors side) ^ 4) ∧
  (∀ side, remainders side = ((matrices side).determinant * (matrices side).c) ^ 2 / (floors side) ^ 6) ∧
  factor = ⟨change.factor, 0⟩ ∧ coefficient = CoherentNamed.Coherence.exact factor ∧
  (∀ side, programs side = (bank.programs side).scale factor) ∧
  (∀ side, heads side = (programs side).output) ∧
  (∀ side, sourceViews side = (bank.programs side).geometric) ∧
  (∀ side, scaledViews side = (programs side).geometric)

set_option genInjectivity false in
/-- Retained weighted parameter matrices, denominator floors, tangent bounds and remainder bounds. -/
structure Weights where
  /-- The actual cached weighted parameter matrices. -/
  matrices : VectorData (Matrix2 Rational) 4
  /-- The closed-cell denominator floors computed from those same original endpoint weights. -/
  floors : VectorData Rational 4
  /-- The actual retained rational parameter tangent bounds. -/
  tangents : VectorData Rational 4
  /-- The actual retained rational parameter remainder bounds. -/
  remainders : VectorData Rational 4

set_option genInjectivity false in
/-- Retained shared scalar factor, coherent operand, scaled source programs, heads and geometric views. -/
structure Scaled where
  /-- The one shared original Gaussian scalar factor. -/
  factor : Canonical
  /-- The one shared exact coherent operand for that same factor. -/
  coefficient : CoherentNamed
  /-- The actual original scaled source programs. -/
  programs : VectorData RefinementProgram 4
  /-- The same scaled programs' retained output heads. -/
  heads : VectorData CoherentNamed 4
  /-- The independently supplied original source geometric views. -/
  sourceViews : VectorData GeometricApproximation 4
  /-- The same scaled programs' retained original geometric views. -/
  scaledViews : VectorData GeometricApproximation 4

end ParameterImages

set_option genInjectivity false in
/-- The original source/map image data and literal provenance retained as one nominal structure.

Each original Prepared already owns its actual Differential, so the structure
retains that same cache through the preparation instead of constructing a
second derivative bank. The weighted parameter tables live in `weights`, and
the shared scalar factor with scaled programs, heads and views live in `scaled`.
No target Source or observation is produced here.
-/
structure ParameterImages (change : Pair.ParameterMap Rational sourceParameter targetParameter)
    (bank : Source sourceParameter) where
  /-- The actual retained original parameter-image curves. -/
  curves : VectorData RationalCurve 4
  /-- The supplied original preparations of those same image curves. -/
  preparations : DependentVector fun side : Quadrant => Prepared (curves side) 0 1
  /-- Retained weighted parameter matrices, denominator floors, tangent bounds and remainder bounds. -/
  weights : ParameterImages.Weights
  /-- Retained shared scalar factor, coherent operand, scaled programs, heads and geometric views. -/
  scaled : ParameterImages.Scaled
  /-- The same retained image caches satisfy all their original construction equations. -/
  conditions : ParameterImages.Conditions change bank curves weights.matrices weights.floors weights.tangents
    weights.remainders scaled.factor scaled.coefficient scaled.programs scaled.heads
    scaled.sourceViews scaled.scaledViews

namespace ParameterImages

variable {change : Pair.ParameterMap Rational sourceParameter targetParameter} {bank : Source sourceParameter}

/-- The actual cached weighted parameter matrices. -/
abbrev matrices (actual : ParameterImages change bank) : VectorData (Matrix2 Rational) 4 :=
  actual.weights.matrices

/-- The closed-cell denominator floors computed from those same original endpoint weights. -/
abbrev floors (actual : ParameterImages change bank) : VectorData Rational 4 :=
  actual.weights.floors

/-- The actual retained rational parameter tangent bounds. -/
abbrev tangents (actual : ParameterImages change bank) : VectorData Rational 4 :=
  actual.weights.tangents

/-- The actual retained rational parameter remainder bounds. -/
abbrev remainders (actual : ParameterImages change bank) : VectorData Rational 4 :=
  actual.weights.remainders

/-- The one shared original Gaussian scalar factor. -/
abbrev factor (actual : ParameterImages change bank) : Canonical :=
  actual.scaled.factor

/-- The one shared exact coherent operand for that same factor. -/
abbrev coefficient (actual : ParameterImages change bank) : CoherentNamed :=
  actual.scaled.coefficient

/-- The actual original scaled source programs. -/
abbrev programs (actual : ParameterImages change bank) : VectorData RefinementProgram 4 :=
  actual.scaled.programs

/-- The same scaled programs' retained output heads. -/
abbrev heads (actual : ParameterImages change bank) : VectorData CoherentNamed 4 :=
  actual.scaled.heads

/-- The independently supplied original source geometric views. -/
abbrev sourceViews (actual : ParameterImages change bank) : VectorData GeometricApproximation 4 :=
  actual.scaled.sourceViews

/-- The same scaled programs' retained original geometric views. -/
abbrev scaledViews (actual : ParameterImages change bank) : VectorData GeometricApproximation 4 :=
  actual.scaled.scaledViews

/-- Read the actual original Differential already retained inside the same image preparation. -/
def differential (actual : ParameterImages change bank) (side : Quadrant) :=
  (actual.preparations.get side).differential

/-- The original getter reads the same supplied preparation Differential. -/
private theorem differential_eq_proof (actual : ParameterImages change bank) (side : Quadrant) :
    actual.differential side = (actual.preparations.get side).differential := rfl

/-- The retained Differential is exactly the original preparation field, without a second bank. -/
theorem differential_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.differential side = (actual.preparations.get side).differential :=
  differential_eq_proof actual side

/-- Adopt all supplied original image preparations, weighted tables, programs, heads and views once.

Only the nominal structure is allocated. Its original Source/map indices and
literal cache equations are preserved, with no derivative, curve, program,
period, quotient or observation factory.
-/
def ofCaches (curves : VectorData RationalCurve 4)
    (preparations : DependentVector fun side : Quadrant => Prepared (curves side) 0 1)
    (matrices : VectorData (Matrix2 Rational) 4) (floors tangents remainders : VectorData Rational 4)
    (factor : Canonical) (coefficient : CoherentNamed) (programs : VectorData RefinementProgram 4)
    (heads : VectorData CoherentNamed 4) (sourceViews scaledViews : VectorData GeometricApproximation 4)
    (original : Conditions change bank curves matrices floors tangents remainders factor coefficient
      programs heads sourceViews scaledViews) : ParameterImages change bank :=
  ⟨curves, preparations, ⟨matrices, floors, tangents, remainders⟩,
    ⟨factor, coefficient, programs, heads, sourceViews, scaledViews⟩, original⟩

/-- The original retained image curve is its same parameter-map axis segment. -/
theorem curves_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.curves side = parameterSegment change ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩ :=
  actual.conditions.1 side

/-- Each retained weighted matrix uses the same original parameter map. -/
theorem matrices_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.matrices side = parameterWeights change side :=
  actual.conditions.2.1 side

/-- Each retained denominator floor uses the two actual original endpoint weights. -/
theorem floors_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.floors side = min (parameterWeight change side) (parameterWeight change (Quadrant.next side)) :=
  actual.conditions.2.2.1 side

/-- Each retained tangent bound uses the same original matrix and floor. -/
theorem tangents_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.tangents side = (actual.matrices side).determinant ^ 2 / (actual.floors side) ^ 4 :=
  actual.conditions.2.2.2.1 side

/-- Each retained remainder bound uses the same original matrix and floor. -/
theorem remainders_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.remainders side =
      ((actual.matrices side).determinant * (actual.matrices side).c) ^ 2 / (actual.floors side) ^ 6 :=
  actual.conditions.2.2.2.2.1 side

/-- The shared scalar retains the original parameter-map factor. -/
theorem factor_eq (actual : ParameterImages change bank) :
    actual.factor = ⟨change.factor, 0⟩ :=
  actual.conditions.2.2.2.2.2.1

/-- The shared coherent operand is exact at that same retained scalar. -/
theorem coefficient_eq (actual : ParameterImages change bank) :
    actual.coefficient = CoherentNamed.Coherence.exact actual.factor :=
  actual.conditions.2.2.2.2.2.2.1

/-- Every retained scaled program uses its actual original source program and shared factor. -/
theorem programs_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.programs side = (bank.programs side).scale actual.factor :=
  actual.conditions.2.2.2.2.2.2.2.1 side

/-- Each supplied head belongs to the same retained scaled program. -/
theorem heads_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.heads side = (actual.programs side).output :=
  actual.conditions.2.2.2.2.2.2.2.2.1 side

/-- Each retained source view belongs to its same actual original source program. -/
theorem sourceViews_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.sourceViews side = (bank.programs side).geometric :=
  actual.conditions.2.2.2.2.2.2.2.2.2.1 side

/-- Each retained scaled view belongs to its same actual scaled source program. -/
theorem scaledViews_eq (actual : ParameterImages change bank) (side : Quadrant) :
    actual.scaledViews side = (actual.programs side).geometric :=
  actual.conditions.2.2.2.2.2.2.2.2.2.2 side

/-- The image-cache adopter retains every supplied value and the complete dependent original preparation bank. -/
theorem ofCaches_original (curves : VectorData RationalCurve 4)
    (preparations : DependentVector fun side : Quadrant => Prepared (curves side) 0 1)
    (matrices : VectorData (Matrix2 Rational) 4) (floors tangents remainders : VectorData Rational 4)
    (factor : Canonical) (coefficient : CoherentNamed) (programs : VectorData RefinementProgram 4)
    (heads : VectorData CoherentNamed 4) (sourceViews scaledViews : VectorData GeometricApproximation 4)
    (original : Conditions change bank curves matrices floors tangents remainders factor coefficient
      programs heads sourceViews scaledViews) :
    let actual := ofCaches curves preparations matrices floors tangents remainders factor coefficient programs heads
      sourceViews scaledViews original
    actual.curves = curves ∧ HEq actual.preparations preparations ∧ actual.matrices = matrices ∧
      actual.floors = floors ∧ actual.tangents = tangents ∧ actual.remainders = remainders ∧
      actual.factor = factor ∧ actual.coefficient = coefficient ∧ actual.programs = programs ∧
      actual.heads = heads ∧ actual.sourceViews = sourceViews ∧ actual.scaledViews = scaledViews :=
  ⟨rfl, HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Compute each missing original source/map image cache once with one shared scalar factor.

The actual image Prepared computes its original Differential once and owns
it thereafter. Weighted maps/floors and scalar programs are materialized
before the dependent bounds and output/view entry factories consume them.
The original source bank is read, and no target Source is reconstructed.
-/
def ofSource (change : Pair.ParameterMap Rational sourceParameter targetParameter) (bank : Source sourceParameter) :
    ParameterImages change bank :=
  let curves := vectorOfFn fun side : Quadrant => parameterSegment change
    ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
    ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩
  let preparations := DependentVector.ofFn fun side : Quadrant => Prepared.ofCurve (curves side) 0 1
  let matrices := vectorOfFn (parameterWeights change)
  let floors := vectorOfFn fun side : Quadrant =>
    min (parameterWeight change side) (parameterWeight change (Quadrant.next side))
  let tangents := vectorOfFn fun side : Quadrant => (matrices side).determinant ^ 2 / (floors side) ^ 4
  let remainders := vectorOfFn fun side : Quadrant =>
    ((matrices side).determinant * (matrices side).c) ^ 2 / (floors side) ^ 6
  let factor : Canonical := ⟨change.factor, 0⟩
  let coefficient := CoherentNamed.Coherence.exact factor
  let programs := vectorOfFn fun side : Quadrant => (bank.programs side).scale factor
  let heads := vectorOfFn fun side : Quadrant => (programs side).output
  let sourceViews := vectorOfFn fun side : Quadrant => (bank.programs side).geometric
  let scaledViews := vectorOfFn fun side : Quadrant => (programs side).geometric
  ofCaches curves preparations matrices floors tangents remainders factor coefficient programs heads
    sourceViews scaledViews ⟨vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _,
      vectorOfFn_apply _, rfl, rfl, vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _, vectorOfFn_apply _⟩

namespace Prefix

/-- Literal construction equations for the same original parameter-image prefix caches.

The interval Preparation is retained independently at its actual curve and
endpoints. No canonical preparation, differential equality to a new bank,
source comparison, normalized reading or selected integer is a premise.
-/
@[expose] def Conditions {phase : Direction sourceParameter} (images : ParameterImages change bank)
    (arc : Endpoint.Prefix bank phase) (matrix : Matrix2 Rational) (tangent remainder : Rational)
    (program : RefinementProgram) (head : CoherentNamed) (sourceView scaledView : GeometricApproximation) : Prop :=
  matrix = Parameter.restrict (images.matrices arc.quadrant) 0 arc.time ∧
  tangent = matrix.determinant ^ 2 / (images.floors arc.quadrant) ^ 4 ∧
  remainder = (matrix.determinant * matrix.c) ^ 2 / (images.floors arc.quadrant) ^ 6 ∧
  program = arc.program.scale images.factor ∧ head = program.output ∧
  sourceView = arc.program.geometric ∧ scaledView = program.geometric

end Prefix

set_option genInjectivity false in
/-- A source/map image bank retains the actual original prefix interval, map, program, head and sampling views.

This nominal structure is indexed by the original Prefix and image bank. An
adopter preserves the supplied complete Preparation; the computing builder
restricts the already retained parent Preparation and its Differential once.
-/
structure Prefix {phase : Direction sourceParameter} (images : ParameterImages change bank)
    (arc : Endpoint.Prefix bank phase) where
  /-- The complete supplied original prefix interval Preparation. -/
  interval : Prepared (images.curves arc.quadrant) 0 arc.time
  /-- The same original restricted parameter matrix. -/
  matrix : Matrix2 Rational
  /-- The same retained prefix tangent bound. -/
  tangent : Rational
  /-- The same retained prefix remainder bound. -/
  remainder : Rational
  /-- The original prefix's retained scaled source program. -/
  program : RefinementProgram
  /-- The same scaled prefix program's retained output head. -/
  head : CoherentNamed
  /-- The retained original prefix program's actual geometric view. -/
  sourceView : GeometricApproximation
  /-- The same retained scaled prefix program's actual geometric view. -/
  scaledView : GeometricApproximation
  /-- Every retained prefix cache satisfies its literal original construction equation. -/
  conditions : Prefix.Conditions images arc matrix tangent remainder program head sourceView scaledView

namespace Prefix

variable {phase : Direction sourceParameter} {images : ParameterImages change bank} {arc : Endpoint.Prefix bank phase}

/-- The retained prefix matrix restricts the same original full-side weighted map. -/
theorem matrix_eq (actual : Prefix images arc) :
    actual.matrix = Parameter.restrict (images.matrices arc.quadrant) 0 arc.time := actual.conditions.1

/-- The retained prefix tangent bound uses its same matrix and inherited whole-cell denominator floor. -/
theorem tangent_eq (actual : Prefix images arc) :
    actual.tangent = actual.matrix.determinant ^ 2 / (images.floors arc.quadrant) ^ 4 := actual.conditions.2.1

/-- The retained prefix remainder bound uses its same matrix and inherited whole-cell denominator floor. -/
theorem remainder_eq (actual : Prefix images arc) :
    actual.remainder = (actual.matrix.determinant * actual.matrix.c) ^ 2 / (images.floors arc.quadrant) ^ 6 :=
  actual.conditions.2.2.1

/-- The retained prefix program scales the same actual original source program by the image bank's shared factor. -/
theorem program_eq (actual : Prefix images arc) : actual.program = arc.program.scale images.factor :=
  actual.conditions.2.2.2.1

/-- The supplied prefix head belongs to the same retained scaled program. -/
theorem head_eq (actual : Prefix images arc) : actual.head = actual.program.output := actual.conditions.2.2.2.2.1

/-- The retained original sampling view belongs to the same actual prefix program. -/
theorem sourceView_eq (actual : Prefix images arc) : actual.sourceView = arc.program.geometric :=
  actual.conditions.2.2.2.2.2.1

/-- The retained scaled sampling view belongs to the same actual scaled program. -/
theorem scaledView_eq (actual : Prefix images arc) : actual.scaledView = actual.program.geometric :=
  actual.conditions.2.2.2.2.2.2

/-- Adopt all actual prefix caches without reconstructing a Preparation, program, head or view.

Only the exact tuple is allocated. The complete supplied original interval
and all caches retain their original source/image/Prefix indices; the
constructor stores only their literal original construction equations.
-/
def ofCaches (interval : Prepared (images.curves arc.quadrant) 0 arc.time) (matrix : Matrix2 Rational)
    (tangent remainder : Rational) (program : RefinementProgram) (head : CoherentNamed)
    (sourceView scaledView : GeometricApproximation)
    (original : Conditions images arc matrix tangent remainder program head sourceView scaledView) :
    Prefix images arc :=
  ⟨interval, matrix, tangent, remainder, program, head, sourceView, scaledView, original⟩

/-- Prefix adoption preserves the complete original interval and every supplied cache. -/
theorem ofCaches_original (interval : Prepared (images.curves arc.quadrant) 0 arc.time) (matrix : Matrix2 Rational)
    (tangent remainder : Rational) (program : RefinementProgram) (head : CoherentNamed)
    (sourceView scaledView : GeometricApproximation)
    (original : Conditions images arc matrix tangent remainder program head sourceView scaledView) :
    let actual := ofCaches interval matrix tangent remainder program head sourceView scaledView original
    HEq actual.interval interval ∧ actual.matrix = matrix ∧ actual.tangent = tangent ∧
      actual.remainder = remainder ∧ actual.program = program ∧ actual.head = head ∧
      actual.sourceView = sourceView ∧ actual.scaledView = scaledView :=
  ⟨HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Compute genuinely missing prefix caches once from the same retained image bank and original Prefix.

The actual parent Preparation is restricted once, preserving its original
Differential. The same map/floor/factor and original prefix program are
read once before constructing its scaled program, head and two views.
No Source, quarter preparation, period, quotient or observation is rebuilt.
-/
def ofImages (images : ParameterImages change bank) (arc : Endpoint.Prefix bank phase) : Prefix images arc :=
  let interval := (images.preparations.get arc.quadrant).restrict 0 arc.time
  let matrix := Parameter.restrict (images.matrices arc.quadrant) 0 arc.time
  let floor := images.floors arc.quadrant
  let tangent := matrix.determinant ^ 2 / floor ^ 4
  let remainder := (matrix.determinant * matrix.c) ^ 2 / floor ^ 6
  let originalProgram := arc.program
  let program := originalProgram.scale images.factor
  let head := program.output
  let sourceView := originalProgram.geometric
  let scaledView := program.geometric
  ofCaches interval matrix tangent remainder program head sourceView scaledView ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Prefix computation retains the actual Differential of the same supplied parent preparation. -/
private theorem ofImages_differential_proof (images : ParameterImages change bank) (arc : Endpoint.Prefix bank phase) :
    (ofImages images arc).interval.differential = (images.preparations.get arc.quadrant).differential := rfl

/-- The computed prefix interval reads its same original parent Differential cache. -/
theorem ofImages_differential (images : ParameterImages change bank) (arc : Endpoint.Prefix bank phase) :
    (ofImages images arc).interval.differential = (images.preparations.get arc.quadrant).differential :=
  ofImages_differential_proof images arc

end Prefix

end ParameterImages

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
