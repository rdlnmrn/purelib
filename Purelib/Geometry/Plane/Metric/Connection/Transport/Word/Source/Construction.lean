module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
import Purelib.Integration.Program.Gaussian.Admission

public import Purelib.Geometry.Plane.Metric.Connection.Transport
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Angular.Source
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Admission.Sum
public import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Integration.Partition.Uniform.Grid
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bounds
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane

/-!
# Original indexed source caches for physical transport words

Each original entry indexes its retained frozen coefficient, signed span,
Cayley expression and source program. Exact dependent tuples distinguish
these source caches from the original physical Step.Values. Materialized
original dependent vectors store each actual occurrence once and preserve
its original index, including repeated positions.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Uniform
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {differential : path.curve.Differential}

open Purelib.Riemann.Periods
open Purelib.Approximation.Gaussian.Coherent.Additive

namespace Entry

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}

namespace AngularSource

/-- The exact paired expression and dependent programme factories of one original frozen source.

This is an index over the original functions. Its dependent second
component consumes the actual expression equation; no source cache fields
or observations are copied into a replacement runtime owner.
-/
abbrev Factory : Type :=
  Σ expression : Rational → Rational → RationalPolynomial,
    (frozen width : Rational) → (value : RationalPolynomial) →
      value = expression frozen width → RefinementProgram

end AngularSource

set_option genInjectivity false in
/-- The specification equalities retained by an `AngularSource`. -/
structure AngularSourceLaws (entry : Entry scale path differential coefficient rotationFactory normalizerFamily)
    (factory : AngularSource.Factory) (frozen width : Rational) (expression : RationalPolynomial)
    (program : RefinementProgram) : Prop where
  /-- The stored scalar is the same original physical step's frozen coefficient. -/
  frozen_eq : frozen = entry.values.frozenCoefficient
  /-- The stored signed span is read from the original occurrence endpoints. -/
  width_eq : width = entry.interval.finish - entry.interval.start
  /-- The retained expression has the actual original frozen coefficient and signed interval span. -/
  expression_eq : expression = factory.1 frozen width
  /-- The actual source program has its original constructor provenance from those same retained coefficient tables. -/
  program_eq : program = factory.2 frozen width expression expression_eq

set_option genInjectivity false in
/-- Original frozen, span, expression and program caches indexed by the same actual physical step occurrence.

The four original values have distinct runtime construction boundaries.
Their provenance equations are erased; neither the original interval nor
its Step.Values is copied or reconstructed by this view.
-/
structure AngularSource (entry : Entry scale path differential coefficient rotationFactory normalizerFamily)
    (factory : AngularSource.Factory := ⟨Step.Angular.expression, Step.Angular.ofExpression⟩) : Type where
  /-- The original frozen scalar stored by this source occurrence. -/
  frozen : Rational
  /-- The same original signed span stored before expression and source construction. -/
  width : Rational
  /-- The actual once-retained original Cayley coefficient tables. -/
  expression : RationalPolynomial
  /-- The original reciprocal source program without rebuilding its expressions or stages. -/
  program : RefinementProgram
  /-- The retained specification equalities for the angular source caches. -/
  laws : AngularSourceLaws entry factory frozen width expression program

namespace AngularSource

variable {entry : Entry scale path differential coefficient rotationFactory normalizerFamily} {factory : Factory}

/-- The stored scalar is the same original physical step's frozen coefficient. -/
theorem frozen_eq (source : AngularSource entry factory) :
    source.frozen = entry.values.frozenCoefficient :=
  source.laws.frozen_eq

/-- The stored signed span is read from the original occurrence endpoints. -/
theorem width_eq (source : AngularSource entry factory) :
    source.width = entry.interval.finish - entry.interval.start :=
  source.laws.width_eq

/-- The retained expression has the actual original frozen coefficient and signed interval span. -/
theorem expression_eq (source : AngularSource entry factory) :
    source.expression = factory.1 source.frozen source.width :=
  source.laws.expression_eq

/-- The actual source program has its original constructor provenance from those same retained coefficient tables. -/
theorem program_eq (source : AngularSource entry factory) :
    source.program = factory.2 source.frozen source.width source.expression source.expression_eq :=
  source.laws.program_eq

/-- Adopt all actual source caches through their exact original constructor equations. -/
def ofProgram (entry : Entry scale path differential coefficient rotationFactory normalizerFamily) (factory : Factory)
    (frozen width : Rational)
    (frozen_eq : frozen = entry.values.frozenCoefficient)
    (width_eq : width = entry.interval.finish - entry.interval.start) (expression : RationalPolynomial)
    (expression_eq : expression = factory.1 frozen width) (program : RefinementProgram)
    (program_eq : program = factory.2 frozen width expression expression_eq) : AngularSource entry factory :=
  ⟨frozen, width, expression, program, ⟨frozen_eq, width_eq, expression_eq, program_eq⟩⟩

/-- Compute each source cache once from the same retained original physical entry. -/
def ofEntry (entry : Entry scale path differential coefficient rotationFactory normalizerFamily)
    (factory : Factory := ⟨Step.Angular.expression, Step.Angular.ofExpression⟩) : AngularSource entry factory :=
  let frozen := entry.values.frozenCoefficient
  let width := entry.interval.finish - entry.interval.start
  let expression := factory.1 frozen width
  let program := factory.2 frozen width expression rfl
  ofProgram entry factory frozen width rfl rfl expression rfl program rfl

/-- Cache adoption returns the complete supplied original frozen/span/expression/programme record. -/
private theorem ofProgram_original_value (entry : Entry scale path differential coefficient rotationFactory
    normalizerFamily)
    (factory : Factory) (frozen width : Rational)
    (frozen_eq : frozen = entry.values.frozenCoefficient)
    (width_eq : width = entry.interval.finish - entry.interval.start) (expression : RationalPolynomial)
    (expression_eq : expression = factory.1 frozen width) (program : RefinementProgram)
    (program_eq : program = factory.2 frozen width expression expression_eq) :
    ofProgram entry factory frozen width frozen_eq width_eq expression expression_eq program program_eq =
      (⟨frozen, width, expression, program,
        ⟨frozen_eq, width_eq, expression_eq, program_eq⟩⟩ : AngularSource entry factory) := rfl

/-- The opaque equality law retains the same complete original cached value. -/
theorem ofProgram_original (entry : Entry scale path differential coefficient rotationFactory normalizerFamily)
    (factory : Factory) (frozen width : Rational)
    (frozen_eq : frozen = entry.values.frozenCoefficient)
    (width_eq : width = entry.interval.finish - entry.interval.start) (expression : RationalPolynomial)
    (expression_eq : expression = factory.1 frozen width) (program : RefinementProgram)
    (program_eq : program = factory.2 frozen width expression expression_eq) :
    ofProgram entry factory frozen width frozen_eq width_eq expression expression_eq program program_eq =
      (⟨frozen, width, expression, program,
        ⟨frozen_eq, width_eq, expression_eq, program_eq⟩⟩ : AngularSource entry factory) := by
  exact ofProgram_original_value entry factory frozen width frozen_eq width_eq expression expression_eq
    program program_eq

/-- The default builder preserves the complete original circle-source construction on every supplied entry. -/
private theorem ofEntry_default_original_value (entry : Entry scale path differential coefficient rotationFactory
    normalizerFamily) :
    ofEntry entry =
      let frozen := entry.values.frozenCoefficient
      let width := entry.interval.finish - entry.interval.start
      let expression := Step.Angular.expression frozen width
      let program := Step.Angular.ofExpression frozen width expression rfl
      (⟨frozen, width, expression, program, ⟨rfl, rfl, rfl, rfl⟩⟩ : AngularSource entry) := rfl

/-- The opaque equality law retains the same complete original cached value. -/
theorem ofEntry_default_original (entry : Entry scale path differential coefficient rotationFactory normalizerFamily) :
    ofEntry entry =
      let frozen := entry.values.frozenCoefficient
      let width := entry.interval.finish - entry.interval.start
      let expression := Step.Angular.expression frozen width
      let program := Step.Angular.ofExpression frozen width expression rfl
      (⟨frozen, width, expression, program, ⟨rfl, rfl, rfl, rfl⟩⟩ : AngularSource entry) := by
  exact ofEntry_default_original_value entry

variable {entry : Entry scale path differential}

/-- The original source payment scale is exactly the squared stored frozen coefficient times actual interval span. -/
theorem program_errorScale (source : AngularSource entry) :
    source.program.errorScale = 4 * (source.frozen * source.width) ^ 2 := by
  rewrite [source.program_eq]
  exact Step.Angular.ofExpression_errorScale source.frozen source.width source.expression source.expression_eq

/-- Original quotient value certificates give the same actual source program its squared-span scale bound. -/
theorem program_errorScale_le (source : AngularSource entry) (domain : Step.Domain scale map entry.interval.start)
    (retained : RationalPolynomial) (original : retained = Step.angularExpression scale map) (floor bound : Rational)
    (bounds : retained.ValueBounds (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor bound) :
    source.program.errorScale ≤ 4 * (bound / floor) * source.width ^ 2 := by
  have value := Step.angular_value_bound scale path differential entry.interval.start domain retained original
    floor bound bounds
  have frozen := congrArg (fun scalar : Rational => scalar ^ 2)
    (source.frozen_eq.trans entry.values.frozenCoefficient_eq)
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct (frozen.trans_le value)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (Arithmetic.sq_nonneg_direct source.width))
  apply (source.program_errorScale.trans (show 4 * (source.frozen * source.width) ^ 2 =
    source.frozen ^ 2 * (4 * source.width ^ 2) by ring1)).trans_le
  exact paid.trans_eq (by ring1)

/-- A supplied actual source cache admits the genuine negative angular differential of its same physical path.

The retained point, tangent, prefix, curve differential and source program
stay original. Physical domains and the original interval chain derive the
signed Cayley coefficient identity rather than assuming a source equality.
-/
theorem admits {bank : Bank scale path differential} (reading : Path bank) (index : Path.Index bank)
    (source : AngularSource (reading.entry index)) (circleDifferential : (Circle.circle 1).Differential)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (physicalDomain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Step.Domain scale map (Affine.sourceParameter
        (reading.entry index).interval parameter)) :
    source.program.Admits (fun parameter =>
      let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
      let time := Affine.sourceParameter (reading.entry index).interval parameter
      let point := reading.point index time
      let tangent := reading.tangent index time
      (⟨-span * Turn.Differential.eta
        (⟨point.re, point.im⟩ : Pair Rational 1) ⟨tangent.re, tangent.im⟩, 0⟩ :
          Canonical)) :=
  reading.angularSource_admits index source.frozen source.width source.frozen_eq source.width_eq source.expression
    source.expression_eq source.program source.program_eq circleDifferential start finish chain startDomain domains
    physicalDomain

section QuadraticError

open Purelib.RationalFunctions.Curve.RationalCurve

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational} {determinant : Rational}
  {entry : Entry scale path differential coefficient (Step.Gram.rotation determinant)}

/-- Actual coefficient bounds pay the same retained positive-parameter source's affine discrepancy.

The original source tables, frozen coefficient and signed width are not
reconstructed. True original rotation jets and quotient value/secant
certificates derive a fourth-width coefficient payment, independently of
every source observation stage or requested output comparison.
-/
theorem quadratic_error_le (positive : 0 < determinant)
    (angular : AngularSource entry
      ⟨Step.Angular.Quadratic.expression determinant, Step.Angular.Quadratic.ofExpression determinant positive⟩)
    (circle : (Circle.quadratic determinant).Differential) (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (secantNonnegative : 0 ≤ secantBound)
    (valueNonnegative : 0 ≤ valueBound) (time parameter : Rational)
    (affineTime : time = entry.interval.start + angular.width * parameter)
    (lower : entry.interval.start ≤ time) (upper : time ≤ entry.interval.finish)
    (widthLe : entry.interval.finish - entry.interval.start ≤ 1)
    (startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate entry.interval.start))
    (timeDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (startOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate entry.interval.start) =
      (⟨coefficient entry.interval.start, 0⟩ : Canonical))
    (timeOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor secantBound)
    (value : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate entry.interval.start) floor valueBound) :
    Gaussian.Norm.Basic.normSq
      ((⟨angular.width * coefficient time, 0⟩ : Canonical) - angular.expression.eval ⟨parameter, 0⟩) ≤
        Quadratic.angularScale determinant floor secantBound valueBound * angular.width ^ 4 / determinant := by
  have actual := entry.quadratic_angular_defect_unit_le positive circle expression floor secantBound valueBound
    secantNonnegative valueNonnegative time lower upper widthLe startDefined timeDefined startOriginal
    timeOriginal secant value
  have defect := Step.Gram.rotation_defect_norm positive circle (coefficient entry.interval.start)
    entry.interval.start (entry.values.rotationDifferential.cast entry.values.rotation_eq) time (coefficient time)
  rewrite [Differential.cast_tangent, ← congrArg (fun curve => curve.point time) entry.values.rotation_eq] at defect
  rewrite [defect] at actual
  have frozen : angular.frozen = coefficient entry.interval.start :=
    angular.frozen_eq.trans entry.values.quadratic_frozenCoefficient_eq
  have sourceValue : angular.expression.eval ⟨parameter, 0⟩ =
      (⟨angular.frozen * angular.width /
        (1 + determinant * (angular.frozen * angular.width * parameter / 2) ^ 2), 0⟩ : Canonical) := by
    rewrite [angular.expression_eq]
    exact Step.Angular.Quadratic.eval determinant positive angular.frozen angular.width parameter
  have scalar : Gaussian.Norm.Basic.normSq
      ((⟨angular.width * coefficient time, 0⟩ : Canonical) - angular.expression.eval ⟨parameter, 0⟩) * determinant =
      angular.width ^ 2 * (determinant *
        (coefficient time - coefficient entry.interval.start /
          (1 + determinant * (-coefficient entry.interval.start * (time - entry.interval.start) / 2) ^ 2)) ^ 2) := by
    rewrite [sourceValue, Gaussian.Norm.Basic.normSq_eq_canonical]
    dsimp only [Canonical.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    have half : (-coefficient entry.interval.start * (time - entry.interval.start) / 2) ^ 2 =
        (angular.frozen * angular.width * parameter / 2) ^ 2 := by
      rewrite [affineTime, ← frozen]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rewrite [half, ← frozen]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  apply (Fraction.Order.Field.le_div_iff_pos positive).mpr
  apply scalar.trans_le
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct actual (Arithmetic.sq_nonneg_direct angular.width)
  rewrite [← angular.width_eq] at weighted
  exact weighted.trans_eq (by ring1)

end QuadraticError

section UnitTraversal

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational}
  {determinant : Rational} {normalizerFamily : Rational → RationalMap}
  {entry : Entry scale path differential coefficient (Step.Gram.rotation determinant) normalizerFamily}
  {factory : Factory}

/-- The same retained rotation has the frozen scalar stored in its actual source occurrence. -/
theorem rotation_original (source : AngularSource entry factory) :
    entry.values.rotation = Step.Gram.rotation determinant source.frozen entry.interval.start :=
  entry.values.rotation_eq.trans
    (congrArg (fun frozen => Step.Gram.rotation determinant frozen entry.interval.start)
      (source.frozen_eq.trans entry.values.quadratic_frozenCoefficient_eq).symm)

/-- The original signed occurrence determines its actual affine unit-parameter polynomial. -/
@[expose] def unitParameter (source : AngularSource entry factory) : DensePolynomial Canonical :=
  ⟨[⟨source.width, 0⟩, ⟨entry.interval.start, 0⟩]⟩

/-- The same retained affine polynomial evaluates at the original occurrence time for either width sign. -/
theorem unitParameter_eval (source : AngularSource entry factory) (time : Rational) :
    source.unitParameter.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate (entry.interval.start + source.width * time) := by
  dsimp only [unitParameter, DensePolynomial.eval, DensePolynomial.evalCoeffs, List.foldl,
    Gaussian.Cast.Path.ofCoordinate]
  apply Canonical.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- Its genuine formal polynomial derivative is the same cached signed width, including zero. -/
theorem unitParameter_derivative (source : AngularSource entry factory) (time : Rational) :
    (Gaussian.Derivative.derivative source.unitParameter).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨source.width, 0⟩ : Canonical) := by
  change (Derivative.derivative source.unitParameter).eval _ = _
  rewrite [Derivative.eval_derivative]
  dsimp only [unitParameter, Derivative.evalDerivativeCoeffs, List.foldl, Derivative.evalDerivativeStep]
  ring1

namespace Traversal

variable (source : AngularSource entry factory)

set_option genInjectivity false in
/-- Retained affine unit-parameter polynomial, composed curve, differential and turning preparation data. -/
structure PreparationData where
  /-- The SAME retained affine unit-parameter polynomial. -/
  parameter : DensePolynomial Canonical
  /-- The SAME actual composed quotient curve. -/
  curve : RationalCurve
  /-- Its same retained quotient Differential, independently of the original rotation Differential. -/
  data : curve.Differential
  /-- Its same original turning preparation without another cleared-edge construction. -/
  prepared : Prepared curve 0 1

set_option genInjectivity false in
/-- Exact factory equations certifying all four retained unit-traversal caches. -/
structure PreparationLaws (values : PreparationData) : Prop where
  /-- Every supplied cache retains the true original affine parameter equation. -/
  parameter_eq : values.parameter = source.unitParameter
  /-- Every supplied composed curve retains the actual original rotation and the SAME retained affine map. -/
  curve_eq : values.curve = entry.values.rotation.precompose values.parameter
  /-- The saved quotient Differential retains its complete original constructor equation. -/
  data_eq : values.data = RationalCurve.Differential.ofCurve values.curve
  /-- The saved preparation retains the SAME supplied Differential in its original constructor equation. -/
  prepared_eq : values.prepared = Prepared.ofDifferential values.data 0 1

set_option genInjectivity false in
/-- Retain the missing affine map, composed curve, quotient Differential and preparation exactly once.

These four dependent original objects have distinct construction boundaries.
The parent Entry and AngularSource remain indices, so no rotation, source
programme, original Differential or interval is copied into another owner.
-/
structure Preparation where
  /-- The four retained unit-traversal cache values. -/
  values : PreparationData
  /-- The exact original factory equations for the retained values. -/
  laws : PreparationLaws source values

namespace Preparation

/-- Read the SAME retained affine unit-parameter polynomial. -/
abbrev parameter {source : AngularSource entry factory} (saved : Preparation source) :
    DensePolynomial Canonical :=
  saved.values.parameter

/-- Read the SAME actual composed quotient curve. -/
abbrev curve {source : AngularSource entry factory} (saved : Preparation source) : RationalCurve :=
  saved.values.curve

/-- Read its same retained quotient Differential, independently of the original rotation Differential. -/
abbrev data {source : AngularSource entry factory} (saved : Preparation source) :
    saved.curve.Differential :=
  saved.values.data

/-- Read its same original turning preparation without another cleared-edge construction. -/
abbrev prepared {source : AngularSource entry factory} (saved : Preparation source) :
    Prepared saved.curve 0 1 :=
  saved.values.prepared

/-- Every supplied cache retains the true original affine parameter equation. -/
theorem parameter_original {source : AngularSource entry factory} (saved : Preparation source) :
    saved.parameter = source.unitParameter := saved.laws.parameter_eq

/-- Every supplied composed curve retains the actual original rotation and the SAME retained affine map. -/
theorem curve_original {source : AngularSource entry factory} (saved : Preparation source) :
    saved.curve = entry.values.rotation.precompose saved.parameter := saved.laws.curve_eq

/-- The saved quotient Differential retains its complete original constructor equation. -/
theorem data_original {source : AngularSource entry factory} (saved : Preparation source) :
    saved.data = RationalCurve.Differential.ofCurve saved.curve := saved.laws.data_eq

/-- The saved preparation retains the SAME supplied Differential in its original constructor equation. -/
theorem prepared_original {source : AngularSource entry factory} (saved : Preparation source) :
    saved.prepared = Prepared.ofDifferential saved.data 0 1 := saved.laws.prepared_eq

end Preparation

/-- Construct only the actual signed unit reparameterization and its missing original caches. -/
def prepare (source : AngularSource entry factory) : Preparation source :=
  let parameter := source.unitParameter
  let curve := entry.values.rotation.precompose parameter
  let data := RationalCurve.Differential.ofCurve curve
  let prepared := Prepared.ofDifferential data 0 1
  ⟨⟨parameter, curve, data, prepared⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Read the SAME retained affine unit-parameter polynomial. -/
@[expose] def parameter (saved : Preparation source) : DensePolynomial Canonical := saved.parameter

/-- Read the SAME actual composed quotient curve. -/
@[expose] def curve (saved : Preparation source) : RationalCurve := saved.curve

/-- Read its same retained quotient Differential, independently of the original rotation Differential. -/
@[expose] def data (saved : Preparation source) : (curve source saved).Differential := saved.data

/-- Read its same original turning preparation without another cleared-edge construction. -/
@[expose] def prepared (saved : Preparation source) : Prepared (curve source saved) 0 1 := saved.prepared

/-- Every supplied cache retains the true original affine parameter equation. -/
theorem parameter_original (saved : Preparation source) :
    (parameter source saved) = source.unitParameter := saved.parameter_original

/-- Every supplied composed curve retains the actual original rotation and the SAME retained affine map. -/
theorem curve_original (saved : Preparation source) :
    (curve source saved) = entry.values.rotation.precompose (parameter source saved) := saved.curve_original

/-- The saved quotient Differential retains its complete original constructor equation. -/
theorem data_original (saved : Preparation source) :
    data source saved = RationalCurve.Differential.ofCurve (curve source saved) := saved.data_original

/-- The saved preparation retains the SAME supplied Differential in its original constructor equation. -/
theorem prepared_original (saved : Preparation source) :
    prepared source saved = Prepared.ofDifferential (data source saved) 0 1 := saved.prepared_original

/-- The actual preparation retains the exact same saved quotient Differential. -/
theorem differential_original (saved : Preparation source) :
    (prepared source saved).differential = (data source saved) :=
  (congrArg Prepared.differential saved.prepared_original).trans (Prepared.ofDifferential_differential _ _ _)

/-- The complete original preparation constructor retains all four original values and their factory equations. -/
private theorem prepare_original_proof : prepare source =
    let parameter := source.unitParameter
    let curve := entry.values.rotation.precompose parameter
    let data := RationalCurve.Differential.ofCurve curve
    let prepared := Prepared.ofDifferential data 0 1
    (⟨⟨parameter, curve, data, prepared⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ : Preparation source) := rfl

/-- The complete original unit preparation retains every supplied construction stage on every input. -/
theorem prepare_original : prepare source =
    let parameter := source.unitParameter
    let curve := entry.values.rotation.precompose parameter
    let data := RationalCurve.Differential.ofCurve curve
    let prepared := Prepared.ofDifferential data 0 1
    (⟨⟨parameter, curve, data, prepared⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ : Preparation source) :=
  prepare_original_proof source

/-- The actual retained unit curve reads the SAME original rotation at the true signed affine time. -/
theorem point (saved : Preparation source) (time : Rational) (positive : 0 < determinant) :
    (curve source saved).point time = entry.values.rotation.point (entry.interval.start + source.width * time) := by
  have mapped := (congrArg (fun polynomial : DensePolynomial Canonical =>
    polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) (parameter_original source saved)).trans
      (source.unitParameter_eval time)
  have domain : entry.values.rotation.denominatorAt (entry.interval.start + source.width * time) ≠ 0 := by
    rewrite [source.rotation_original]
    exact Step.Gram.rotation_defined positive _ _ _
  have actual := entry.values.rotation.point_precompose (parameter source saved) time
    (entry.interval.start + source.width * time) mapped
  exact (congrArg (fun curve : RationalCurve => curve.point time) (curve_original source saved)).trans actual

/-- Both actual quotient Differentials certify the retained unit curve's true signed affine-chain tangent. -/
theorem tangent (saved : Preparation source) (time : Rational) (positive : 0 < determinant) :
    (data source saved).tangent time =
      entry.values.rotationDifferential.tangent (entry.interval.start + source.width * time) *
        (⟨source.width, 0⟩ : Canonical) := by
  have mapped := (congrArg (fun polynomial : DensePolynomial Canonical =>
    polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) (parameter_original source saved)).trans
      (source.unitParameter_eval time)
  have domain : entry.values.rotation.denominatorAt (entry.interval.start + source.width * time) ≠ 0 := by
    rewrite [source.rotation_original]
    exact Step.Gram.rotation_defined positive _ _ _
  have actual := entry.values.rotationDifferential.tangent_precompose (parameter source saved)
    ((data source saved).cast (curve_original source saved)) time
      (entry.interval.start + source.width * time) mapped domain
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  have derivative := (congrArg (fun polynomial : DensePolynomial Canonical =>
    (Gaussian.Derivative.derivative polynomial).eval (Gaussian.Cast.Path.ofCoordinate time))
      (parameter_original source saved)).trans (source.unitParameter_derivative time)
  exact actual.trans (congrArg (fun factor : Canonical =>
    entry.values.rotationDifferential.tangent (entry.interval.start + source.width * time) * factor) derivative)

/-- The actual signed unit traversal reads the same original quadratic-circle coordinate. -/
theorem point_circle (saved : Preparation source) (time : Rational) (positive : 0 < determinant) :
    (curve source saved).point time =
      (Circle.quadratic determinant).point ((-source.frozen * source.width / 2) * time) := by
  have original := point source saved time positive
  rewrite [source.rotation_original, Step.Gram.rotation_point] at original
  have parameter : -source.frozen * (entry.interval.start + source.width * time - entry.interval.start) / 2 =
      (-source.frozen * source.width / 2) * time := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact original.trans (congrArg (fun value : Rational => (Circle.quadratic determinant).point value) parameter)

/-- The same retained unit curve has its actual real stereographic denominator at every rational time. -/
theorem denominator (saved : Preparation source) (time : Rational) :
    (curve source saved).denominatorAt time =
      (⟨1 + determinant * ((-source.frozen * source.width / 2) * time) ^ 2, 0⟩ : Canonical) := by
  have mapped := (congrArg (fun polynomial : DensePolynomial Canonical =>
    polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) (parameter_original source saved)).trans
      (source.unitParameter_eval time)
  have actual := (congrArg (fun original : RationalCurve => original.denominatorAt time)
    (curve_original source saved)).trans
      (entry.values.rotation.denominatorAt_precompose (parameter source saved) time
        (entry.interval.start + source.width * time) mapped)
  rewrite [source.rotation_original, Step.Gram.rotation,
    RationalCurve.denominatorAt_precompose _ _ _ _ (Step.parameter_eval _ _ _),
    Circle.quadratic_denominatorAt] at actual
  have parameter : -source.frozen * (entry.interval.start + source.width * time - entry.interval.start) / 2 =
      (-source.frozen * source.width / 2) * time := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact actual.trans (congrArg (fun value : Rational => (⟨1 + determinant * value ^ 2, 0⟩ : Canonical)) parameter)

/-- Positive quadratic parameter gives the SAME actual composed quotient its full rational domain. -/
theorem defined (saved : Preparation source) (positive : 0 < determinant) (time : Rational) :
    (curve source saved).denominatorAt time ≠ 0 := by
  rewrite [denominator source saved time]
  intro zero
  have real := congrArg Canonical.re zero
  have scalar := Circle.quadratic_denominator_pos positive ((-source.frozen * source.width / 2) * time)
  exact scalar.ne' real

/-- The actual retained denominator quadrance has the executable uniform floor one. -/
theorem denominator_lower (saved : Preparation source) (positive : 0 < determinant) (time : Rational) :
    1 ≤ ((curve source saved).denominatorAt time).normSq := by
  rewrite [denominator source saved time]
  have lower := Circle.quadratic_denominator_lower positive ((-source.frozen * source.width / 2) * time)
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le (squared.trans_eq (by
    dsimp only [Canonical.normSq]
    ring1))

/-- A positive weighted unit norm supplies a rational Euclidean lower bound without a square root. -/
theorem euclidean_lower (parameter : Rational) (positive : 0 < parameter) (x y : Rational)
    (unit : x * x + parameter * y * y = 1) : 1 / (1 + parameter) ≤ x ^ 2 + y ^ 2 := by
  have denominator : 0 < 1 + parameter :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) positive.le
  apply Field.div_le_iff_pos denominator |>.mpr
  have nonnegative := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct x)) (Arithmetic.sq_nonneg_direct y)
  exact (show (1 : Rational) = (x * x + parameter * y * y) + (0 + 0) by rewrite [unit]; ring1).trans_le
    ((Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative).trans_eq (by ring1))

/-- The SAME actual unit curve has its explicit positive Euclidean quadrance floor at every time. -/
theorem point_lower (saved : Preparation source) (positive : 0 < determinant) (time : Rational) :
    1 / (1 + determinant) ≤ ((curve source saved).point time).normSq := by
  let position := (curve source saved).point time
  have unit := Circle.quadratic_point_norm positive ((-source.frozen * source.width / 2) * time)
  rewrite [← point_circle source saved time positive] at unit
  change position.re * position.re + determinant * position.im * position.im = 1 at unit
  change 1 / (1 + determinant) ≤ position.re * position.re + position.im * position.im
  exact (euclidean_lower determinant positive position.re position.im unit).trans_eq (by ring1)

/-- The original prepared unit interval is proper even for negative or zero physical widths. -/
theorem proper (saved : Preparation source) :
    (prepared source saved).edge.start < (prepared source saved).edge.stop :=
  ((prepared source saved).edge_start.trans_lt (by decide : (0 : Rational) < 1)).trans_eq
    (prepared source saved).edge_stop.symm

/-- Derive original polynomial clearance from the SAME composed denominator and genuine weighted unit norm.

The supplied preparation is the retained cleared edge. Uniform denominator
floor one and point floor1/(1+D) derive its actual certificate, for either
physical width sign and for a zero-width constant path as well.
-/
def clearance (saved : Preparation source) (positive : 0 < determinant) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate (prepared source saved).edge.realPart
      (prepared source saved).edge.imagPart
      ⟨(prepared source saved).edge.start, (prepared source saved).edge.stop, (proper source saved).le⟩ :=
  (prepared source saved).clearance _ 1 (1 / (1 + determinant)) (by decide)
    (Field.div_pos_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) positive.le))
    (fun time _ => defined source saved positive time)
    (fun time _ => denominator_lower source saved positive time)
    (fun time _ => point_lower source saved positive time)

set_option genInjectivity false in
/-- The original source traversal retains its actual preparation, clearance and independent scanner once.

The outer cache is indexed by the SAME original Entry/AngularSource. Each
new field has an exact original factory equation; query operations never
replay the affine map, curve, derivative, preparation, clearance or scanner.
-/
structure Scan (positive : 0 < determinant) : Type where
  /-- The exact retained original preparation cache of this completed scan. -/
  preparation : Preparation source
  /-- Its SAME original polynomial clearance certificate. -/
  certificate : Purelib.Polynomial.Clearance.Pair.Basic.Certificate (prepared source preparation).edge.realPart
    (prepared source preparation).edge.imagPart
    ⟨(prepared source preparation).edge.start, (prepared source preparation).edge.stop,
      (proper source preparation).le⟩
  /-- The saved clearance is exactly the original source-derived certificate, not a replacement numeric floor. -/
  certificate_eq : certificate = clearance source preparation positive
  /-- Its actual retained independent original scan, including both endpoint phases and raw/carry data. -/
  result : Turn.Path.Winding.Comparison (prepared source preparation).edge determinant
  /-- The saved independent scan retains the SAME actual preparation and clearance certificate. -/
  result_eq : result = Turn.Path.Winding.Comparison.scan (prepared source preparation).edge positive
    (proper source preparation) certificate

/-- Construct only the genuinely missing signed unit traversal caches and its original independent scan. -/
def scan (positive : 0 < determinant) : Scan source positive :=
  let saved := prepare source
  let floor := clearance source saved positive
  let compared := Turn.Path.Winding.Comparison.scan (prepared source saved).edge positive (proper source saved) floor
  ⟨saved, floor, rfl, compared, rfl⟩

/-- Read the exact retained original preparation cache of this completed scan. -/
@[expose] def scanPreparation {positive : 0 < determinant} (saved : Scan source positive) :
    Preparation source := saved.preparation

/-- Read its SAME original polynomial clearance certificate without another bound computation. -/
@[expose] def scanClearance {positive : 0 < determinant} (saved : Scan source positive) := saved.certificate

/-- Read its actual retained independent original scan, including both endpoint phases and raw/carry data. -/
@[expose] def comparison {positive : 0 < determinant} (saved : Scan source positive) := saved.result

/-- The saved clearance is exactly the original source-derived certificate, not a replacement numeric floor. -/
theorem scanClearance_original {positive : 0 < determinant} (saved : Scan source positive) :
    scanClearance source saved = clearance source saved.preparation positive := saved.certificate_eq

/-- The saved independent scan retains the SAME actual preparation and clearance certificate. -/
theorem comparison_original {positive : 0 < determinant} (saved : Scan source positive) :
    comparison source saved = Turn.Path.Winding.Comparison.scan (prepared source saved.preparation).edge positive
      (proper source saved.preparation) (scanClearance source saved) := saved.result_eq

/-- The actual retained scanner has its genuine original unit endpoints, independently of physical traversal sign. -/
theorem comparison_unit {positive : 0 < determinant} (saved : Scan source positive) :
    (comparison source saved).interval.lower = 0 ∧ (comparison source saved).interval.upper = 1 :=
  ⟨(comparison source saved).start_eq.trans (prepared source saved.preparation).edge_start,
    (comparison source saved).stop_eq.trans (prepared source saved.preparation).edge_stop⟩

/-- The retained unit traversal starts at the SAME actual rotation identity. -/
theorem initial (saved : Preparation source) (positive : 0 < determinant) :
    (curve source saved).point 0 = 1 := by
  have actual := point source saved 0 positive
  have time : entry.interval.start + source.width * 0 = entry.interval.start := by ring1
  rewrite [time, source.rotation_original] at actual
  exact actual.trans (Step.Gram.rotation_initial _ _ _)

/-- The retained terminal point is the SAME original occurrence's rotation at its original finish. -/
theorem terminal (saved : Preparation source) (positive : 0 < determinant) :
    (curve source saved).point 1 = entry.values.rotation.point entry.interval.finish := by
  have actual := point source saved 1 positive
  have time : entry.interval.start + source.width * 1 = entry.interval.finish := by
    rewrite [source.width_eq]
    ring1
  exact actual.trans (congrArg entry.values.rotation.point time)

/-- The actual midpoint-axis pivot clears to a strictly positive unit-interval polynomial.

The axis is the true Cayley half-angle vector; it need not be the fixed
real axis. Its derived denominator-cleared pivot retains both signed
half-span factors and works for a zero-width constant traversal.
-/
theorem midpoint_pivot (saved : Preparation source) (positive : 0 < determinant) (time : Rational) :
    let half := -source.frozen * source.width / 2
    (((curve source saved).point time).re + determinant * half * ((curve source saved).point time).im) *
      (1 + determinant * (half * time) ^ 2) = 1 + determinant * half ^ 2 * time * (2 - time) := by
  dsimp only
  have coordinates := Circle.quadratic_point_coordinates positive ((-source.frozen * source.width / 2) * time)
  rewrite [← point_circle source saved time positive] at coordinates
  have expand (x y parameter half time : Rational) :
      (x + parameter * half * y) * (1 + parameter * (half * time) ^ 2) =
        x * (1 + parameter * (half * time) ^ 2) + parameter * half *
          (y * (1 + parameter * (half * time) ^ 2)) := by ring1
  rewrite [expand, coordinates.1, coordinates.2]
  ring1

/-- The SAME genuine midpoint-axis pivot is positive on the whole original unit traversal. -/
theorem midpoint_pivot_positive (saved : Preparation source) (positive : 0 < determinant)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let half := -source.frozen * source.width / 2
    0 < ((curve source saved).point time).re + determinant * half * ((curve source saved).point time).im := by
  let half := -source.frozen * source.width / 2
  have remaining : 0 ≤ 2 - time :=
    Arithmetic.sub_nonneg_direct (upper.trans (by decide : (1 : Rational) ≤ 2))
  have nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct half)) lower) remaining
  have paid := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) nonnegative
  have original := midpoint_pivot source saved positive time
  dsimp only at original ⊢
  have product := original.trans_gt paid
  exact Arithmetic.pos_of_mul_pos_right_direct (product.trans_eq (Fraction.Field.mul_comm _ _))
    (Circle.quadratic_denominator_pos positive (half * time)).le

/-- The actual retained source programme admits the negative true unit traversal coefficient.

Both original quotient Differentials supply the formal affine chain rule.
The SAME original source expression/programme factories then identify its
signed coefficient; no independently scanned turn or period is assumed.
-/
theorem admitted (saved : Preparation source) (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential)
    (expressionOriginal : source.expression = Step.Angular.Quadratic.expression determinant source.frozen source.width)
    (programOriginal : source.program = Step.Angular.Quadratic.ofExpression determinant positive
      source.frozen source.width source.expression expressionOriginal) :
    source.program.Admits (fun time => -(prepared source saved).turningCoefficient determinant time) := by
  have actual := Step.Angular.Quadratic.admits source.program determinant positive source.frozen source.width
    source.expression expressionOriginal programOriginal
  apply actual.congr
  intro parameter _ _
  let time := entry.interval.start + source.width * parameter
  let originalPoint := entry.values.rotation.point time
  let originalTangent := entry.values.rotationDifferential.tangent time
  have rate := Step.Gram.rotation_turning positive circle source.frozen entry.interval.start
    (entry.values.rotationDifferential.cast source.rotation_original) time
  rewrite [RationalCurve.Differential.cast_tangent] at rate
  have pointOriginal : entry.values.rotation.point time =
      (Step.Gram.rotation determinant source.frozen entry.interval.start).point time :=
    congrArg (fun original : RationalCurve => original.point time) source.rotation_original
  rewrite [← pointOriginal] at rate
  have tangentReading :
      (⟨((data source saved).tangent parameter).re, ((data source saved).tangent parameter).im⟩ :
        Pair Rational determinant) =
      Pair.scale source.width (⟨originalTangent.re, originalTangent.im⟩ : Pair Rational determinant) := by
    have actual := tangent source saved parameter positive
    apply (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational determinant)) actual).trans
    apply Pair.ext <;>
      simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.scale] <;> ring1
  have coefficient := (prepared source saved).turningCoefficient_unit determinant parameter
  rewrite [coefficient]
  dsimp only [Prepared.position, Prepared.tangent]
  rewrite [differential_original, point source saved parameter positive, tangentReading,
    Turn.Differential.tangent_scale, rate]
  have argument : (-source.frozen * (time - entry.interval.start) / 2) ^ 2 =
      (source.frozen * source.width * parameter / 2) ^ 2 := by
    dsimp only [time]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [argument]
  apply Canonical.ext
  · change source.frozen * source.width / _ = -(source.width * (-source.frozen / _))
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (0 : Rational) = -0
    ring1

/-- The complete scan factory retains every actual dependent construction stage on every input. -/
private theorem scan_original_proof (positive : 0 < determinant) : scan source positive =
    let saved := prepare source
    let floor := clearance source saved positive
    let compared := Turn.Path.Winding.Comparison.scan (prepared source saved).edge positive (proper source saved) floor
    (⟨saved, floor, rfl, compared, rfl⟩ : Scan source positive) := rfl

/-- The complete original scan constructor retains the SAME actual preparation, clearance and independent scan. -/
theorem scan_original (positive : 0 < determinant) : scan source positive =
    let saved := prepare source
    let floor := clearance source saved positive
    let compared := Turn.Path.Winding.Comparison.scan (prepared source saved).edge positive (proper source saved) floor
    (⟨saved, floor, rfl, compared, rfl⟩ : Scan source positive) := scan_original_proof source positive

section Midpoint

open Purelib.Polynomial.Dense.Rational.Bounds

variable (saved : Preparation source)

/-- The original frozen coefficient and signed width determine the actual constant midpoint action. -/
@[expose] def midpointMultiplier : Pair Rational determinant := ⟨1, source.frozen * source.width / 2⟩

/-- Construct the missing midpoint pivot from the SAME original denominator-cleared preparation coordinates. -/
@[expose] def midpointPivot : DensePolynomial Rational :=
  DensePolynomial.scale (midpointMultiplier source).re (prepared source saved).edge.realPart +
    DensePolynomial.scale (-determinant * (midpointMultiplier source).im) (prepared source saved).edge.imagPart

/-- Construct the matching transverse table on those SAME retained original coordinate arrays. -/
@[expose] def midpointTransverse : DensePolynomial Rational :=
  DensePolynomial.scale (midpointMultiplier source).re (prepared source saved).edge.imagPart +
    DensePolynomial.scale (midpointMultiplier source).im (prepared source saved).edge.realPart

/-- The actual retained source's midpoint multiplier is nonzero independently of the signed or zero width. -/
theorem midpointMultiplier_nonzero : midpointMultiplier source ≠ 0 := by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.re zero)

/-- The original prepared clearing and formal Cayley construction derive the whole midpoint pivot polynomial.

Both factors belong to the SAME signed unit traversal. The equality uses
its retained real denominator and actual midpoint point equation, so the
uniform lower bound does not depend on a fixed-axis or short-angle premise.
-/
theorem midpointPivot_eval (positive : 0 < determinant) (time : Rational) :
    let half := -source.frozen * source.width / 2
    (midpointPivot source saved).eval time =
      (1 + determinant * (half * time) ^ 2) * (1 + determinant * half ^ 2 * time * (2 - time)) := by
  let half := -source.frozen * source.width / 2
  let denominator := 1 + determinant * (half * time) ^ 2
  let point := (curve source saved).point time
  have cleared := (prepared source saved).value_eq determinant time (defined source saved positive time)
  have real := congrArg Pair.re cleared
  have imaginary := congrArg Pair.im cleared
  dsimp only [Turn.Path.value, Pair.scale, Prepared.position] at real imaginary
  have norm : ((curve source saved).denominatorAt time).normSq = denominator ^ 2 := by
    rewrite [Traversal.denominator source saved time]
    dsimp only [Canonical.normSq, denominator, half]
    ring1
  rewrite [norm] at real imaginary
  have original := midpoint_pivot source saved positive time
  change (point.re + determinant * half * point.im) * denominator =
    1 + determinant * half ^ 2 * time * (2 - time) at original
  have action : (-determinant * (midpointMultiplier source).im) = determinant * half := by
    dsimp only [midpointMultiplier, half]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  dsimp only at ⊢
  rewrite [midpointPivot, DensePolynomial.eval_add, DensePolynomial.eval_scale,
    DensePolynomial.eval_scale, real, imaginary, action]
  change 1 * (denominator ^ 2 * point.re) + determinant * half * (denominator ^ 2 * point.im) = _
  exact (show 1 * (denominator ^ 2 * point.re) + determinant * half * (denominator ^ 2 * point.im) =
    denominator * ((point.re + determinant * half * point.im) * denominator) by ring1).trans
      (congrArg (denominator * ·) original)

/-- The SAME cleared midpoint pivot has the executable floor one for every actual unit-interval point. -/
theorem midpointPivot_lower (positive : 0 < determinant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 1 ≤ (midpointPivot source saved).eval time := by
  let half := -source.frozen * source.width / 2
  have first : 1 ≤ 1 + determinant * (half * time) ^ 2 :=
    Circle.quadratic_denominator_lower positive (half * time)
  have remaining : 0 ≤ 2 - time := Arithmetic.sub_nonneg_direct (upper.trans (by decide : (1 : Rational) ≤ 2))
  have product := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct half)) lower) remaining
  have second : 1 ≤ 1 + determinant * half ^ 2 * time * (2 - time) :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) product)
  have multiplied := Arithmetic.mul_le_mul_direct first second (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans first)
  exact (show (1 : Rational) = 1 * 1 by decide).trans_le
    (multiplied.trans_eq (midpointPivot_eval source saved positive time).symm)

/-- The original midpoint pivot supplies its true squared denominator floor to the existing quotient caches. -/
theorem midpointPivot_squared_lower (positive : 0 < determinant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 1 ≤ (midpointPivot source saved).eval time ^ 2 :=
  (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1)
      (midpointPivot_lower source saved positive time lower upper) 2)

set_option genInjectivity false in
/-- Retained midpoint pivot, transverse, derivative polynomials and quotient bounds. -/
structure MidpointCacheData where
  /-- The SAME retained midpoint pivot array. -/
  pivot : DensePolynomial Rational
  /-- The SAME retained midpoint transverse array. -/
  transverse : DensePolynomial Rational
  /-- The same actual formal pivot derivative array. -/
  pivotDerivative : DensePolynomial Rational
  /-- The same actual formal transverse derivative array. -/
  transverseDerivative : DensePolynomial Rational
  /-- The SAME completed original quotient-bound tuple, without refolding the retained polynomial arrays. -/
  values : Quotient.Values transverse pivot transverseDerivative pivotDerivative
    (⟨0, 1, by decide⟩ : Interval.Bounds)

set_option genInjectivity false in
/-- Exact factory equations certifying retained midpoint coordinate and bound caches. -/
structure MidpointCacheLaws (data : MidpointCacheData) : Prop where
  /-- The supplied pivot retains its exact same original midpoint factory. -/
  pivot_eq : data.pivot = midpointPivot source saved
  /-- The supplied transverse table retains its exact same original midpoint factory. -/
  transverse_eq : data.transverse = midpointTransverse source saved
  /-- The retained pivot derivative has its original polynomial derivative equation. -/
  pivotDerivative_eq : data.pivotDerivative = Derivative.derivative data.pivot
  /-- The retained transverse derivative has its original polynomial derivative equation. -/
  transverseDerivative_eq : data.transverseDerivative = Derivative.derivative data.transverse
  /-- The retained quotient tuple has its complete original factory on the SAME four retained arrays. -/
  values_eq : data.values = Quotient.Values.ofPolynomials
    data.transverse data.pivot data.transverseDerivative data.pivotDerivative ⟨0, 1, by decide⟩

set_option genInjectivity false in
/-- Retain the two new midpoint tables, their actual formal derivatives and six original quotient bounds once.

The SAME original source and traversal preparation remain indices. The
existing quotient owner retains bounds but not its polynomial inputs, so
this exact cache record also retains those four genuinely missing arrays
with their original constructor equations; it copies no source or scan.
-/
structure MidpointCache where
  /-- The five retained midpoint coordinate polynomials and quotient bounds. -/
  data : MidpointCacheData
  /-- The exact constructor equations for the retained midpoint caches. -/
  laws : MidpointCacheLaws source saved data

/-- Construct only the missing midpoint coordinate and bound caches on the supplied original traversal. -/
def prepareMidpoint : MidpointCache source saved :=
  let pivot := midpointPivot source saved
  let transverse := midpointTransverse source saved
  let pivotDerivative := Derivative.derivative pivot
  let transverseDerivative := Derivative.derivative transverse
  let values := Quotient.Values.ofPolynomials transverse pivot transverseDerivative pivotDerivative ⟨0, 1, by decide⟩
  ⟨⟨pivot, transverse, pivotDerivative, transverseDerivative, values⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

namespace MidpointCache

variable {source : AngularSource entry factory} {saved : Preparation source}

/-- The SAME retained midpoint pivot array. -/
abbrev pivot (actual : MidpointCache source saved) : DensePolynomial Rational := actual.data.pivot

/-- The SAME retained midpoint transverse array. -/
abbrev transverse (actual : MidpointCache source saved) : DensePolynomial Rational := actual.data.transverse

/-- The same actual formal pivot derivative array. -/
abbrev pivotDerivative (actual : MidpointCache source saved) : DensePolynomial Rational :=
  actual.data.pivotDerivative

/-- The same actual formal transverse derivative array. -/
abbrev transverseDerivative (actual : MidpointCache source saved) : DensePolynomial Rational :=
  actual.data.transverseDerivative

/-- The SAME completed original quotient-bound tuple, without refolding the retained polynomial arrays. -/
abbrev values (actual : MidpointCache source saved) :
    Quotient.Values actual.transverse actual.pivot actual.transverseDerivative actual.pivotDerivative
      (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  actual.data.values

/-- The supplied pivot retains its exact same original midpoint factory. -/
theorem pivot_original (actual : MidpointCache source saved) :
    actual.pivot = midpointPivot source saved := actual.laws.pivot_eq

/-- The supplied transverse table retains its exact same original midpoint factory. -/
theorem transverse_original (actual : MidpointCache source saved) :
    actual.transverse = midpointTransverse source saved := actual.laws.transverse_eq

/-- The retained pivot derivative has its original polynomial derivative equation. -/
theorem pivotDerivative_original (actual : MidpointCache source saved) :
    actual.pivotDerivative = Derivative.derivative actual.pivot := actual.laws.pivotDerivative_eq

/-- The retained transverse derivative has its original polynomial derivative equation. -/
theorem transverseDerivative_original (actual : MidpointCache source saved) :
    actual.transverseDerivative = Derivative.derivative actual.transverse :=
  actual.laws.transverseDerivative_eq

/-- The retained quotient tuple has its complete original factory on the SAME four retained arrays. -/
theorem values_original (actual : MidpointCache source saved) :
    actual.values = Quotient.Values.ofPolynomials actual.transverse actual.pivot
      actual.transverseDerivative actual.pivotDerivative ⟨0, 1, by decide⟩ :=
  actual.laws.values_eq

/-- The exact source-derived floor applies to the same retained cache array at every actual unit time. -/
theorem pivot_lower (actual : MidpointCache source saved) (positive : 0 < determinant)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 1 ≤ actual.pivot.eval time :=
  (midpointPivot_lower source saved positive time lower upper).trans_eq
    (congrArg (fun polynomial => polynomial.eval time) actual.pivot_original.symm)

/-- The same retained array supplies its true squared denominator floor to the original quotient engine. -/
theorem squared_lower (actual : MidpointCache source saved) (positive : 0 < determinant)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 1 ≤ actual.pivot.eval time ^ 2 := by
  have pivotLower : (1 : Rational) ≤ actual.pivot.eval time := actual.pivot_lower positive time lower upper
  have oneNonnegative : (0 : Rational) ≤ 1 := by decide
  have oneSquare : (1 : Rational) = (1 : Rational) ^ (2 : Nat) := by decide
  have squared : (1 : Rational) ^ (2 : Nat) ≤ actual.pivot.eval time ^ (2 : Nat) :=
    Arithmetic.pow_le_pow_direct oneNonnegative pivotLower 2
  exact oneSquare.trans_le squared

/-- The actual retained numerator Horner value determines a rational midpoint-quotient window. -/
def radius (actual : MidpointCache source saved) : Rational := 1 + actual.values.numeratorBounds.value

/-- The retained numerator bound is nonnegative by its genuine unit-point square estimate. -/
private theorem numerator_nonnegative (actual : MidpointCache source saved) :
    0 ≤ actual.values.numeratorBounds.value := by
  have bounded := Lipschitz.eval_sq_le actual.transverse (⟨0, 1, by decide⟩ : Interval.Bounds)
    (show (⟨0, 1, by decide⟩ : Interval.Bounds).Contains 0 from ⟨by decide, by decide⟩)
  have original := actual.values.numeratorBounds_original
  exact (Arithmetic.sq_nonneg_direct (actual.transverse.eval 0)).trans
    (bounded.trans_eq (congrArg (fun bounds => bounds.value) original.symm))

/-- The SAME original numerator bounds give the window its true positive width. -/
theorem radius_positive (actual : MidpointCache source saved) : 0 < actual.radius :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) actual.numerator_nonnegative

/-- The actual cached polynomial and source-derived denominator floor give the full midpoint quotient range.

The radius consumes the SAME retained Horner value. Its true square
bound and the original positive pivot derive both signed endpoints;
no quotient range or turning reading is a constructor premise.
-/
theorem ranges (actual : MidpointCache source saved) (positive : 0 < determinant)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    -actual.radius ≤ actual.transverse.eval time / actual.pivot.eval time ∧
      actual.transverse.eval time / actual.pivot.eval time ≤ actual.radius := by
  let bound := actual.values.numeratorBounds.value
  have nonnegative : 0 ≤ bound := actual.numerator_nonnegative
  have sampled := Lipschitz.eval_sq_le actual.transverse (⟨0, 1, by decide⟩ : Interval.Bounds)
    (show (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time from ⟨lower, upper⟩)
  have bounded : actual.transverse.eval time ^ 2 ≤ bound :=
    sampled.trans_eq (congrArg (fun bounds => bounds.value) actual.values.numeratorBounds_original.symm)
  have remainder : 0 ≤ 1 + bound + bound ^ 2 :=
    Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) nonnegative)
      (Arithmetic.sq_nonneg_direct bound)
  have increase : bound ≤ (1 + bound) ^ 2 :=
    (show bound = bound + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl _) remainder).trans_eq (by ring1))
  have square : actual.transverse.eval time ^ 2 ≤ actual.radius ^ 2 := bounded.trans increase
  have signedUpper := Arithmetic.nonnegative_le_of_sq_le_sq actual.radius_positive.le square
  have negativeSquare : (-actual.transverse.eval time) ^ 2 ≤ actual.radius ^ 2 :=
    (show (-actual.transverse.eval time) ^ 2 = actual.transverse.eval time ^ 2 by ring1).trans_le square
  have signedLower : -actual.radius ≤ actual.transverse.eval time :=
    (Arithmetic.neg_le_neg_direct
      (Arithmetic.nonnegative_le_of_sq_le_sq actual.radius_positive.le negativeSquare)).trans_eq (by ring1)
  have pivotPositive : 0 < actual.pivot.eval time :=
    (by decide : (0 : Rational) < 1).trans_le (actual.pivot_lower positive time lower upper)
  constructor
  · apply Field.le_div_iff_pos pivotPositive |>.mpr
    have negative : -actual.radius ≤ 0 :=
      (Arithmetic.neg_le_neg_direct actual.radius_positive.le).trans_eq (by ring1)
    exact ((Arithmetic.mul_le_mul_of_nonpositive_left (actual.pivot_lower positive time lower upper)
      negative).trans_eq (Fraction.Field.mul_one_direct _)).trans signedLower
  · apply Field.div_le_iff_pos pivotPositive |>.mpr
    exact signedUpper.trans
      ((show actual.radius = actual.radius * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (actual.pivot_lower positive time lower upper)
          actual.radius_positive.le))

end MidpointCache

/-- The midpoint cache producer retains every original polynomial/bound constructor and its exact ownership. -/
theorem prepareMidpoint_original : prepareMidpoint source saved =
    let pivot := midpointPivot source saved
    let transverse := midpointTransverse source saved
    let pivotDerivative := Derivative.derivative pivot
    let transverseDerivative := Derivative.derivative transverse
    let values := Quotient.Values.ofPolynomials transverse pivot transverseDerivative pivotDerivative ⟨0, 1, by decide⟩
    (⟨⟨pivot, transverse, pivotDerivative, transverseDerivative, values⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ :
      MidpointCache source saved) := by
  exact Eq.trans rfl rfl

end Midpoint

end Traversal

end UnitTraversal

end AngularSource

end Entry

namespace Path

/-- Genuine affine source programs admit an independently retained physical connection integrand.

The original integrand domain and actual coefficient readback are retained
at every mapped unit parameter. Both are pointwise laws on the supplied
expression and physical curve, rather than an integral or output relation.
-/
theorem connectionSource_admits_of_eval {bank : Bank scale path differential} (reading : Path bank)
    (index : Index bank) (integrand : RationalPolynomial) (lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource integrand (reading.entry index).interval lower upper numeratorBound)
    (domain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      integrand.Defined ⟨Affine.sourceParameter (reading.entry index).interval parameter, 0⟩)
    (value : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      integrand.eval ⟨Affine.sourceParameter (reading.entry index).interval parameter, 0⟩ =
        (⟨Conformal.Square.curveAngular scale differential
          (Affine.sourceParameter (reading.entry index).interval parameter), 0⟩ : Canonical)) :
    source.program.Admits (fun parameter =>
      (⟨((reading.entry index).interval.finish - (reading.entry index).interval.start) *
        Conformal.Square.curveAngular scale differential
          (Affine.sourceParameter (reading.entry index).interval parameter), 0⟩ : Canonical)) := by
  apply (source.admits domain).congr
  intro parameter first last
  rewrite [value parameter first last]
  apply Gaussian.Basic.ext
  · change _ * _ - 0 * 0 = _; ring1
  · change _ * 0 + 0 * _ = 0; ring1

/-- Genuine affine quotient sources admit the original normalized connection on the same physical occurrence.

The retained quotient is identified with the actual original metric/path
expression. Domain evidence is at each original affine point, and quotient
pullback evaluation derives the signed physical coefficient. No source,
primitive, ODE or output equality is assumed.
-/
theorem connectionSource_admits {bank : Bank scale path differential} (reading : Path bank) (index : Index bank)
    (integrand : RationalPolynomial) (original : integrand = Step.angularExpression scale map)
    (lower upper numeratorBound : Rational)
    (source : RefinementProgram.AffineSource integrand (reading.entry index).interval lower upper numeratorBound)
    (physicalDomain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Step.Domain scale map (Affine.sourceParameter (reading.entry index).interval parameter)) :
    source.program.Admits (fun parameter =>
      (⟨((reading.entry index).interval.finish - (reading.entry index).interval.start) *
        Conformal.Square.curveAngular scale differential
          (Affine.sourceParameter (reading.entry index).interval parameter), 0⟩ : Canonical)) := by
  have domain (parameter : Rational) (first : 0 ≤ parameter) (last : parameter ≤ 1) :
      integrand.Defined (⟨Affine.sourceParameter (reading.entry index).interval parameter, 0⟩ : Canonical) := by
    rewrite [original]
    have physical := physicalDomain parameter first last
    exact Step.angularExpression_defined scale map _ physical.1 physical.2.1 physical.2.2.ne'
  apply (source.admits domain).congr
  intro parameter first last
  have physical := physicalDomain parameter first last
  have value : integrand.eval (⟨Affine.sourceParameter (reading.entry index).interval parameter, 0⟩ : Canonical) =
      (⟨Conformal.Square.curveAngular scale differential
        (Affine.sourceParameter (reading.entry index).interval parameter), 0⟩ : Canonical) := by
    rewrite [original]
    exact Step.angularExpression_eval scale path differential
      (Affine.sourceParameter (reading.entry index).interval parameter) physical.1 physical.2.1 physical.2.2.ne'
  rewrite [value]
  apply Gaussian.Basic.ext
  · change _ * _ - 0 * 0 = _; ring1
  · change _ * 0 + 0 * _ = 0; ring1

/-- Original whole-cell admissions of a program family for the same physical connection coefficients. -/
@[expose] def ConnectionAdmission {bank : Bank scale path differential} (reading : Path bank)
    (programs : Index bank → RefinementProgram) : Prop :=
  ∀ index, (programs index).Admits (fun parameter =>
    (⟨((reading.entry index).interval.finish - (reading.entry index).interval.start) *
      Conformal.Square.curveAngular scale differential
        (Affine.sourceParameter (reading.entry index).interval parameter), 0⟩ : Canonical))

/-- Original whole-cell admissions of a program family for the same retained signed physical angular coefficients. -/
@[expose] def AngularAdmission {bank : Bank scale path differential} (reading : Path bank)
    (programs : Index bank → RefinementProgram) : Prop :=
  ∀ index, (programs index).Admits (fun parameter =>
    let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
    let time := Affine.sourceParameter (reading.entry index).interval parameter
    let point := reading.point index time
    let tangent := reading.tangent index time
    (⟨-span * Turn.Differential.eta (⟨point.re, point.im⟩ : Pair Rational 1) ⟨tangent.re, tangent.im⟩, 0⟩ : Canonical))

/-- The actual admitted whole connection source reassembles every retained physical interval occurrence.

The original endpoint chain supplies the finite primitive telescope. Both
the actual whole program and every supplied word program retain genuine
whole-cell admissions; supplied geometric observations are adopted through
their exact original equations without any source or fold construction.
-/
theorem connection_sample_le {bank : Bank scale path differential} (reading : Path bank)
    (indices : List (Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (connection : Index bank → RefinementProgram) (admitted : ConnectionAdmission reading connection)
    (chain : Interval.Chain 0 1 (bank.entries.map Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time =>
      (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical)))
    (wholeGeometric wordGeometric : GeometricApproximation) (whole_eq : wholeGeometric = whole.geometric)
    (word_eq : wordGeometric = RefinementProgram.geometricSum (indices.map connection)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (wholeGeometric.sample stage - wordGeometric.sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale whole.errorScale (indices.map connection)) stage := by
  have count : (bank.entries.map Entry.interval).length = bank.entries.length := Map.length_map _ _
  let programs := fun index : Fin (bank.entries.map Entry.interval).length => connection (Fin.cast count index)
  have actual := RefinementProgram.Admits.chain_sample_le chain (by
    intro interval member
    obtain ⟨entry, original, same⟩ := Map.mem_map.mp member
    cases same
    exact within entry original) wholeAdmitted programs (by
      intro index
      have retained := admitted (Fin.cast count index)
      apply retained.congr
      intro parameter _ _
      have interval := Map.getElem_map Entry.interval bank.entries index.val (Fin.cast count index).isLt index.isLt
      rewrite [interval]
      dsimp only [entry, Affine.sourceParameter]
      apply Gaussian.Basic.ext
      · let held := (reading.entry (Fin.cast count index)).interval
        let span := held.finish - held.start
        let value := Conformal.Square.curveAngular scale differential (Affine.sourceParameter held parameter)
        change span * value = value * span - 0 * 0
        ring1
      · change 0 = _ * 0 + 0 * _
        ring1) stage
  have mapped : indices.map connection = List.ofFn connection :=
    (congrArg (List.map connection) inventory).trans OfFn.Basic.map_ofFn
  have table : List.ofFn programs = indices.map connection :=
    (OfFn.Basic.ofFn_cast count connection).trans mapped.symm
  rewrite [table] at actual
  rewrite [whole_eq, word_eq, RefinementProgram.geometric_sample]
  exact actual

/-- Whole-cell connection admissions derive operational reassembly of the supplied original output caches.

The actual whole source, per-occurrence observations and both whole output
and geometric folds are inputs with erased constructor equations. The
original finite restriction telescope derives their sample comparison;
no desired source output or integral equality is assumed.
-/
def connection_output_equivalent {bank : Bank scale path differential} (reading : Path bank)
    (indices : List (Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (connection : Index bank → RefinementProgram) (admitted : ConnectionAdmission reading connection)
    (chain : Interval.Chain 0 1 (bank.entries.map Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (fun time =>
      (⟨Conformal.Square.curveAngular scale differential time, 0⟩ : Canonical)))
    (heads : Index bank → CoherentNamed) (heads_eq : ∀ index, heads index = (connection index).output)
    (wholeOutput wordOutput : CoherentNamed) (whole_output : wholeOutput = whole.output)
    (word_output : wordOutput = RefinementProgram.outputSum (indices.map connection))
    (wholeGeometric wordGeometric : GeometricApproximation) (whole_eq : wholeGeometric = whole.geometric)
    (word_eq : wordGeometric = RefinementProgram.geometricSum (indices.map connection)) :
    Equivalence.NamedEquivalent wholeOutput.name wordOutput.name :=
  let count : (bank.entries.map Entry.interval).length = bank.entries.length := Map.length_map _ _
  RefinementProgram.Admits.chain_output_equivalent_ofObservations chain (by
    intro interval member
    obtain ⟨entry, original, same⟩ := Map.mem_map.mp member
    cases same
    exact within entry original) wholeAdmitted connection
      (fun index => Fin.cast count index) (by
        intro index
        have retained := admitted (Fin.cast count index)
        apply retained.congr
        intro parameter _ _
        have interval := Map.getElem_map Entry.interval bank.entries index.val
          (Fin.cast count index).isLt index.isLt
        rewrite [interval]
        dsimp only [entry, Affine.sourceParameter]
        apply Gaussian.Basic.ext
        · let held := (reading.entry (Fin.cast count index)).interval
          let span := held.finish - held.start
          let value := Conformal.Square.curveAngular scale differential (Affine.sourceParameter held parameter)
          change span * value = value * span - 0 * 0
          ring1
        · change 0 = _ * 0 + 0 * _
          ring1) indices
        (inventory.trans (OfFn.Basic.ofFn_cast count (fun index => index)).symm)
        (indices.map connection) rfl heads heads_eq wholeOutput wordOutput whole_output word_output
        wholeGeometric wordGeometric whole_eq word_eq

/-- Original physical residuals pay finite connection/angular source words at an independent source sampling stage.

Actual partial caches construct the genuine same-point numeric connection
inside the erased proof. Whole-cell admissions concern supplied original
programs. The uniform fourth-width coefficient bound is derived from that
connection and retained quotient/secant certificates, then the original
finite polynomial FTC pays the same supplied whole geometric folds.
-/
theorem source_sample_le {bank : Bank scale path differential} (reading : Path bank)
    (indices : List (Index bank)) (connection angular : Index bank → RefinementProgram)
    (connectionAdmitted : ConnectionAdmission reading connection) (angularAdmitted : AngularAdmission reading angular)
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (chain : Interval.Chain 0 1 (bank.entries.map Entry.interval))
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1)
    (width : Rational) (widths : ∀ entry ∈ bank.entries, entry.interval.finish - entry.interval.start ≤ width)
    (widthLe : width ≤ 1) (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (connectionGeometric angularGeometric : GeometricApproximation)
    (connection_eq : connectionGeometric = RefinementProgram.geometricSum (indices.map connection))
    (angular_eq : angularGeometric = RefinementProgram.geometricSum (indices.map angular)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (connectionGeometric.sample stage - angularGeometric.sample stage) ≤
      quarterRadius ((indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
        4 * ((connection index).errorScale + 2 * (angular index).errorScale)))) stage +
          8 * (indices.length : Rational) * ((indices.length : Rational) *
            (2 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * width ^ 4)) := by
  apply RefinementProgram.Admits.geometric_sample_le_uniform indices connection angular _ _
    (fun index _ => connectionAdmitted index) (fun index _ => angularAdmitted index)
    (2 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * width ^ 4) ?_
    connectionGeometric angularGeometric connection_eq angular_eq stage
  intro index _ parameter lower upper
  have retained := reading.entry_within index 0 1 within
  have timeBounds := retained.sourceParameter_bounds parameter lower upper
  let time := Affine.sourceParameter (reading.entry index).interval parameter
  have domain := bounds.2.2.2.1 time (retained.1.trans timeBounds.1) (timeBounds.2.trans retained.2.2)
  let data := Field.Differential.ofPoint partials (map.eval ⟨time, 0⟩) domain.metric
  let actualConnection := Connection.ofDifferential data
  exact reading.angular_pullback_error_le index circleDifferential time width chain within widths widthLe
    timeBounds.1 timeBounds.2 expression original floor secantBound valueBound bounds actualConnection

/-- A genuine original dyadic bank pays the complete admitted source word by its actual dyadic depth.

The original unit seed identifies only the retained entry inventory in
proofs; neither seed nor bank is reconstructed by a reader. The exact index
word preserves each bounded occurrence in order. Actual dyadic count and
width identities reduce the derived finite physical error to its original
quarter-radius payment, separately from source sampling.
-/
theorem source_sample_dyadic_le {bank : Bank scale path differential} (reading : Path bank)
    (indices : List (Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (connection angular : Index bank → RefinementProgram)
    (connectionAdmitted : ConnectionAdmission reading connection) (angularAdmitted : AngularAdmission reading angular)
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (values : At scale path differential Grid.unitInterval) (depth : Nat)
    (entries : bank.entries = ((Bank.ofUnit values).advance depth).entries)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (connectionGeometric angularGeometric : GeometricApproximation)
    (connection_eq : connectionGeometric = RefinementProgram.geometricSum (indices.map connection))
    (angular_eq : angularGeometric = RefinementProgram.geometricSum (indices.map angular)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (connectionGeometric.sample stage - angularGeometric.sample stage) ≤
      quarterRadius ((indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
        4 * ((connection index).errorScale + 2 * (angular index).errorScale)))) stage +
          quarterRadius (2 * refinementScale floor secantBound valueBound) depth := by
  have chain : Interval.Chain 0 1 (bank.entries.map Entry.interval) := by
    rewrite [entries]
    exact (Bank.ofUnit values).advance_chain 0 1 (Bank.ofUnit_chain values) depth
  have within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1 := by
    rewrite [entries]
    exact (Bank.ofUnit values).advance_within 0 1 (Bank.ofUnit_within values) depth
  have widths : ∀ entry ∈ bank.entries, entry.interval.finish - entry.interval.start ≤ (1 / 2 : Rational) ^ depth := by
    intro entry member
    rewrite [entries] at member
    exact ((Bank.ofUnit values).advance_width (Bank.ofUnit_width values) depth entry member).le
  have length : indices.length = bank.entries.length :=
    (congrArg List.length inventory).trans (Purelib.Data.List.OfFn.Basic.length_ofFn)
  have count : indices.length = 2 ^ depth := by
    apply length.trans
    rewrite [entries, Bank.advance_length, Bank.ofUnit_length, Nat.mul_one]
    rfl
  apply (reading.source_sample_le indices connection angular connectionAdmitted angularAdmitted circleDifferential
    partials chain within ((1 / 2 : Rational) ^ depth) widths (dyadic_width_bounds depth).2 expression original
    floor secantBound valueBound bounds connectionGeometric angularGeometric connection_eq angular_eq stage).trans_eq
  apply congrArg (quarterRadius ((indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
    4 * ((connection index).errorScale + 2 * (angular index).errorScale)))) stage + ·)
  rewrite [count]
  have scaled (count fourth : Rational) :
      8 * count * (count * (2 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3) * fourth)) =
        count * (count * ((2 * refinementScale floor secantBound valueBound) * fourth)) := by
    dsimp only [refinementScale]
    ring1
  rewrite [scaled]
  exact dyadic_count_fourth (2 * refinementScale floor secantBound valueBound) depth

end Path

namespace Bank

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}
  {product : Multiplication}

/-- Store one source-cache tuple at each original bounded physical occurrence index. -/
@[expose] def AngularSources (bank : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (factory : Entry.AngularSource.Factory := ⟨Step.Angular.expression, Step.Angular.ofExpression⟩) : Type 1 :=
  Vector.DependentVector (fun index : Path.Index bank =>
    Entry.AngularSource (bank.entries[index.val]'index.isLt) factory)

namespace AngularSources

/-- Materialize all actual original occurrence sources once while retaining their original physical entry pointers. -/
def ofBank (bank : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (factory : Entry.AngularSource.Factory := ⟨Step.Angular.expression, Step.Angular.ofExpression⟩) :
    AngularSources bank factory :=
  Vector.DependentVector.ofFn (fun index => Entry.AngularSource.ofEntry (bank.entries[index.val]'index.isLt) factory)

/-- The complete source factory retains the same original bank, bounded indices and supplied source factory. -/
theorem ofBank_original (bank : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (factory : Entry.AngularSource.Factory) :
    ofBank bank factory = Vector.DependentVector.ofFn
      (fun index : Path.Index bank =>
        Entry.AngularSource.ofEntry (bank.entries[index.val]'index.isLt) factory) := by rfl

/-- Reading one materialized source retains its same original physical entry and complete source tuple. -/
theorem ofBank_get (bank : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (factory : Entry.AngularSource.Factory) (index : Path.Index bank) :
    (ofBank bank factory).get index = Entry.AngularSource.ofEntry (bank.entries[index.val]'index.isLt) factory :=
  Vector.DependentVector.ofFn_get _ index

end AngularSources

/-- Retain one actual affine source cache at each original physical occurrence with its own genuine quotient bounds.

The original integrand and actual interval bank remain indices. Bounds are
separate per-occurrence scalars; the original source programs retain their
own polynomial stages, observations and error scales.
-/
@[expose] def AffineSources (bank : Bank scale path differential) (integrand : RationalPolynomial)
    (lower upper numeratorBound : Path.Index bank → Rational) : Type 1 :=
  Vector.DependentVector (fun index : Path.Index bank =>
    RefinementProgram.AffineSource integrand (bank.entries[index.val]'index.isLt).interval
      (lower index) (upper index) (numeratorBound index))

namespace AffineSources

/-- Construct each actual affine source once using the already retained original angular-source span table.

Only the new original affine map, actual pulled quotient and reciprocal
program are constructed. Every span reads the supplied original angular
cache, and every interval reads its actual original physical entry. The
whole-cell bounds concern those actual coefficient tables.
-/
def ofAngular (bank : Bank scale path differential) (angular : AngularSources bank)
    (integrand : RationalPolynomial) (lower upper numeratorBound : Path.Index bank → Rational)
    (bounds : ∀ index : Path.Index bank, RefinementProgram.RationalBounds
      (integrand.pullback (RationalPolynomial.affine
        (bank.entries[index.val]'index.isLt).interval.start (angular.get index).width))
        (lower index) (upper index) (numeratorBound index)) :
    AffineSources bank integrand lower upper numeratorBound :=
  Vector.DependentVector.ofFn (fun index =>
    let retained := angular.get index
    let entry := bank.entries[index.val]'index.isLt
    let parameter := RationalPolynomial.affine entry.interval.start retained.width
    let pulled := integrand.pullback parameter
    RefinementProgram.AffineSource.ofExpression integrand entry.interval (lower index) (upper index)
      (numeratorBound index) parameter (congrArg (RationalPolynomial.affine entry.interval.start) retained.width_eq)
      pulled rfl (bounds index))

/-- Construct actual affine sources on the same original bank from genuine whole-unit integrand bounds.

Every parameter span reads the supplied angular cache. Actual ordered
interval membership derives each pulled numerator payment from the same
whole-unit bounds; no callback assumes the source or its integral meaning.
-/
def ofBounds (bank : Bank scale path differential) (angular : AngularSources bank)
    (integrand : RationalPolynomial) (lower upper numeratorBound : Rational)
    (bounds : RefinementProgram.RationalBounds integrand lower upper numeratorBound)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within 0 1) :
    AffineSources bank integrand (fun _ => lower) (fun _ => upper)
      (fun index => numeratorBound * (angular.get index).width ^ 2) :=
  ofAngular bank angular integrand (fun _ => lower) (fun _ => upper)
    (fun index => numeratorBound * (angular.get index).width ^ 2) (by
      intro index
      have genuine := RefinementProgram.AffineSource.bounds_ofInterval integrand
        (bank.entries[index.val]'index.isLt).interval lower upper numeratorBound bounds
        (within _ (List.getElem_mem index.isLt))
      rewrite [(angular.get index).width_eq]
      have order : numeratorBound *
          ((bank.entries[index.val]'index.isLt).interval.finish -
            (bank.entries[index.val]'index.isLt).interval.start) ^ 2 =
          ((bank.entries[index.val]'index.isLt).interval.finish -
            (bank.entries[index.val]'index.isLt).interval.start) ^ 2 * numeratorBound := by ring1
      rewrite [order]
      exact genuine)

end AffineSources

namespace Paid

/-- The same original Paid request pays the true source mesh term at every retained later dyadic depth.

The retained initial squared scale multiplies the normalized source error.
Its source mesh scale is half the original physical movement scale, so the
same original payment leaves the other half for independently requested
source sampling. No second physical-bank request is constructed.
-/
theorem source_mesh_paid {bank : Bank scale path differential} {current : Nat} {target : Rational}
    (initial floor secantBound valueBound : Rational) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (paid : Paid bank current (initial ^ 2 * (4 * refinementScale floor secantBound valueBound)) target)
    (later : Nat) :
    initial ^ 2 * quarterRadius (2 * refinementScale floor secantBound valueBound) (paid.index + later) <
      target / 2 := by
  have nonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct initial)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (refinementScale_nonnegative floorPositive secantNonnegative valueNonnegative))
  have original := (quarterRadius_antitone nonnegative (Nat.le_add_right paid.index later)).trans_lt paid.payment
  have half := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 1 / 2) original
  apply (show initial ^ 2 * quarterRadius (2 * refinementScale floor secantBound valueBound) (paid.index + later) =
      (1 / 2) * quarterRadius (initial ^ 2 * (4 * refinementScale floor secantBound valueBound))
        (paid.index + later) by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ (paid.index + later) = decay
    calc
      _ = 2 * (initial ^ 2 * refinementScale floor secantBound valueBound * decay) := by ring1
      _ = ((1 / 2 : Rational) * 4) *
          (initial ^ 2 * refinementScale floor secantBound valueBound * decay) := by
        rewrite [show (1 / 2 : Rational) * 4 = 2 by decide]
        rfl
      _ = _ := by ring1).trans_lt
  exact half.trans_eq (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1)

/-- Every supplied retained later bank pays its actual source word with the SAME original physical Paid request.

Original bank, path, index word and program admissions remain explicit.
Only erased advancement provenance identifies the later inventory. The
actual geometric observations are supplied, and genuine finite residual,
count and mesh laws derive the paid comparison without constructing any
bank, source, observation or prefix cache in the comparison.
-/
theorem source_later_sample_le {currentBank : Bank scale path differential} {current : Nat} {target : Rational}
    (initial : Rational) (_initial_eq : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (values : At scale path differential Grid.unitInterval)
    (current_original : currentBank = (Bank.ofUnit values).advance current)
    (paid : Paid currentBank current (initial ^ 2 * (4 * refinementScale floor secantBound valueBound)) target)
    (later : Nat) (bank : Bank scale path differential) (continued : bank = paid.bank.advance later)
    (reading : Path bank) (indices : List (Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (connection angular : Path.Index bank → RefinementProgram)
    (connectionAdmitted : reading.ConnectionAdmission connection) (angularAdmitted : reading.AngularAdmission angular)
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale)))
    (connectionGeometric angularGeometric : GeometricApproximation) :
    connectionGeometric = RefinementProgram.geometricSum (indices.map connection) →
    angularGeometric = RefinementProgram.geometricSum (indices.map angular) →
    ∀ (stage : Nat),
    initial ^ 2 * Gaussian.Norm.Basic.normSq (connectionGeometric.sample stage - angularGeometric.sample stage) <
      initial ^ 2 * quarterRadius ((indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
        4 * ((connection index).errorScale + 2 * (angular index).errorScale)))) stage + target / 2 := by
  intro connection_eq angular_eq stage
  have actualBank : bank = (Bank.ofUnit values).advance (paid.index + later) :=
    continued.trans ((congrArg (fun retained => retained.advance later) (paid.seed_eq current_original)).trans
      (Bank.advance_add _ paid.index later))
  have discrepancy := reading.source_sample_dyadic_le indices inventory connection angular
    connectionAdmitted angularAdmitted
    circleDifferential partials values (paid.index + later) (congrArg Bank.entries actualBank) expression original
    floor secantBound valueBound bounds connectionGeometric angularGeometric connection_eq angular_eq stage
  have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct discrepancy (Arithmetic.sq_nonneg_direct initial)
  have mesh := source_mesh_paid initial floor secantBound valueBound bounds.1 bounds.2.1 bounds.2.2.1 paid later
  exact multiplied.trans_lt ((show initial ^ 2 *
      (quarterRadius ((indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
        4 * ((connection index).errorScale + 2 * (angular index).errorScale)))) stage +
          quarterRadius (2 * refinementScale floor secantBound valueBound) (paid.index + later)) =
      initial ^ 2 * quarterRadius ((indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
        4 * ((connection index).errorScale + 2 * (angular index).errorScale)))) stage +
          initial ^ 2 * quarterRadius (2 * refinementScale floor secantBound valueBound) (paid.index + later) by
        ring1).trans_lt
    (Arithmetic.add_lt_add_left_direct mesh _))

open Purelib.Approximation.Rational.Geometric

/-- The actual paid physical word compares both saved source outputs at its requested Gaussian tolerance.

The original metric scale converts the actual bank request into source
units. Genuine connection residuals, independent source sampling and the
same two completed observation controllers derive the comparison. Both
whole folds, their heads and original controller factories remain explicit;
no source, path, observation or fold constructor is executed here.
-/
def source_output_comparison_ofObservations
    {saved : Bank scale path differential} {current : Nat}
    (values : At scale path differential Grid.unitInterval)
    (initial : Rational)
    (initialOriginal : initial = scale.eval (Point.environment (map.eval ⟨0, 0⟩)))
    (expression : RationalPolynomial) (expressionOriginal : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (epsilon : Rational) (positive : 0 < epsilon)
    (paid : Paid saved current (initial ^ 2 * (4 * refinementScale floor secantBound valueBound))
      (initial ^ 2 * (epsilon / 512)))
    (savedOriginal : saved = (Bank.ofUnit values).advance current)
    (later : Nat) (bank : Bank scale path differential) (continued : bank = paid.bank.advance later)
    (reading : Path bank) (indices : List (Path.Index bank)) (inventory : indices = List.ofFn (fun index => index))
    (connection angular : Path.Index bank → RefinementProgram)
    (connectionAdmitted : reading.ConnectionAdmission connection) (angularAdmitted : reading.AngularAdmission angular)
    (circleDifferential : (Circle.circle 1).Differential)
    (partials : Field.Expressions (Field.conformal (RationalFunction.mul scale scale))) :
    ∀ (connectionHeads angularHeads : Path.Index bank → CoherentNamed)
      (connectionHeadsOriginal : ∀ index, connectionHeads index = (connection index).output)
      (angularHeadsOriginal : ∀ index, angularHeads index = (angular index).output)
      (connectionOutput angularOutput : CoherentNamed)
      (connectionOutputOriginal : connectionOutput = RefinementProgram.outputSum (indices.map connection))
      (angularOutputOriginal : angularOutput = RefinementProgram.outputSum (indices.map angular))
      (connectionGeometric angularGeometric : GeometricApproximation)
      (connectionGeometricOriginal : connectionGeometric = RefinementProgram.geometricSum (indices.map connection))
      (angularGeometricOriginal : angularGeometric = RefinementProgram.geometricSum (indices.map angular))
      (connectionMeaning : Equivalence.NamedEquivalent connectionOutput.name
        (PeriodMatrix.geometricNamed connectionGeometric).name)
      (angularMeaning : Equivalence.NamedEquivalent angularOutput.name
        (PeriodMatrix.geometricNamed angularGeometric).name),
    connectionMeaning =
      RefinementProgram.outputSum_equivalent_geometricSum_ofObservations connection connectionHeads
        connectionHeadsOriginal indices connectionOutput connectionGeometric
          connectionOutputOriginal connectionGeometricOriginal →
    angularMeaning =
      RefinementProgram.outputSum_equivalent_geometricSum_ofObservations angular angularHeads
        angularHeadsOriginal indices angularOutput angularGeometric
          angularOutputOriginal angularGeometricOriginal →
    Nat → ∀ (leftStart rightStart : Nat),
    Equivalence.Comparison (Name.Sampling.approximation connectionOutput.name)
      (Name.Sampling.approximation angularOutput.name) leftStart rightStart epsilon := by
  intro _connectionHeads _angularHeads _connectionHeadsOriginal _angularHeadsOriginal
    connectionOutput angularOutput _connectionOutputOriginal _angularOutputOriginal
    connectionGeometric angularGeometric connectionGeometricOriginal angularGeometricOriginal
    connectionMeaning angularMeaning _connectionMeaningOriginal _angularMeaningOriginal
    sourceStart leftStart rightStart
  let portion := epsilon / 512
  have divisorPositive : (0 : Rational) < 512 := Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)
  have portionPositive : 0 < portion := Fraction.Order.Field.div_pos_direct positive divisorPositive
  have initialPositive : 0 < initial := by
    rewrite [initialOriginal]
    exact (bounds.2.2.2.1 0 (by decide) (by decide)).2.2
  have squarePositive := Arithmetic.pow_pos_direct initialPositive 2
  let sourceScale := (indices.length : Rational) * Squares.coordinateSum (indices.map (fun index =>
    4 * ((connection index).errorScale + 2 * (angular index).errorScale)))
  have sourceNonnegative : 0 ≤ sourceScale :=
    RefinementProgram.Admits.sample_scale_nonnegative indices connection angular
  let samplingScale := sourceScale + connectionGeometric.errorScale + angularGeometric.errorScale
  have sourceBound : sourceScale ≤ samplingScale :=
    (show sourceScale = sourceScale + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl sourceScale)
          connectionGeometric.errorScale_nonneg) angularGeometric.errorScale_nonneg)
  have connectionBound : connectionGeometric.errorScale ≤ samplingScale :=
    (show connectionGeometric.errorScale = 0 + connectionGeometric.errorScale + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct sourceNonnegative
          (Fraction.Order.Basic.le_refl connectionGeometric.errorScale)) angularGeometric.errorScale_nonneg)
  have angularBound : angularGeometric.errorScale ≤ samplingScale :=
    (show angularGeometric.errorScale = 0 + 0 + angularGeometric.errorScale by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct sourceNonnegative connectionGeometric.errorScale_nonneg)
          (Fraction.Order.Basic.le_refl angularGeometric.errorScale))
  let stage := Search.firstQuarterBelow samplingScale sourceStart portion
  have sampled := Search.firstQuarterBelow_accurate samplingScale (sourceNonnegative.trans sourceBound)
    sourceStart portion portionPositive
  have sourcePaid := (quarterRadius_scale_mono sourceBound stage).trans sampled.le
  have connectionPaid := (quarterRadius_scale_mono connectionBound stage).trans sampled.le
  have angularPaid := (quarterRadius_scale_mono angularBound stage).trans sampled.le
  have fixed : Norm.Basic.normSq (connectionGeometric.sample stage - angularGeometric.sample stage) ≤
      2 * portion := by
    have actual := paid.source_later_sample_le initial initialOriginal expression expressionOriginal
      floor secantBound valueBound bounds values savedOriginal later bank continued reading indices inventory
      connection angular connectionAdmitted angularAdmitted circleDifferential partials
      connectionGeometric angularGeometric connectionGeometricOriginal angularGeometricOriginal stage
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct sourcePaid squarePositive.le
    have scaled :
        Norm.Basic.normSq (connectionGeometric.sample stage - angularGeometric.sample stage) * initial ^ 2 <
          (portion + portion / 2) * initial ^ 2 := by
      apply (show _ = initial ^ 2 *
        Norm.Basic.normSq (connectionGeometric.sample stage - angularGeometric.sample stage) by ring1).trans_lt
      exact actual.trans_le ((Arithmetic.add_le_add_direct multiplied
        (Fraction.Order.Basic.le_refl (initial ^ 2 * portion / 2))).trans_eq (by
          dsimp only [portion]
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1))
    have cancelled := Arithmetic.lt_of_mul_lt_mul_right_direct scaled squarePositive
    have half : portion / 2 ≤ portion := by
      calc
        _ = portion * (2 : Rational)⁻¹ := Fraction.Field.div_eq_mul_inv_direct _ _
        _ ≤ portion * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) portionPositive.le
        _ = portion := by ring1
    exact cancelled.le.trans ((Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl portion) half).trans_eq
      (by ring1))
  let before := Equivalence.Equivalent.trans connectionMeaning
    (Equivalence.Equivalent.toNamed_sampling connectionGeometric.toApproximation)
  let after := (Equivalence.Equivalent.trans angularMeaning
    (Equivalence.Equivalent.toNamed_sampling angularGeometric.toApproximation)).symm
  let left := before.compare leftStart stage portion portionPositive
  let right := after.compare stage rightStart portion portionPositive
  refine ⟨left.leftIndex, right.rightIndex, left.left_ge, right.right_ge, ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have firstPaid := left.close leftOrder (Nat.le_refl _)
  have lastPaid := right.close (Nat.le_refl _) rightOrder
  have firstDrift := (connectionGeometric.later_close left.right_ge).trans connectionPaid
  have lastDrift := (Norm.Bounds.normSq_sub_symm _ _).trans_le
    ((angularGeometric.later_close right.left_ge).trans angularPaid)
  have middle := Norm.Bounds.normSq_sub_le_weighted_sum
    (connectionGeometric.sample left.rightIndex) (connectionGeometric.sample stage) (angularGeometric.sample stage)
    (angularGeometric.sample right.leftIndex) portion (2 * portion) portion firstDrift fixed lastDrift
  have outer := Norm.Bounds.normSq_sub_le_weighted_sum
    ((Name.Sampling.approximation connectionOutput.name).sample leftLater)
    (connectionGeometric.sample left.rightIndex) (angularGeometric.sample right.leftIndex)
    ((Name.Sampling.approximation angularOutput.name).sample rightLater)
    portion (2 * (portion + 2 * (2 * portion + portion))) portion firstPaid.le middle lastPaid.le
  have margin := Arithmetic.mul_lt_mul_of_pos_right_direct
    (Fraction.Cast.Order.natCast_lt_direct (m := 62) (n := 512) (by decide)) portionPositive
  exact outer.trans_lt ((show 2 * (portion + 2 * (2 * (portion + 2 * (2 * portion + portion)) + portion)) =
      62 * portion by ring1).trans_lt (margin.trans_eq (by
        calc
          _ = (epsilon / 512) * 512 := by ring1
          _ = epsilon := Fraction.Field.div_mul_cancel_of_ne _ _ divisorPositive.ne')))

end Paid

end Bank

section

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}
  {product : Multiplication}

set_option genInjectivity false in
/-- Retained productive heads, whole output fold, geometric fold and their equivalence controller. -/
structure ObservationsData (count : Nat) : Type 1 where
  /-- The same retained original productive head vector. -/
  heads : Data.Vector CoherentNamed count
  /-- The same retained original whole productive output. -/
  output : CoherentNamed
  /-- The same independently retained programme-geometric whole fold. -/
  geometric : GeometricApproximation
  /-- The same completed original comparison of its own productive and geometric observations. -/
  meaning : Equivalence.NamedEquivalent output.name (PeriodMatrix.geometricNamed geometric).name

set_option genInjectivity false in
/-- Exact factory equations certifying retained whole-word observation caches. -/
structure ObservationsLaws {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank))
    (data : ObservationsData bank.entries.length) : Prop where
  /-- Every retained head is the original output of that same programme. -/
  heads_eq : ∀ index : Path.Index bank, data.heads index = (program index).output
  /-- The retained output has the original ordered programme-fold identity. -/
  output_eq : data.output = RefinementProgram.outputSum (word.map program)
  /-- The retained geometric fold has the original programme-stage factory identity. -/
  geometric_eq : data.geometric = RefinementProgram.geometricSum (word.map program)
  /-- The saved controller is the actual original supplied-observation factory on these same caches. -/
  meaning_eq : data.meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
    data.heads heads_eq word data.output data.geometric output_eq geometric_eq

set_option genInjectivity false in
/-- Exact original heads, whole folds and completed same-program controller for one retained source word. -/
structure Observations {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank)) : Type 1 where
  /-- The four retained productive, geometric and controller observation values. -/
  data : ObservationsData bank.entries.length
  /-- The exact constructor equations for the retained observation caches. -/
  laws : ObservationsLaws program word data

namespace Observations

/-- The same retained original productive head vector. -/
abbrev heads {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) : Data.Vector CoherentNamed bank.entries.length :=
  actual.data.heads

/-- The same retained original whole productive output. -/
abbrev output {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) : CoherentNamed :=
  actual.data.output

/-- The same independently retained programme-geometric whole fold. -/
abbrev geometric {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) : GeometricApproximation :=
  actual.data.geometric

/-- The same completed original comparison of its own productive and geometric observations. -/
abbrev meaning {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) :
    Equivalence.NamedEquivalent actual.output.name (PeriodMatrix.geometricNamed actual.geometric).name :=
  actual.data.meaning

/-- Every retained head is the original output of that same programme. -/
theorem heads_original {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) :
    ∀ index : Path.Index bank, actual.heads index = (program index).output :=
  actual.laws.heads_eq

/-- The retained output has the original ordered programme-fold identity. -/
theorem output_original {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) :
    actual.output = RefinementProgram.outputSum (word.map program) :=
  actual.laws.output_eq

/-- The retained geometric fold has the original programme-stage factory identity. -/
theorem geometric_original {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) :
    actual.geometric = RefinementProgram.geometricSum (word.map program) :=
  actual.laws.geometric_eq

/-- The saved controller is the actual original supplied-observation factory on these same caches. -/
theorem meaning_original {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {program : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (actual : Observations program word) :
    actual.meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
      actual.heads actual.heads_original word actual.output actual.geometric
      actual.output_original actual.geometric_original :=
  actual.laws.meaning_eq

/-- Adopt the same original complete source observations and their actual retained controller. -/
def ofCaches {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank))
    (heads : Data.Vector CoherentNamed bank.entries.length)
    (headsOriginal : ∀ index : Path.Index bank, heads index = (program index).output)
    (output : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum (word.map program))
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = RefinementProgram.geometricSum (word.map program))
    (meaning : Equivalence.NamedEquivalent output.name
      (PeriodMatrix.geometricNamed geometric).name)
    (meaningOriginal : meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
      (fun index => heads index) headsOriginal word output geometric outputOriginal geometricOriginal) :
    Observations program word :=
  ⟨⟨heads, output, geometric, meaning⟩, ⟨headsOriginal, outputOriginal, geometricOriginal, meaningOriginal⟩⟩

/-- The original cache adopter retains its complete supplied record, including all original proof fields.

No observation, productive head or comparison is recomputed. The same
index-bound caches and exact completed controller remain fields of the
original record, for every retained bank operation.
-/
private theorem ofCaches_original_proof {bank : Bank scale path source coefficient rotationFactory product
    normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank))
    (heads : Data.Vector CoherentNamed bank.entries.length)
    (headsOriginal : ∀ index : Path.Index bank, heads index = (program index).output)
    (output : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum (word.map program))
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = RefinementProgram.geometricSum (word.map program))
    (meaning : Equivalence.NamedEquivalent output.name
      (PeriodMatrix.geometricNamed geometric).name)
    (meaningOriginal : meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
      (fun index => heads index) headsOriginal word output geometric outputOriginal geometricOriginal) :
    ofCaches program word heads headsOriginal output outputOriginal geometric geometricOriginal
      meaning meaningOriginal =
      (⟨⟨heads, output, geometric, meaning⟩,
        ⟨headsOriginal, outputOriginal, geometricOriginal, meaningOriginal⟩⟩ :
          Observations program word) := rfl

/-- The original cache adopter retains its complete supplied record, including all original proof fields.

No observation, productive head or comparison is recomputed. The same
index-bound caches and exact completed controller remain fields of the
original record, for every retained bank operation.
-/
theorem ofCaches_original {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank))
    (heads : Data.Vector CoherentNamed bank.entries.length)
    (headsOriginal : ∀ index : Path.Index bank, heads index = (program index).output)
    (output : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum (word.map program))
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = RefinementProgram.geometricSum (word.map program))
    (meaning : Equivalence.NamedEquivalent output.name
      (PeriodMatrix.geometricNamed geometric).name)
    (meaningOriginal : meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
      (fun index => heads index) headsOriginal word output geometric outputOriginal geometricOriginal) :
    ofCaches program word heads headsOriginal output outputOriginal geometric geometricOriginal
      meaning meaningOriginal =
      (⟨⟨heads, output, geometric, meaning⟩,
        ⟨headsOriginal, outputOriginal, geometricOriginal, meaningOriginal⟩⟩ :
          Observations program word) :=
  ofCaches_original_proof program word heads headsOriginal output outputOriginal geometric geometricOriginal
    meaning meaningOriginal

/-- Materialize the missing heads, both whole observations and their original comparison exactly once. -/
def prepare {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank)) :
    Observations program word :=
  let heads := Vector.Basic.vectorOfFn (fun index => (program index).output)
  have original : ∀ index : Path.Index bank, heads index = (program index).output :=
    fun index => Vector.Basic.vectorOfFn_apply _ index
  let output := Sum.sumList (word.map (fun index => heads index))
  have outputOriginal : output = RefinementProgram.outputSum (word.map program) := by
    rewrite [RefinementProgram.outputSum_eq_sumList, Map.map_map]
    apply congrArg Sum.sumList
    exact Map.map_congr_left (fun index _ => original index)
  let geometric := RefinementProgram.geometricSum (word.map program)
  let meaning := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
    (fun index => heads index) original word output geometric outputOriginal rfl
  ofCaches program word heads original output outputOriginal geometric rfl meaning rfl

/-- The shared preparation branch agrees on every input with the original complete retained-cache construction.

The equality preserves the entire record, including both independent whole
folds and the completed same-program controller. It unfolds no source or
physical bank and assumes no comparison between distinct integrands.
-/
private theorem prepare_original_proof {bank : Bank scale path source coefficient rotationFactory product
    normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank)) :
    prepare program word =
  let heads := Vector.Basic.vectorOfFn (fun index => (program index).output)
  have original : ∀ index : Path.Index bank, heads index = (program index).output :=
    fun index => Vector.Basic.vectorOfFn_apply _ index
  let output := Sum.sumList (word.map (fun index => heads index))
  have outputOriginal : output = RefinementProgram.outputSum (word.map program) := by
    rewrite [RefinementProgram.outputSum_eq_sumList, Map.map_map]
    apply congrArg Sum.sumList
    exact Map.map_congr_left (fun index _ => original index)
  let geometric := RefinementProgram.geometricSum (word.map program)
  let meaning := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
    (fun index => heads index) original word output geometric outputOriginal rfl
  ⟨⟨heads, output, geometric, meaning⟩, ⟨original, outputOriginal, rfl, rfl⟩⟩ := rfl

/-- The shared preparation branch agrees on every input with the original complete retained-cache construction.

The equality preserves the entire record, including both independent whole
folds and the completed same-program controller. It unfolds no source or
physical bank and assumes no comparison between distinct integrands.
-/
theorem prepare_original {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank)) :
    prepare program word =
  let heads := Vector.Basic.vectorOfFn (fun index => (program index).output)
  have original : ∀ index : Path.Index bank, heads index = (program index).output :=
    fun index => Vector.Basic.vectorOfFn_apply _ index
  let output := Sum.sumList (word.map (fun index => heads index))
  have outputOriginal : output = RefinementProgram.outputSum (word.map program) := by
    rewrite [RefinementProgram.outputSum_eq_sumList, Map.map_map]
    apply congrArg Sum.sumList
    exact Map.map_congr_left (fun index _ => original index)
  let geometric := RefinementProgram.geometricSum (word.map program)
  let meaning := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
    (fun index => heads index) original word output geometric outputOriginal rfl
  ⟨⟨heads, output, geometric, meaning⟩, ⟨original, outputOriginal, rfl, rfl⟩⟩ :=
  prepare_original_proof program word

/-- The exact cache adopter returns the supplied productive output. -/
private theorem ofCaches_output_proof {bank : Bank scale path source coefficient rotationFactory product
    normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank))
    (heads : Data.Vector CoherentNamed bank.entries.length)
    (headsOriginal : ∀ index : Path.Index bank, heads index = (program index).output)
    (output : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum (word.map program))
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = RefinementProgram.geometricSum (word.map program))
    (meaning : Equivalence.NamedEquivalent output.name
      (PeriodMatrix.geometricNamed geometric).name)
    (meaningOriginal : meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
      (fun index => heads index) headsOriginal word output geometric outputOriginal geometricOriginal) :
    (ofCaches program word heads headsOriginal output outputOriginal geometric geometricOriginal
      meaning meaningOriginal).output = output := rfl

/-- Read the same supplied productive output from the original complete cache adopter. -/
theorem ofCaches_output {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (program : Path.Index bank → RefinementProgram) (word : List (Path.Index bank))
    (heads : Data.Vector CoherentNamed bank.entries.length)
    (headsOriginal : ∀ index : Path.Index bank, heads index = (program index).output)
    (output : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum (word.map program))
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = RefinementProgram.geometricSum (word.map program))
    (meaning : Equivalence.NamedEquivalent output.name
      (PeriodMatrix.geometricNamed geometric).name)
    (meaningOriginal : meaning = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations program
      (fun index => heads index) headsOriginal word output geometric outputOriginal geometricOriginal) :
    (ofCaches program word heads headsOriginal output outputOriginal geometric geometricOriginal
      meaning meaningOriginal).output = output :=
  ofCaches_output_proof program word heads headsOriginal output outputOriginal geometric geometricOriginal
    meaning meaningOriginal

/-- Exact original programme-callback identity transports the same entire observed cache by erased equality. -/
def transport {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {first last : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (same : first = last) (actual : Observations first word) : Observations last word := same ▸ actual

/-- Erased exact programme-index transport keeps the original productive output object. -/
theorem transport_output {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {first last : Path.Index bank → RefinementProgram} {word : List (Path.Index bank)}
    (same : first = last) (actual : Observations first word) :
    (transport same actual).output = actual.output := by
  cases same
  rfl

end Observations

end

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word
