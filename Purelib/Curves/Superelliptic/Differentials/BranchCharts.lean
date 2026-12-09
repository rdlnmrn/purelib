module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Curves.Superelliptic.Charts.Branch.Samples
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Finite mixed density model at a retained branch center

The complete saved differential rows are evaluated once at an actual paid
center reading. Their complementary powers remain polynomials in the
original branch parameter. A common original derivative scales the total.
-/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Branches.Neighborhoods

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {center : Coordinate neighborhoods index 0 (neighborhoods.zero_inside index)} {stage : Nat}

set_option genInjectivity false in
/-- The finite model from one paid original branch-center coordinate.

The original derivative polynomial, its value at the retained reading,
the original cleared rows and the resulting coefficient polynomial are
stored as values with exact readbacks. The ordered coefficient family
and nonnegative parameter powers include the center.
-/
public structure BranchPolynomial (rows : curve.RowPolynomials coefficients)
    (center : Coordinate neighborhoods index 0 (neighborhoods.zero_inside index)) (stage : Nat) : Type where
  /-- The paid original center reading at the requested stage. -/
  readingEntry : {x : Canonical // x = center.paidReading stage}
  /-- The derivative of the original curve polynomial. -/
  derivativeEntry : {q : CoefficientPolynomial // q = Dense.Gaussian.GCD.derivative curve.polynomial}
  /-- The derivative value evaluated at the retained center reading. -/
  denominatorEntry : {d : Canonical // d = derivativeEntry.val.eval readingEntry.val}
  /-- The cleared mixed numerator polynomial at the retained center reading. -/
  numeratorEntry : {p : CoefficientPolynomial // p = curve.clearedPolynomial coefficients rows readingEntry.val}
  /-- The scaled mixed density polynomial at the center reading. -/
  densityEntry : {density : CoefficientPolynomial //
    density = numeratorEntry.val.scale ((sheets : Canonical) * denominatorEntry.val⁻¹)}

/-- Prepare the mixed density polynomial from the same supplied center cache at its requested paid stage. -/
public def prepareBranchPolynomial (rows : curve.RowPolynomials coefficients)
    (center : Coordinate neighborhoods index 0 (neighborhoods.zero_inside index)) (stage : Nat) :
    rows.BranchPolynomial center stage :=
  let reading := center.paidReading stage
  let derivative := Dense.Gaussian.GCD.derivative curve.polynomial
  let denominator := derivative.eval reading
  let numerator := curve.clearedPolynomial coefficients rows reading
  let density := numerator.scale ((sheets : Canonical) * denominator⁻¹)
  ⟨⟨reading, rfl⟩, ⟨derivative, rfl⟩, ⟨denominator, rfl⟩, ⟨numerator, rfl⟩, ⟨density, rfl⟩⟩

namespace BranchPolynomial

variable {rows : curve.RowPolynomials coefficients}

/-- Read the one paid original center sample materialized by the model. -/
@[expose] public def centerReading (model : rows.BranchPolynomial center stage) : Canonical := model.readingEntry.val

/-- The stored scalar is the actual center sample after the original derivative floor. -/
public theorem centerReading_eq (model : rows.BranchPolynomial center stage) :
    model.centerReading = center.paidReading stage := model.readingEntry.property

/-- Read the same original curve derivative polynomial retained by the model. -/
@[expose] public def derivative (model : rows.BranchPolynomial center stage) : CoefficientPolynomial :=
  model.derivativeEntry.val

/-- The stored derivative is the derivative of the original curve polynomial. -/
public theorem derivative_eq (model : rows.BranchPolynomial center stage) :
    model.derivative = Dense.Gaussian.GCD.derivative curve.polynomial := model.derivativeEntry.property

/-- Read the derivative value already computed at the same paid center sample. -/
@[expose] public def denominator (model : rows.BranchPolynomial center stage) : Canonical := model.denominatorEntry.val

/-- The stored denominator is the true derivative at the original paid center sample. -/
public theorem denominator_eq (model : rows.BranchPolynomial center stage) :
    model.denominator = model.derivative.eval model.centerReading := model.denominatorEntry.property

/-- Read the cleared mixed numerator already computed at the paid center sample. -/
@[expose] public def numerator (model : rows.BranchPolynomial center stage) : CoefficientPolynomial :=
  model.numeratorEntry.val

/-- The numerator uses every original saved row at the same center sample. -/
public theorem numerator_eq (model : rows.BranchPolynomial center stage) :
    model.numerator = curve.clearedPolynomial coefficients rows model.centerReading := model.numeratorEntry.property

/-- Read the model's retained Gaussian polynomial without evaluating a row again. -/
@[expose] public def polynomial (model : rows.BranchPolynomial center stage) : CoefficientPolynomial :=
  model.densityEntry.val

/-- The model reads the complete cleared numerator times the center derivative factor. -/
public theorem eval (model : rows.BranchPolynomial center stage) (point : Canonical) :
    model.polynomial.eval point = (sheets : Canonical) * (model.numerator.eval point / model.denominator) := by
  have coefficient : model.polynomial = model.numerator.scale ((sheets : Canonical) * model.denominator⁻¹) :=
    model.densityEntry.property
  rw [coefficient, Dense.Basic.DensePolynomial.eval_scale]
  change ((sheets : Canonical) * model.denominator⁻¹) * model.numerator.eval point =
    (sheets : Canonical) * (model.numerator.eval point * model.denominator⁻¹)
  ring1

variable {point : Canonical} {inside : (neighborhoods.box index).Contains point}

/-- Evaluate the complete mixed coefficient at one actual paid chart reading.

The same original point program supplies the base reading and its
derivative at that paid index. The polynomial cache from the center model
serves derivative evaluation at the point; all original saved rows are used.
-/
@[expose] public def readingAt (model : rows.BranchPolynomial center stage)
    (coordinate : Coordinate neighborhoods index point inside) (pointStage : Nat) : Canonical :=
  let source := coordinate.paidReading pointStage
  let denominator := model.derivative.eval source
  let numerator := (curve.clearedPolynomial coefficients rows source).eval point
  (sheets : Canonical) * (numerator / denominator)

/-- Read the point coefficient at the same requested residual stage used for the center model. -/
@[expose] public def reading (model : rows.BranchPolynomial center stage)
    (coordinate : Coordinate neighborhoods index point inside) : Canonical :=
  model.readingAt coordinate stage

/-- The model reading uses the same stage of the actual coordinate and inverse derivative streams. -/
public theorem readingAt_eq_paidStreams (model : rows.BranchPolynomial center stage)
    (coordinate : Coordinate neighborhoods index point inside) (pointStage : Nat) :
    model.readingAt coordinate pointStage =
      (sheets : Canonical) *
        ((curve.clearedPolynomial coefficients rows (coordinate.paidStream.sample pointStage)).eval point *
          coordinate.paidInverseDerivative.sample pointStage) := by
  let source := coordinate.paidReading pointStage
  change (sheets : Canonical) *
    ((curve.clearedPolynomial coefficients rows source).eval point / model.derivative.eval source) = _
  rw [coordinate.paidStream_sample pointStage, coordinate.paidInverseDerivative_sample pointStage,
    model.derivative_eq]
  rfl

/-- Materialize the same finite model's primitive on the supplied original parameter box. -/
public def primitive (model : rows.BranchPolynomial center stage) (region : Box) :
    Dense.Gaussian.Primitive.Certificate.DensePrimitive model.polynomial region :=
  Dense.Gaussian.Primitive.Certificate.DensePrimitive.ofPolynomial model.polynomial region

end BranchPolynomial

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
