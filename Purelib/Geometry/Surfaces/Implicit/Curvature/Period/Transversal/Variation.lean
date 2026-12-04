module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Jet
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.Tactic.Ring

/-! # Variation of a weighted implicit curvature sample

The original frame, ambient jet, radial weight and auxiliary time
are the inputs. Coefficient bounds for the cofactor, quadrance,
squared pivot and squared frame are computed independently. The final
quotient has those four values and the two scalar inputs as variables.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

set_option genInjectivity false in
/-- The actual geometric inputs to one radially weighted quarter-period sample. -/
public structure WeightedInput where
  /-- The original Jacobian weight at the radial tag. -/
  scale : Rational
  /-- The original auxiliary tag. -/
  time : Rational
  /-- The ambient implicit gradient at the sampled point. -/
  gradient : Vector3 Rational
  /-- The transversal of the original chart. -/
  transversal : Vector3 Rational
  /-- The fixed-clock first chart direction. -/
  first : Vector3 Rational
  /-- The fixed-clock second chart direction. -/
  second : Vector3 Rational
  /-- The ambient implicit Hessian at the sampled point. -/
  hessian : Matrix3 Rational

namespace WeightedInput

/-- The original input vectors in gradient, frame and Hessian-row order. -/
@[expose] public def vector (input : WeightedInput) (index : Fin 7) : Vector3 Rational :=
  Fin.cases input.gradient (Fin.cases input.transversal (Fin.cases input.first (Fin.cases input.second
    (Fin.cases input.hessian.rowT (Fin.cases input.hessian.rowR (Fin.cases input.hessian.rowS Fin.elim0)))))) index

/-- The radially weighted, original signed period value. -/
public def value (input : WeightedInput) : Rational :=
  input.scale * periodDensity input.gradient input.transversal input.first input.second input.hessian input.time

/-- The weighted sample is its original radial weight times the signed period value. -/
public theorem value_eq (input : WeightedInput) :
    input.value = input.scale *
      periodDensity input.gradient input.transversal input.first input.second input.hessian input.time := (rfl)

/-- The original cleared denominator is independent of the radial weight. -/
public def denominator (input : WeightedInput) : Rational :=
  periodDenominator input.gradient input.transversal input.first input.second input.time

/-- The actual cleared denominator retains the original jet, frame and time. -/
public theorem denominator_eq (input : WeightedInput) :
    input.denominator = periodDenominator input.gradient input.transversal input.first input.second input.time := (rfl)

/-- The original cofactor pairing times the squared frame volume, before the radial weight. -/
public def unweightedNumerator (input : WeightedInput) : Rational :=
  Graph.pairing input.hessian.adjugate input.gradient input.gradient *
    (Vector3.determinant input.first input.second input.transversal) ^ 2

/-- The exact cofactor and frame factors of the original unweighted numerator. -/
public theorem unweightedNumerator_eq (input : WeightedInput) :
    input.unweightedNumerator = Graph.pairing input.hessian.adjugate input.gradient input.gradient *
      (Vector3.determinant input.first input.second input.transversal) ^ 2 := (rfl)

/-- Changing the auxiliary time preserves the original unweighted numerator. -/
public theorem unweightedNumerator_setTime (input : WeightedInput) (time : Rational) :
    ({ input with time := time } : WeightedInput).unweightedNumerator = input.unweightedNumerator := (rfl)

/-- The radially weighted cleared numerator uses the same original cofactor and frame. -/
public def numerator (input : WeightedInput) : Rational := input.scale * input.unweightedNumerator

/-- The original period integrand is the unweighted numerator over the original cleared denominator. -/
public theorem period_eq_quotient (input : WeightedInput) (regular : input.gradient.dot input.transversal ≠ 0)
    (frame : Vector3.determinant input.first input.second input.transversal ≠ 0) :
    periodDensity input.gradient input.transversal input.first input.second input.hessian input.time =
      input.unweightedNumerator / input.denominator :=
  periodDensity_eq_quotient _ _ _ _ _ _ regular frame

/-- The radially weighted period integrand has the same denominator as the unweighted read. -/
public theorem value_eq_quotient (input : WeightedInput) (regular : input.gradient.dot input.transversal ≠ 0)
    (frame : Vector3.determinant input.first input.second input.transversal ≠ 0) :
    input.value = input.numerator / input.denominator := by
  rw [input.value_eq, input.period_eq_quotient regular frame]
  unfold numerator
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The coefficient input consists of the two scalar inputs and seven groups of three coordinates. -/
private def environment (input : WeightedInput) : Fin 23 → Rational :=
  Fin.cases input.scale (Fin.cases input.time (fun index : Fin (7 * 3) =>
    spatialCoordinate (input.vector (divNat index)) (modNat index)))

end WeightedInput

/-- A polynomial taking all original geometric inputs as variables. -/
private abbrev Expression := Sparse Rational 23

/-- Select one three-coordinate block of scalar variables from the original input order. -/
private def variableVector (t r s : Fin 23) : Vector3 Expression := ⟨Sparse.atom t, Sparse.atom r, Sparse.atom s⟩

/-- The ambient gradient takes the first original vector variables. -/
private def gradient : Vector3 Expression := variableVector 2 3 4

/-- The transversal takes the next original vector variables. -/
private def transversal : Vector3 Expression := variableVector 5 6 7

/-- The first fixed-clock direction takes the next original vector variables. -/
private def firstDirection : Vector3 Expression := variableVector 8 9 10

/-- The second fixed-clock direction takes the next original vector variables. -/
private def secondDirection : Vector3 Expression := variableVector 11 12 13

/-- The original Hessian uses the remaining nine variables in row order. -/
private def hessian : Matrix3 Expression :=
  ⟨Sparse.atom 14, Sparse.atom 15, Sparse.atom 16, Sparse.atom 17, Sparse.atom 18, Sparse.atom 19,
    Sparse.atom 20, Sparse.atom 21, Sparse.atom 22⟩

/-- The polynomial contraction of two three-coordinate vectors. -/
private def dotExpression (left right : Vector3 Expression) : Expression :=
  ((left.t.mul right.t).add (left.r.mul right.r)).add (left.s.mul right.s)

/-- The squared value of an original polynomial factor. -/
private def squareExpression (polynomial : Expression) : Expression := polynomial.mul polynomial

/-- The determinant takes the original first, second and transversal vectors in row order. -/
private def frameExpression (a b c : Vector3 Expression) : Expression :=
  let first := a.t.mul ((b.r.mul c.s).sub (b.s.mul c.r))
  let second := a.r.mul ((b.t.mul c.s).sub (b.s.mul c.t))
  let third := a.s.mul ((b.t.mul c.r).sub (b.r.mul c.t))
  (first.sub second).add third

/-- Each of the four analytic factors has a separate compact coefficient table. -/
private def factors : Fin 6 → Expression :=
  Fin.cases (Sparse.atom 0) (Fin.cases (Sparse.atom 1)
    (Fin.cases (PolynomialJet.cofactorExpression gradient hessian) (Fin.cases (dotExpression gradient gradient)
      (Fin.cases (squareExpression (dotExpression gradient transversal))
        (Fin.cases (squareExpression (frameExpression firstDirection secondDirection transversal)) Fin.elim0)))))

/-- Read each coordinate of a polynomial vector at the same original environment. -/
private def readVector (vector : Vector3 Expression) (values : Fin 23 → Rational) : Vector3 Rational :=
  ⟨vector.t.eval values, vector.r.eval values, vector.s.eval values⟩

/-- Contraction of original polynomial vectors evaluates to their displayed dot product. -/
private theorem dotExpression_eval (left right : Vector3 Expression) (values : Fin 23 → Rational) :
    (dotExpression left right).eval values = (readVector left values).dot (readVector right values) := by
  simp only [-eq_self, -iff_self, dotExpression, readVector, Vector3.dot, Sparse.eval_add, Sparse.eval_mul]
  rfl

/-- The original polynomial square evaluates to a rational square. -/
private theorem squareExpression_eval (polynomial : Expression) (values : Fin 23 → Rational) :
    (squareExpression polynomial).eval values = (polynomial.eval values) ^ 2 := by
  rw [squareExpression, Sparse.eval_mul, pow_two]

/-- The original polynomial frame evaluates to the determinant of its three actual rows. -/
private theorem frameExpression_eval (a b c : Vector3 Expression) (values : Fin 23 → Rational) :
    (frameExpression a b c).eval values =
      Vector3.determinant (readVector a values) (readVector b values) (readVector c values) := by
  simp only [-eq_self, -iff_self, frameExpression, readVector, Vector3.determinant, Sparse.eval_add, Sparse.eval_sub,
    Sparse.eval_mul]
  rfl

/-- A polynomial atom vector reads the corresponding three input slots. -/
private theorem readVariableVector (t r s : Fin 23) (values : Fin 23 → Rational) :
    readVector (variableVector t r s) values = ⟨values t, values r, values s⟩ := by
  simp only [-eq_self, -iff_self, variableVector, readVector, Sparse.eval_atom]
  rfl

/-- The gradient variable block reads the original gradient. -/
private theorem readGradient (input : WeightedInput) : readVector gradient input.environment = input.gradient := by
  rw [gradient, readVariableVector]
  rfl

/-- The transversal variable block reads the original transversal. -/
private theorem readTransversal (input : WeightedInput) :
    readVector transversal input.environment = input.transversal := by
  rw [transversal, readVariableVector]
  rfl

/-- The first tangent variable block reads the original first tangent. -/
private theorem readFirst (input : WeightedInput) :
    readVector firstDirection input.environment = input.first := by
  rw [firstDirection, readVariableVector]
  rfl

/-- The second tangent variable block reads the original second tangent. -/
private theorem readSecond (input : WeightedInput) :
    readVector secondDirection input.environment = input.second := by
  rw [secondDirection, readVariableVector]
  rfl

/-- Read the two actual scalar inputs and each of the four original geometric factors. -/
private def factorValues (input : WeightedInput) : Fin 6 → Rational :=
  Fin.cases input.scale (Fin.cases input.time
    (Fin.cases (Graph.pairing input.hessian.adjugate input.gradient input.gradient)
      (Fin.cases input.gradient.quadrance (Fin.cases ((input.gradient.dot input.transversal) ^ 2)
        (Fin.cases ((Vector3.determinant input.first input.second input.transversal) ^ 2) Fin.elim0)))))

/-- The separate coefficient tables read the actual original factors in the same order. -/
private theorem factors_eval (input : WeightedInput) (index : Fin 6) :
    (factors index).eval input.environment = factorValues input index := by
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by
    decide +kernel
  rcases cases index with equal | equal | equal | equal | equal | equal <;> cases equal
  · exact Sparse.eval_atom _ _
  · exact Sparse.eval_atom _ _
  · change (PolynomialJet.cofactorExpression gradient hessian).eval input.environment =
      Graph.pairing input.hessian.adjugate input.gradient input.gradient
    rw [PolynomialJet.cofactorExpression_eval]
    change Graph.pairing (⟨(Sparse.atom 14).eval input.environment, (Sparse.atom 15).eval input.environment,
      (Sparse.atom 16).eval input.environment, (Sparse.atom 17).eval input.environment,
      (Sparse.atom 18).eval input.environment, (Sparse.atom 19).eval input.environment,
      (Sparse.atom 20).eval input.environment, (Sparse.atom 21).eval input.environment,
      (Sparse.atom 22).eval input.environment⟩ : Matrix3 Rational).adjugate
      (readVector gradient input.environment) (readVector gradient input.environment) = _
    rw [readGradient]
    simp only [-eq_self, -iff_self, Sparse.eval_atom]
    rfl
  · change (dotExpression gradient gradient).eval input.environment = input.gradient.quadrance
    rw [dotExpression_eval, readGradient]
    rfl
  · change (squareExpression (dotExpression gradient transversal)).eval input.environment =
      (input.gradient.dot input.transversal) ^ 2
    rw [squareExpression_eval, dotExpression_eval, readGradient, readTransversal]
  · change (squareExpression (frameExpression firstDirection secondDirection transversal)).eval input.environment =
      (Vector3.determinant input.first input.second input.transversal) ^ 2
    rw [squareExpression_eval, frameExpression_eval, readFirst, readSecond, readTransversal]

/-- The factored denominator polynomial uses already computed quadrance, pivot and frame factors. -/
private def denominatorExpression (time quadrance pivot frame : Sparse Rational 6) : Sparse Rational 6 :=
  let reverse := (Sparse.constant 1).sub time
  quadrance.mul ((pivot.mul (reverse.mul reverse)).add ((frame.mul quadrance).mul (time.mul time)))

/-- Evaluating the factored denominator requires the original four scalar factor readings. -/
private theorem denominatorExpression_eval (time quadrance pivot frame : Sparse Rational 6)
    (values : Fin 6 → Rational) :
    (denominatorExpression time quadrance pivot frame).eval values =
      quadrance.eval values * (pivot.eval values * (1 - time.eval values) ^ 2 +
        frame.eval values * quadrance.eval values * time.eval values ^ 2) := by
  simp only [-eq_self, -iff_self, denominatorExpression, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_sub,
    Sparse.eval_constant, pow_two]
  rfl

/-- The final rational expression combines the retained factors and the two actual scalar inputs. -/
private def kernel : RationalFunction 6 :=
  let scale : Sparse Rational 6 := Sparse.atom 0
  let time : Sparse Rational 6 := Sparse.atom 1
  let cofactor : Sparse Rational 6 := Sparse.atom 2
  let quadrance : Sparse Rational 6 := Sparse.atom 3
  let pivot : Sparse Rational 6 := Sparse.atom 4
  let frame : Sparse Rational 6 := Sparse.atom 5
  ⟨(scale.mul cofactor).mul frame, denominatorExpression time quadrance pivot frame⟩

/-- The factored kernel keeps the original cleared denominator exactly. -/
private theorem kernel_denominator (input : WeightedInput) :
    kernel.denominator.eval (factorValues input) = input.denominator := by
  change (denominatorExpression (Sparse.atom 1) (Sparse.atom 3) (Sparse.atom 4) (Sparse.atom 5)).eval
    (factorValues input) = input.denominator
  rw [input.denominator_eq, periodDenominator_def, denominatorExpression_eval]
  simp only [-eq_self, -iff_self, Sparse.eval_atom]
  rfl

/-- Reading the compact quotient returns the actual original signed weighted value. -/
private theorem kernel_eval (input : WeightedInput) (regular : input.gradient.dot input.transversal ≠ 0)
    (frame : Vector3.determinant input.first input.second input.transversal ≠ 0) :
    kernel.eval (factorValues input) = input.value := by
  rw [RationalFunction.eval, kernel_denominator, input.value_eq_quotient regular frame]
  simp only [-eq_self, -iff_self, kernel, Sparse.eval_mul, Sparse.eval_atom]
  unfold WeightedInput.numerator WeightedInput.unweightedNumerator
  change input.scale * Graph.pairing input.hessian.adjugate input.gradient input.gradient *
    (Vector3.determinant input.first input.second input.transversal) ^ 2 / _ = _
  rw [Fraction.Field.mul_assoc]

namespace WeightedInput

/-- One squared coordinate radius bounds the scalar and vector inputs of the weighted density. -/
public structure Within (input : WeightedInput) (radius : Rational) : Prop where
  /-- The original radial weight satisfies the common bound. -/
  scale : input.scale ^ 2 ≤ radius
  /-- The original auxiliary input satisfies the common bound. -/
  time : input.time ^ 2 ≤ radius
  /-- Each actual vector coordinate satisfies the common bound. -/
  coordinate : ∀ group axis, spatialCoordinate (input.vector group) axis ^ 2 ≤ radius

/-- The squared movements of the two weighted density inputs use a common bound. -/
public structure Gap (first last : WeightedInput) (distance : Rational) : Prop where
  /-- The original radial weights satisfy the common movement bound. -/
  scale : (first.scale - last.scale) ^ 2 ≤ distance
  /-- The original auxiliary times satisfy the common movement bound. -/
  time : (first.time - last.time) ^ 2 ≤ distance
  /-- Each actual vector coordinate satisfies the common movement bound. -/
  coordinate : ∀ group axis, (spatialCoordinate (first.vector group) axis -
    spatialCoordinate (last.vector group) axis) ^ 2 ≤ distance

/-- The rectangular coordinate bound covers every flattened original polynomial input. -/
private theorem Within.environment {input : WeightedInput} {radius : Rational}
    (bounded : input.Within radius) (index : Fin 23) :
    input.environment index ^ 2 ≤ radius := by
  refine Fin.cases ?_ (fun tail => ?_) index
  · exact bounded.scale
  refine Fin.cases ?_ (fun coordinate => ?_) tail
  · exact bounded.time
  exact bounded.coordinate (divNat (leftSize := 7) (rightSize := 3) coordinate)
    (modNat (leftSize := 7) (rightSize := 3) coordinate)

/-- The rectangular movement bound covers every flattened original polynomial input. -/
private theorem Gap.environment {first last : WeightedInput} {distance : Rational}
    (paid : Gap first last distance) (index : Fin 23) :
    (first.environment index - last.environment index) ^ 2 ≤ distance := by
  refine Fin.cases ?_ (fun tail => ?_) index
  · exact paid.scale
  refine Fin.cases ?_ (fun coordinate => ?_) tail
  · exact paid.time
  exact paid.coordinate (divNat (leftSize := 7) (rightSize := 3) coordinate)
    (modNat (leftSize := 7) (rightSize := 3) coordinate)

end WeightedInput

set_option genInjectivity false in
/-- A retained variation rate for the actual weighted period under a common squared denominator floor. -/
public structure WeightedVariation (radius floor : Rational) where
  /-- The squared difference factor for the actual original inputs. -/
  rate : Rational
  /-- The retained factor has nonnegative sign. -/
  rate_nonnegative : 0 ≤ rate
  /-- The already computed numerator Horner bound on the same original factored box. -/
  numeratorSq : Rational
  /-- The retained numerator bound has nonnegative sign. -/
  numeratorSq_nonnegative : 0 ≤ numeratorSq
  /-- The same numerator cache pays the original signed density's squared magnitude. -/
  valueSq_le : ∀ (input : WeightedInput), input.Within radius →
    input.gradient.dot input.transversal ≠ 0 →
    Vector3.determinant input.first input.second input.transversal ≠ 0 →
    floor ≤ input.denominator ^ 2 → input.value ^ 2 ≤ numeratorSq / floor
  /-- The original samples satisfy the weighted density difference bound. -/
  paid : ∀ (first last : WeightedInput) (distance : Rational), 0 ≤ distance →
    first.Within radius → last.Within radius → first.Gap last distance →
    first.gradient.dot first.transversal ≠ 0 → last.gradient.dot last.transversal ≠ 0 →
    Vector3.determinant first.first first.second first.transversal ≠ 0 →
    Vector3.determinant last.first last.second last.transversal ≠ 0 →
    floor ≤ first.denominator ^ 2 → floor ≤ last.denominator ^ 2 →
    (first.value - last.value) ^ 2 ≤ rate * distance

/-- Compute the same uniform rate from the retained factored coefficient tables. -/
public def weightedVariation (radius floor : Rational) (radiusNonnegative : 0 ≤ radius)
    (floorPositive : 0 < floor) : WeightedVariation radius floor := by
  let models := vectorOfFn fun index => Sparse.Bounds.bounds (factors index) radius
  let values := fun index => (models.get index).value
  let slopes := fun index => (models.get index).slope
  let factorRadius := maximum values
  let factorRate := maximum slopes
  let numerator := Sparse.Bounds.bounds kernel.numerator factorRadius
  let denominator := Sparse.Bounds.bounds kernel.denominator factorRadius
  let rate := Quotient.differenceBound numerator denominator floor
  have modelEq (index : Fin 6) : models.get index = Sparse.Bounds.bounds (factors index) radius := by
    unfold models
    rw [vectorOfFn_apply]
  have valueNonnegative : 0 ≤ factorRadius := maximum_nonnegative values
  have slopeNonnegative : 0 ≤ factorRate := maximum_nonnegative slopes
  have num := Sparse.Bounds.nonnegative kernel.numerator factorRadius valueNonnegative
  have quotientNonnegative : 0 ≤ rate := by
    have den := Sparse.Bounds.nonnegative kernel.denominator factorRadius valueNonnegative
    exact Quotient.differenceBound_nonnegative numerator denominator floor floorPositive num.1 num.2 den.1 den.2
  have bounded (input : WeightedInput) (within : input.Within radius) (index : Fin 6) :
      factorValues input index ^ 2 ≤ factorRadius := by
    have actual := Sparse.Bounds.value_sq_le (factors index) radius radiusNonnegative
      input.environment within.environment
    rw [factors_eval, ← modelEq index] at actual
    exact actual.trans (le_maximum values index)
  refine ⟨rate * factorRate, Arithmetic.mul_nonneg_direct quotientNonnegative slopeNonnegative,
    numerator.value, num.1, ?_, ?_⟩
  · intro input within regular frame lower
    let environment := factorValues input
    let numeratorAt := kernel.numerator.eval environment
    let denominatorAt := kernel.denominator.eval environment
    have paid : floor ≤ denominatorAt ^ 2 := by
      unfold denominatorAt environment
      rw [kernel_denominator]
      exact lower
    have upper := Sparse.Bounds.value_sq_le kernel.numerator factorRadius valueNonnegative environment
      (bounded input within)
    have quotient :
        (numeratorAt / denominatorAt) ^ 2 = numeratorAt ^ 2 / denominatorAt ^ 2 := by
      simp only [-eq_self, -iff_self, pow_two, Purelib.Data.Rat.Fraction.Field.div_mul_div_direct]
      rfl
    rw [← kernel_eval input regular frame]
    change (numeratorAt / denominatorAt) ^ 2 ≤ numerator.value / floor
    rw [quotient]
    exact (Field.divide_mono upper (floorPositive.trans_le paid)).trans
      (Field.div_le_div_of_nonneg_left_direct num.1 floorPositive paid)
  intro first last distance distanceNonnegative firstWithin lastWithin gap
    firstRegular lastRegular firstFrame lastFrame firstFloor lastFloor
  have difference (index : Fin 6) :
      (factorValues first index - factorValues last index) ^ 2 ≤ factorRate * distance := by
    have actual := Sparse.Bounds.difference_sq_le (factors index) radius distance radiusNonnegative
      distanceNonnegative first.environment last.environment firstWithin.environment lastWithin.environment
      gap.environment
    rw [factors_eval, factors_eval, ← modelEq index] at actual
    exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (le_maximum slopes index) distanceNonnegative)
  have firstPaid : floor ≤ kernel.denominator.eval (factorValues first) ^ 2 :=
    (congrArg (fun value : Rational => value ^ 2) (kernel_denominator first)).symm ▸ firstFloor
  have lastPaid : floor ≤ kernel.denominator.eval (factorValues last) ^ 2 :=
    (congrArg (fun value : Rational => value ^ 2) (kernel_denominator last)).symm ▸ lastFloor
  have actual := kernel.difference_sq_le factorRadius (factorRate * distance) valueNonnegative
    (Arithmetic.mul_nonneg_direct slopeNonnegative distanceNonnegative) numerator denominator rfl rfl
    floor floorPositive (factorValues first) (factorValues last) firstPaid lastPaid
    (bounded first firstWithin) (bounded last lastWithin) difference
  rw [kernel_eval first firstRegular firstFrame, kernel_eval last lastRegular lastFrame] at actual
  exact actual.trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.Transversal
