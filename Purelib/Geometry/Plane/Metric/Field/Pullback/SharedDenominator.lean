module

public import Purelib.Geometry.Plane.Metric.Field.Pullback.Compatibility
import Purelib.Geometry.Plane.Point.RationalMap.Composition.SharedDenominator
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Exact metric compatibility using shared coefficient denominators -/

namespace Purelib.Geometry.Plane.Metric.Field.Pullback

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.RationalMap.Composition (withSharedDenominator
  withSharedDenominator_identity withSharedDenominator_read)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Rational coefficient expressions in the original two chart coordinates. -/
private abbrev Coefficient := RationalFunction 2

/-- Every coefficient denominator is the same actual polynomial as the first one. -/
private structure Shared (matrix : Matrix Coefficient) : Prop where
  /-- The upper off-diagonal denominator equals the first denominator. -/
  b : matrix.b.denominator = matrix.a.denominator
  /-- The lower off-diagonal denominator equals the first denominator. -/
  c : matrix.c.denominator = matrix.a.denominator
  /-- The final diagonal denominator equals the first denominator. -/
  d : matrix.d.denominator = matrix.a.denominator

/-- Canonical coefficient equality decides identity of the retained sparse tables. -/
private def polynomialEq (left right : Sparse Rational 2) : Decidable (left = right) :=
  if same : left.terms = right.terms then
    .isTrue (by cases left; cases right; cases same; rfl)
  else .isFalse (fun equal => same (congrArg Sparse.terms equal))

/-- Check the actual shared denominator invariant once at its four entries. -/
private def Shared.check (matrix : Matrix Coefficient) : Decidable (Shared matrix) :=
  match polynomialEq matrix.b.denominator matrix.a.denominator with
  | .isFalse differs => .isFalse (fun claim => differs claim.b)
  | .isTrue b =>
    match polynomialEq matrix.c.denominator matrix.a.denominator with
    | .isFalse differs => .isFalse (fun claim => differs claim.c)
    | .isTrue c =>
      match polynomialEq matrix.d.denominator matrix.a.denominator with
      | .isFalse differs => .isFalse (fun claim => differs claim.d)
      | .isTrue d => .isTrue ⟨b, c, d⟩

/-- Transposing the same matrix retains its exact common denominator. -/
private theorem Shared.transpose {matrix : Matrix Coefficient} (shared : Shared matrix) : Shared matrix.transpose :=
  ⟨shared.c, shared.b, shared.d⟩

/-- Multiply the original two-by-two numerator matrices with one common denominator product. -/
private def sharedProduct (left right : Matrix Coefficient) : Matrix Coefficient :=
  let coefficient := Matrix.mul (left.map RationalFunction.numerator) (right.map RationalFunction.numerator)
  let denominator := Sparse.mul left.a.denominator right.a.denominator
  ⟨⟨coefficient.a, denominator⟩, ⟨coefficient.b, denominator⟩,
    ⟨coefficient.c, denominator⟩, ⟨coefficient.d, denominator⟩⟩

/-- A compact product has the exact same retained denominator on all entries. -/
private theorem sharedProduct_shared (left right : Matrix Coefficient) : Shared (sharedProduct left right) :=
  ⟨rfl, rfl, rfl⟩

/-- The compact product retains the domains of its two original matrices. -/
private theorem sharedProduct_defined (left right : Matrix Coefficient) (env : Fin 2 → Rational)
    (leftDefined : Matrix.RationalFunctions.Defined left env)
    (rightDefined : Matrix.RationalFunctions.Defined right env) :
    Matrix.RationalFunctions.Defined (sharedProduct left right) env := by
  have product : (Sparse.mul left.a.denominator right.a.denominator).eval env ≠ 0 := by
    rw [Sparse.eval_mul]
    exact Field.mul_ne_zero_direct leftDefined.1 rightDefined.1
  exact ⟨product, product, product, product⟩

/-- The compact two-term dot product has the literal quotient cross-product identity. -/
private theorem dotIdentity (a b c d : Coefficient)
    (left right : Sparse Rational 2)
    (ha : a.denominator = left) (hb : b.denominator = left)
    (hc : c.denominator = right) (hd : d.denominator = right) :
    (⟨Sparse.add (Sparse.mul a.numerator c.numerator) (Sparse.mul b.numerator d.numerator),
      Sparse.mul left right⟩ : Coefficient).Identity
      (RationalFunction.add (RationalFunction.mul a c) (RationalFunction.mul b d)) := by
  apply congrArg Sparse.terms
  change (a.numerator * c.numerator + b.numerator * d.numerator) *
      ((a.denominator * c.denominator) * (b.denominator * d.denominator)) =
    ((a.numerator * c.numerator) * (b.denominator * d.denominator) +
      (b.numerator * d.numerator) * (a.denominator * c.denominator)) * (left * right)
  rw [ha, hb, hc, hd]
  ring1

/-- The original four coefficient cross-product identities of two expression matrices. -/
private structure SameEntries (left right : Matrix Coefficient) : Prop where
  /-- The original first diagonal entry. -/
  a : left.a.Identity right.a
  /-- The original upper off-diagonal entry. -/
  b : left.b.Identity right.b
  /-- The original lower off-diagonal entry. -/
  c : left.c.Identity right.c
  /-- The original final diagonal entry. -/
  d : left.d.Identity right.d

/-- The two-factor compact product has the exact four literal matrix identities. -/
private theorem sharedProduct_identity (left right : Matrix Coefficient) (l : Shared left) (r : Shared right) :
    SameEntries (sharedProduct left right) (Matrix.mul left right) :=
  ⟨dotIdentity _ _ _ _ _ _ rfl l.b rfl r.c,
    dotIdentity _ _ _ _ _ _ rfl l.b r.b r.d,
    dotIdentity _ _ _ _ _ _ l.c l.d rfl r.c,
    dotIdentity _ _ _ _ _ _ l.c l.d r.b r.d⟩

/-- Read the identical original four matrix entries. -/
private theorem SameEntries.refl (matrix : Matrix Coefficient) : SameEntries matrix matrix :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact relative entry identities preserve both original matrix products. -/
private theorem SameEntries.mul {left first right second : Matrix Coefficient}
    (l : SameEntries left first) (r : SameEntries right second) :
    SameEntries (Matrix.mul left right) (Matrix.mul first second) :=
  ⟨(l.a.mul r.a).add (l.b.mul r.c), (l.a.mul r.b).add (l.b.mul r.d),
    (l.c.mul r.a).add (l.d.mul r.c), (l.c.mul r.b).add (l.d.mul r.d)⟩

/-- A genuinely defined intermediate matrix permits exact cancellation in each entry. -/
private theorem SameEntries.trans {left middle right : Matrix Coefficient}
    (first : SameEntries left middle) (last : SameEntries middle right) (env : Fin 2 → Rational)
    (defined : Matrix.RationalFunctions.Defined middle env) : SameEntries left right :=
  ⟨first.a.trans_of_defined last.a env defined.1, first.b.trans_of_defined last.b env defined.2.1,
    first.c.trans_of_defined last.c env defined.2.2.1, first.d.trans_of_defined last.d env defined.2.2.2⟩

/-- The first bank alone contains the four actual original Jacobian entries. -/
private def firstJacobian (map : RationalMap) : Matrix Coefficient :=
  ⟨map.x.derivative 0, map.x.derivative 1, map.y.derivative 0, map.y.derivative 1⟩

/-- The compact first bank reads the same actual original Jacobian. -/
private theorem firstJacobian_eq (map : RationalMap) :
    firstJacobian map = (RationalMap.Expressions.ofMap map).jacobian := by
  let expressions := RationalMap.Expressions.ofMap map
  change firstJacobian map = expressions.jacobian
  rw [expressions.jacobian_eq]
  apply Matrix.ext
  · change map.x.derivative 0 = ((expressions.first.get 0).get 0)
    rw [expressions.first_eq, Point.environment_zero]
  · change map.x.derivative 1 = ((expressions.first.get 1).get 0)
    rw [expressions.first_eq, Point.environment_zero]
  · change map.y.derivative 0 = ((expressions.first.get 0).get 1)
    rw [expressions.first_eq, Point.environment_one]
  · change map.y.derivative 1 = ((expressions.first.get 1).get 1)
    rw [expressions.first_eq, Point.environment_one]

/-- All actual first coordinate derivatives use the same original square denominator. -/
private theorem firstJacobian_shared (map : RationalMap) (shared : map.x.denominator = map.y.denominator) :
    Shared (firstJacobian map) := by
  refine ⟨rfl,?_,?_⟩ <;> exact congrArg (fun d => Sparse.mul d d) shared.symm

/-- The original domain supplies the actual first-bank denominator guards. -/
private theorem firstJacobian_defined (map : RationalMap) (point : Point Rational) (defined : map.Defined point) :
    Matrix.RationalFunctions.Defined (firstJacobian map) (environment point) :=
  ⟨RationalFunction.defined_derivative _ _ _ defined.1, RationalFunction.defined_derivative _ _ _ defined.1,
    RationalFunction.defined_derivative _ _ _ defined.2, RationalFunction.defined_derivative _ _ _ defined.2⟩

/-- Prove any successful compact comparison against the literal original pullback.

The original native map and actual target metric domain are retained.
A positive result proves the identities of the literal original pullback,
whose full expression bank is used in the proof only. An unavailable
common coefficient denominator or failed compact comparison leaves the
original bounded check to the caller.
-/
@[noinline] private def compareOnSharedDenominator (source target : Field) (map : RationalMap)
    (shared : map.x.denominator = map.y.denominator) (point : Point Rational)
    (mapDefined : map.Defined point) (targetDefined : target.Defined (map.eval point)) :
    Option (PLift (CoefficientIdentities source (ofMap target (RationalMap.Expressions.ofMap map)).source)) := by
  let pair : RationalMap := ⟨target.xx, target.xy⟩
  let last : RationalMap := ⟨target.yy, target.yy⟩
  let firstCache := withSharedDenominator pair map shared
  let lastCache := withSharedDenominator last map shared
  let metric : Field := ⟨firstCache.x, firstCache.y, lastCache.x⟩
  let original := target.compose map
  let compact := metric.matrixExpressions
  let literal := original.matrixExpressions
  let jacobian := firstJacobian map
  let := Shared.check compact
  if common : Shared compact then
    let intermediate := sharedProduct compact jacobian
    let small := sharedProduct jacobian.transpose intermediate
    let pulled : Field := ⟨small.a, small.b, small.d⟩
    match compareCoefficients source pulled with
    | .inconclusive .. => exact none
    | .certified certified =>
      let env := environment point
      have first := withSharedDenominator_identity pair map shared point mapDefined
      have final := withSharedDenominator_identity last map shared point mapDefined
      have originalIdentity : SameEntries compact literal := ⟨first.1, first.2, first.2, final.1⟩
      have domainFirst := withSharedDenominator_read pair map shared point mapDefined
        ⟨targetDefined.1, targetDefined.2.1⟩
      have domainLast := withSharedDenominator_read last map shared point mapDefined
        ⟨targetDefined.2.2, targetDefined.2.2⟩
      have domain : Matrix.RationalFunctions.Defined compact env :=
        ⟨domainFirst.1.1, domainFirst.1.2, domainFirst.1.2, domainLast.1.1⟩
      have domainJac := firstJacobian_defined map point mapDefined
      have domainTrans := Matrix.RationalFunctions.defined_transpose env jacobian domainJac
      have shareJac := firstJacobian_shared map shared
      have inner := sharedProduct_identity compact jacobian common shareJac
      have middle := sharedProduct_identity jacobian.transpose intermediate shareJac.transpose
        (sharedProduct_shared compact jacobian)
      have middleDefined := Matrix.RationalFunctions.defined_mul env jacobian.transpose intermediate domainTrans
        (sharedProduct_defined compact jacobian env domain domainJac)
      have afterInner := middle.trans ((SameEntries.refl jacobian.transpose).mul inner) env middleDefined
      have literalInnerDefined := Matrix.RationalFunctions.defined_mul env compact jacobian domain domainJac
      have afterInnerDefined := Matrix.RationalFunctions.defined_mul env jacobian.transpose
        (Matrix.mul compact jacobian) domainTrans literalInnerDefined
      have afterAll := afterInner.trans
        ((SameEntries.refl jacobian.transpose).mul (originalIdentity.mul (SameEntries.refl jacobian)))
        env afterInnerDefined
      have finalDefined := sharedProduct_defined jacobian.transpose intermediate env domainTrans
        (sharedProduct_defined compact jacobian env domain domainJac)
      have certifiedOriginal : CoefficientIdentities source
          (⟨(Matrix.mul jacobian.transpose (Matrix.mul literal jacobian)).a,
            (Matrix.mul jacobian.transpose (Matrix.mul literal jacobian)).b,
            (Matrix.mul jacobian.transpose (Matrix.mul literal jacobian)).d⟩ : Field) :=
        ⟨certified.1.trans_of_defined afterAll.a env finalDefined.1,
          certified.2.1.trans_of_defined afterAll.b env finalDefined.2.1,
          certified.2.2.trans_of_defined afterAll.d env finalDefined.2.2.2⟩
      rw [show jacobian = (RationalMap.Expressions.ofMap map).jacobian from firstJacobian_eq map] at certifiedOriginal
      exact some ⟨certifiedOriginal⟩
  else exact none

/-- Try the actual metric compatibility identities using shared coefficient denominators.

The actual target and map domains are witnessed at the supplied point.
If the denominator sharing or compact comparison does not pay, the
original literal compatibility check remains available unchanged.
-/
@[noinline] public def compareShared (source target : Field) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (targetDefined : target.Defined (map.eval point)) :
    Option (PLift (CoefficientIdentities source (ofMap target (RationalMap.Expressions.ofMap map)).source)) :=
  match polynomialEq map.x.denominator map.y.denominator with
  | .isFalse _ => none
  | .isTrue shared => compareOnSharedDenominator source target map shared point mapDefined targetDefined

end Purelib.Geometry.Plane.Metric.Field.Pullback
