module

public import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Metric.Field.Admission
public import Purelib.Geometry.Rational.Box.Polynomial.Clearance
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Rational.Box.Subdivision.Coordinate
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.Tactic.Ring

/-! # Bounded box-subdivision admission checks for rational plane metrics -/

namespace Purelib.Geometry.Plane.Metric.Field.Admission

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Polynomial
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Multivariate
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The closed coordinate box viewed directly as a plane domain. -/
public abbrev BoxDomain (box : Box) (point : Point Rational) : Prop :=
  box.Contains ⟨point.x, point.y⟩

set_option genInjectivity false in
/-- Five original scalar readings whose positivity certifies the metric. -/
public inductive Obligation where
  /-- The original first coefficient's squared denominator. -/
  | xxDenominator
  /-- The original mixed coefficient's squared denominator. -/
  | xyDenominator
  /-- The original second coefficient's squared denominator. -/
  | yyDenominator
  /-- The original first diagonal coefficient. -/
  | first
  /-- The original metric determinant. -/
  | determinant

/-- Represent the square of the given unreduced denominator as a polynomial. -/
public def denominatorSquare (input : RationalFunction 2) : RationalFunction 2 :=
  RationalFunction.ofPolynomial (Sparse.mul input.denominator input.denominator)

/-- The actual denominator-square predicate is everywhere defined. -/
public theorem denominatorSquare_defined (input : RationalFunction 2) (point : Point Rational) :
    (denominatorSquare input).Defined (environment point) :=
  RationalFunction.defined_ofPolynomial (environment point) _

/-- The actual denominator-square predicate has total polynomial evaluation. -/
public theorem denominatorSquare_eval (input : RationalFunction 2) (point : Point Rational) :
    (denominatorSquare input).eval (environment point) = input.denominator.eval (environment point) ^ 2 := by
  unfold denominatorSquare
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_mul]
  exact (pow_two _).symm

/-- Each obligation selects its literal expression from the original metric. -/
@[expose] public def Obligation.expression (metric : Field) : Obligation → RationalFunction 2
  | .xxDenominator => denominatorSquare metric.xx
  | .xyDenominator => denominatorSquare metric.xy
  | .yyDenominator => denominatorSquare metric.yy
  | .first => metric.xx
  | .determinant => metric.determinant

/-- The exact original domain or positivity failure witnessed by a given metric obligation. -/
public abbrev Obligation.Failure (metric : Field) (point : Point Rational) : Obligation → Prop
  | .xxDenominator => metric.xx.denominator.eval (environment point) = 0
  | .xyDenominator => metric.xy.denominator.eval (environment point) = 0
  | .yyDenominator => metric.yy.denominator.eval (environment point) = 0
  | .first => (metric.formAt point).matrix.a ≤ 0
  | .determinant => (metric.formAt point).determinant ≤ 0

/-- The original quotient's actual squared secant budget from its local denominator clearance. -/
public def quotientVariation (input : RationalFunction 2) (box : Box)
    (sample : Clearance.Sample input.denominator box) : Rational :=
  let numerator := Sparse.Bounds.bounds input.numerator box.coordinateSqBound
  if input.denominator.terms = (Sparse.constant (1 : Rational)).terms then
    numerator.slope * box.diagonalSq
  else Quotient.differenceBound numerator sample.horner sample.squaredFloor * box.diagonalSq

set_option genInjectivity false in
/-- A leaf's unresolved test retains the original quotient and its actual failed margin.

The denominator check retains its original sample and failed clearance.
With denominator clearance the quotient retains its signed anchor value and
squared variation, including the particular strict comparison that failed.
-/
public inductive Margin (input : RationalFunction 2) (box : Box) where
  /-- A zero value in the actual pulled denominator prevented a quotient test. -/
  | denominatorZero (sample : Clearance.Sample input.denominator box) (zero : sample.value = 0)
  /-- The pulled denominator's original allowance exceeds its nonzero sample margin. -/
  | denominatorVariation (sample : Clearance.Sample input.denominator box) (nonzero : sample.value ≠ 0)
      (unpaid : sample.value ^ 2 / 4 < sample.variation)
  /-- The original value and variation fail to certify strict positivity throughout the box. -/
  | quotient (sample : Clearance.Sample input.denominator box) (clearance : Clearance.Certified sample)
      (value variation : Rational)
      (value_eq : value = input.eval (environment ⟨box.anchor.re, box.anchor.im⟩))
      (variation_eq : variation = quotientVariation input box sample)
      (unpaid : value ≤ 0 ∨ value ^ 2 / 4 < variation)

set_option genInjectivity false in
/-- A failed check retains its exact parameter box and its original metric expression. -/
public structure Unresolved (pullback : Obligation → RationalFunction 2) where
  /-- The original metric obligation that remained unresolved. -/
  obligation : Obligation
  /-- The parameter box on which the check remained unresolved. -/
  box : Box
  /-- The actual failed margin retained on that box. -/
  margin : Margin (pullback obligation) box

set_option genInjectivity false in
/-- A physical point witnessing failure of metric domain or positive definiteness. -/
public structure Violation (domain : Point Rational → Prop) (metric : Field) where
  /-- The physical point where the original metric is excluded. -/
  point : Point Rational
  /-- The original domain contains the physical point. -/
  inside : domain point
  /-- The original metric requirement that failed at the physical point. -/
  obligation : Obligation
  /-- The point violates the particular original requirement. -/
  failure : obligation.Failure metric point

/-- The particular original failure rules out admission at the same domain point. -/
public theorem Violation.excluded {domain : Point Rational → Prop} {metric : Field}
    (witness : Violation domain metric) : ¬ metric.Admitted witness.point := by
  rcases witness with ⟨point, _, obligation, failure⟩
  intro admitted
  cases obligation with
  | xxDenominator => exact admitted.1.1 failure
  | xyDenominator => exact admitted.1.2.1 failure
  | yyDenominator => exact admitted.1.2.2 failure
  | first => exact lt_irrefl _ (admitted.2.1.trans_le failure)
  | determinant => exact lt_irrefl _ (admitted.2.2.trans_le failure)

/-- A local rational quotient has a positive numerical lower bound on its actual box. -/
public abbrev QuotientFloor (input : RationalFunction 2) (box : Box) :=
  {floor : Rational // 0 < floor ∧
    ∀ tag, box.Contains tag → floor ≤ input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))}

set_option genInjectivity false in
/-- A whole-box floor or the retained unresolved leaf checks for that same quotient. -/
public inductive FloorSearch (input : RationalFunction 2) (box : Box) where
  /-- The original quotient has a certified floor. -/
  | certified (bound : QuotientFloor input box)
  /-- The finite partition retained its unresolved boxes and their original margins. -/
  | unresolved (issues : List ((cell : Box) × Margin input cell))

/-- The quotient's original denominator clearance pays each local squared secant. -/
private theorem quotientVariation_le {input : RationalFunction 2} {box : Box}
    {sample : Clearance.Sample input.denominator box} (paid : Clearance.Certified sample)
    (tag : Canonical) (inside : box.Contains tag) :
    (input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) -
      input.eval (environment (⟨box.anchor.re, box.anchor.im⟩ : Point Rational))) ^ 2 ≤
      quotientVariation input box sample := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let anchor : Point Rational := ⟨box.anchor.re, box.anchor.im⟩
  have first := point.environment_sq_le_coordinateSqBound box inside
  have last := anchor.environment_sq_le_coordinateSqBound box box.contains_anchor
  have displacement (axis : Fin 2) : (point.environment axis - anchor.environment axis) ^ 2 ≤ box.diagonalSq :=
    (point.environment_sub_sq_le_normSq anchor axis).trans (box.normSq_sub_anchor_le inside)
  by_cases unit : input.denominator.terms = (Sparse.constant (1 : Rational)).terms
  · have denominator : input.denominator = Sparse.constant 1 :=
      Sparse.ext (fun index => congrArg (Terms.coefficient index) unit)
    have polynomial := RationalFunction.ofPolynomial_eq input denominator
    rw [quotientVariation, ite_eq_left unit]
    change (input.eval point.environment - input.eval anchor.environment) ^ 2 ≤ _
    rw [← polynomial, RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial]
    exact Sparse.Bounds.difference_sq_le input.numerator box.coordinateSqBound box.diagonalSq
      box.coordinateSqBound_nonneg box.diagonalSq_nonneg point.environment anchor.environment first last displacement
  · rw [quotientVariation, ite_eq_right unit]
    exact input.difference_sq_le box.coordinateSqBound box.diagonalSq
      box.coordinateSqBound_nonneg box.diagonalSq_nonneg
      (Sparse.Bounds.bounds input.numerator box.coordinateSqBound) sample.horner rfl sample.horner_eq
      sample.squaredFloor paid.squaredFloor_pos point.environment anchor.environment
      (paid.squaredFloor_le point inside) (paid.squaredFloor_le anchor box.contains_anchor) first last displacement

/-- A positive sample and a quarter-square secant bound give half the sample as a genuine floor. -/
private theorem half_le_of_secant {near anchor : Rational} (positive : 0 < anchor)
    (paid : (near - anchor) ^ 2 ≤ anchor ^ 2 / 4) : anchor / 2 ≤ near := by
  have radius : 0 ≤ anchor / 2 := Fraction.Order.Field.div_nonneg_direct positive.le (by decide +kernel)
  have square : anchor ^ 2 / 4 = (anchor / 2) ^ 2 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      show (4 : Rational)⁻¹ = (2 : Rational)⁻¹ * (2 : Rational)⁻¹ by decide +kernel]
    ring1
  have signed := Bounds.Square.signed_bounds_of_sq_le_sq radius (paid.trans_eq square)
  calc
    anchor / 2 = anchor + -(anchor / 2) := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = anchor * (1 - (2 : Rational)⁻¹) :=
          congrArg (anchor * ·) (by decide +kernel)
        _ = _ := by ring1
    _ ≤ anchor + (near - anchor) := Arithmetic.add_le_add_direct (Basic.le_refl _) signed.1
    _ = near := by ring1

/-- Try the original quotient's two actual box tests at the original anchor. -/
private def checkFloor (input : RationalFunction 2) (box : Box) : FloorSearch input box := by
  match Clearance.prepare input.denominator box with
  | ⟨sample, .zero zero⟩ => exact .unresolved [⟨box, .denominatorZero sample zero⟩]
  | ⟨sample, .inconclusive nonzero unpaid⟩ =>
    exact .unresolved [⟨box, .denominatorVariation sample nonzero unpaid⟩]
  | ⟨sample, .certified paid⟩ =>
    let value := input.eval (environment (⟨box.anchor.re, box.anchor.im⟩ : Point Rational))
    let variation := quotientVariation input box sample
    if positive : 0 < value then
      if constant : variation = 0 then
        refine .certified ⟨value, positive, ?_⟩
        intro tag inside
        let near := input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
        have small : (near - value) ^ 2 ≤ 0 := (quotientVariation_le paid tag inside).trans_eq constant
        have square := Basic.le_antisymm _ _ small (Arithmetic.sq_nonneg_direct _)
        have zero := (Arithmetic.sq_eq_zero_direct _).mp square
        exact (show value = near from
          (show value = 0 + value by ring1).trans ((congrArg (· + value) zero.symm).trans (by ring1))).le
      else if margin : variation ≤ value ^ 2 / 4 then
        exact .certified ⟨value / 2, Fraction.Order.Field.div_pos_direct positive (by decide +kernel),
          fun tag inside => half_le_of_secant positive ((quotientVariation_le paid tag inside).trans margin)⟩
      else
        exact .unresolved [⟨box, .quotient sample paid value variation rfl rfl
          (.inr (Arithmetic.lt_of_not_ge_direct margin))⟩]
    else
      exact .unresolved [⟨box, .quotient sample paid value variation rfl rfl
        (.inl (Arithmetic.le_of_not_gt_direct positive))⟩]

/-- Combine both actual child outcomes using the original coordinate cut's point locator. -/
private def mergeFloors {input : RationalFunction 2} {box : Box} (cut : Box.CoordinateCut box)
    (first : FloorSearch input (cut.child 0)) (last : FloorSearch input (cut.child 1)) :
    FloorSearch input box := by
  match first, last with
  | .certified left, .certified right =>
    apply FloorSearch.certified
    refine ⟨min left.val right.val, Basic.lt_min left.property.1 right.property.1, ?_⟩
    intro tag inside
    let selected := cut.locate tag inside
    let outputs : (index : Fin 2) → (cut.child index).Contains tag →
        min left.val right.val ≤ input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) :=
      Fin.cases (fun contains => (Basic.min_le_left _ _).trans (left.property.2 tag contains))
        (fun index contains => by
          have one : index.succ = (1 : Fin 2) :=
            Fin.ext (congrArg Nat.succ (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt)))
          rewrite [one] at contains
          exact (Basic.min_le_right _ _).trans (right.property.2 tag contains))
    exact outputs selected.val selected.property
  | .certified _, .unresolved issues => exact .unresolved issues
  | .unresolved issues, .certified _ => exact .unresolved issues
  | .unresolved firstIssues, .unresolved lastIssues => exact .unresolved (firstIssues ++ lastIssues)

/-- Check the original box and refine unresolved margins through the permitted cuts. -/
public def checkMesh (input : RationalFunction 2) {box : Box} : Mesh box → FloorSearch input box
  | .leaf _ => checkFloor input box
  | .vertical coordinate inside left right =>
    match checkFloor input box with
    | .certified floor => .certified floor
    | .unresolved _ => mergeFloors (.vertical coordinate inside) (checkMesh input left) (checkMesh input right)
  | .horizontal coordinate inside lower upper =>
    match checkFloor input box with
    | .certified floor => .certified floor
    | .unresolved _ => mergeFloors (.horizontal coordinate inside) (checkMesh input lower) (checkMesh input upper)

/-- Retain every unresolved box beside its exact original obligation. -/
public def FloorSearch.issues {pullback : Obligation → RationalFunction 2} {box : Box}
    (obligation : Obligation) : FloorSearch (pullback obligation) box → List (Unresolved pullback)
  | .certified _ => []
  | .unresolved pending => pending.map fun issue => ⟨obligation, issue.1, issue.2⟩

/-- Read the exact ordered unresolved checks of the original metric and permitted mesh. -/
public def Unresolved.scan (pullback : Obligation → RationalFunction 2) {box : Box} (mesh : Mesh box) :
    List (Unresolved pullback) :=
  let check (obligation : Obligation) := (checkMesh (pullback obligation) mesh).issues obligation
  check .xxDenominator ++ check .xyDenominator ++ check .yyDenominator ++ check .first ++ check .determinant

set_option genInjectivity false in
/-- The original bounded metric inspection and all its unresolved leaf obligations. -/
public structure Attempt (box : Box) (pullback : Obligation → RationalFunction 2) (depth : Nat) where
  /-- The original parameter mesh used for the metric tests. -/
  mesh : Mesh box
  /-- The retained mesh is the actual dyadic mesh at the proposed depth. -/
  mesh_eq : mesh = Mesh.uniform box depth
  /-- The unresolved original quotient checks in metric-obligation and leaf order. -/
  unresolved : List (Unresolved pullback)
  /-- The unresolved checks are precisely those of the same preparation. -/
  unresolved_eq : unresolved = Unresolved.scan pullback mesh

set_option genInjectivity false in
/-- A bounded metric inspection either certifies all the floors or retains its actual failure. -/
public inductive Check (domain : Point Rational → Prop) (box : Box)
    (pullback : Obligation → RationalFunction 2) (metric : Field) (depth : Nat) where
  /-- All original metric floors are certified on the whole domain. -/
  | certified (saved : metric.Admission domain)
  /-- A physical domain point proves failure of the original metric admission. -/
  | invalid (witness : Violation domain metric)
  /-- The proposed dyadic depth retains the unresolved original checks. -/
  | inconclusive (report : Attempt box pullback depth)

/-- Identify the actual excluded denominator or principal minor at the original physical point. -/
public def locateViolation {domain : Point Rational → Prop} {metric : Field} (point : Point Rational)
    (inside : domain point) (excluded : ¬ metric.Admitted point) : Violation domain metric :=
  if xx : Obligation.xxDenominator.Failure metric point then ⟨point, inside, .xxDenominator, xx⟩
  else if xy : Obligation.xyDenominator.Failure metric point then ⟨point, inside, .xyDenominator, xy⟩
  else if yy : Obligation.yyDenominator.Failure metric point then ⟨point, inside, .yyDenominator, yy⟩
  else if first : Obligation.first.Failure metric point then ⟨point, inside, .first, first⟩
  else ⟨point, inside, .determinant, Arithmetic.le_of_not_gt_direct (fun positive =>
    excluded ⟨⟨xx, xy, yy⟩, Arithmetic.lt_of_not_ge_direct first, positive⟩)⟩

/-- The first actual physical counterexample among the unresolved leaf anchors. -/
private def firstViolationOn {domain : Point Rational → Prop}
    {pullback : Obligation → RationalFunction 2} {metric : Field}
    (toPhysical : Canonical → Point Rational)
    (decideInside : ∀ point, Decidable (domain point)) :
    List (Unresolved pullback) → Option (Violation domain metric)
  | [] => none
  | issue :: rest =>
    let image := toPhysical issue.box.anchor
    letI := decideInside image
    if inside : domain image then
      if excluded : ¬ metric.Admitted image then some (locateViolation image inside excluded)
      else firstViolationOn toPhysical decideInside rest
    else firstViolationOn toPhysical decideInside rest

/-- Inspect a metric through a supplied parameter box, obligation expressions, and floor transport. -/
public def prepareOn {domain : Point Rational → Prop} (box : Box)
    (pullback : Obligation → RationalFunction 2) (metric : Field) (depth : Nat)
    (toPhysical : Canonical → Point Rational)
    (decideInside : ∀ point, Decidable (domain point))
    (ofFloors : QuotientFloor (pullback .xxDenominator) box →
      QuotientFloor (pullback .xyDenominator) box →
      QuotientFloor (pullback .yyDenominator) box →
      QuotientFloor (pullback .first) box →
      QuotientFloor (pullback .determinant) box →
      metric.Admission domain) :
    Check domain box pullback metric depth :=
  let mesh := Mesh.uniform box depth
  let check (obligation : Obligation) := checkMesh (pullback obligation) mesh
  let xx := check .xxDenominator
  let xy := check .xyDenominator
  let yy := check .yyDenominator
  let first := check .first
  let determinant := check .determinant
  match xx, xy, yy, first, determinant with
  | .certified xxFloor, .certified xyFloor, .certified yyFloor, .certified firstFloor,
      .certified determinantFloor =>
    .certified (ofFloors xxFloor xyFloor yyFloor firstFloor determinantFloor)
  | _, _, _, _, _ =>
    let issues := xx.issues .xxDenominator ++ xy.issues .xyDenominator ++ yy.issues .yyDenominator ++
      first.issues .first ++ determinant.issues .determinant
    match firstViolationOn toPhysical decideInside issues with
    | some witness => .invalid witness
    | none => .inconclusive ⟨mesh, rfl, issues, rfl⟩

/-- A bounded metric inspection directly on a closed coordinate box. -/
public abbrev BoxCheck (box : Box) (metric : Field) (depth : Nat) :=
  Check (BoxDomain box) box (Obligation.expression metric) metric depth

/-- A point of the coordinate box witnessing failure of metric admission. -/
public abbrev BoxViolation (box : Box) (metric : Field) :=
  Violation (BoxDomain box) metric

/-- A depth-exhausted metric inspection directly on a closed coordinate box. -/
public abbrev BoxAttempt (box : Box) (metric : Field) (depth : Nat) :=
  Attempt box (Obligation.expression metric) depth

/-- Adopt the five certified box floors directly for a coordinate box domain. -/
private def boxAdmissionOfFloors (box : Box) (metric : Field)
    (xx : QuotientFloor (Obligation.xxDenominator.expression metric) box)
    (xy : QuotientFloor (Obligation.xyDenominator.expression metric) box)
    (yy : QuotientFloor (Obligation.yyDenominator.expression metric) box)
    (first : QuotientFloor (Obligation.first.expression metric) box)
    (determinant : QuotientFloor (Obligation.determinant.expression metric) box) :
    metric.Admission (BoxDomain box) := by
  let direct (expr : RationalFunction 2) (bound : QuotientFloor expr box)
      {read : Point Rational → Rational}
      (same : ∀ point, BoxDomain box point → expr.eval (environment point) = read point) :
      FloorOn (BoxDomain box) read :=
    ⟨bound.val, bound.property.1, fun point inside =>
      (bound.property.2 ⟨point.x, point.y⟩ inside).trans_eq (same point inside)⟩
  let xxBound := direct (denominatorSquare metric.xx) xx (fun point _ => denominatorSquare_eval metric.xx point)
  let xyBound := direct (denominatorSquare metric.xy) xy (fun point _ => denominatorSquare_eval metric.xy point)
  let yyBound := direct (denominatorSquare metric.yy) yy (fun point _ => denominatorSquare_eval metric.yy point)
  have domain (point : Point Rational) (inside : BoxDomain box point) : metric.Defined point :=
    ⟨metric.xx.defined_of_square_lower _ _ xxBound.property.1 (xxBound.property.2 point inside),
      metric.xy.defined_of_square_lower _ _ xyBound.property.1 (xyBound.property.2 point inside),
      metric.yy.defined_of_square_lower _ _ yyBound.property.1 (yyBound.property.2 point inside)⟩
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  exact ⟨xxBound, xyBound, yyBound,
    direct metric.xx first (fun _ _ => rfl),
    direct metric.determinant determinant (fun point inside => connection.determinant_eval point (domain point inside))⟩

/-- Inspect the original selected metric directly on a closed coordinate box at the proposed finite depth. -/
public def prepareBox (box : Box) (metric : Field) (depth : Nat) : BoxCheck box metric depth :=
  prepareOn box (Obligation.expression metric) metric depth
    (fun anchor => ⟨anchor.re, anchor.im⟩)
    (fun point => by unfold BoxDomain Box.Contains; infer_instance)
    (boxAdmissionOfFloors box metric)

end Purelib.Geometry.Plane.Metric.Field.Admission
