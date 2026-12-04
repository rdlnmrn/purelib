module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection
public import Purelib.Curves.Hyperelliptic.Preparation.Nodal
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Path
public import Purelib.Curves.Legendre.Degeneration
public import Purelib.Curves.Legendre.Paths
public import Purelib.Geometry.Rational.Affine
public import Purelib.Riemann.Periods.PeriodTheorem
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Bivariate.Resultant
import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Intrinsic finite hyperelliptic families and admissible parameter paths

Defines the Stage 0 intrinsic input owners for regular and simple-nodal
one-parameter hyperelliptic families, together with finite admissible parameter
paths and their total regular-preparation and Legendre specializations.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Family

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter (ConnectionBank)
open Purelib.Curves.Hyperelliptic.Preparation
open Purelib.Curves.Legendre
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Bivariate.Resultant (derivativeResultant derivativeResultant_eq)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Periods.PeriodTheorem (riemann_period_theorem)

set_option genInjectivity false in
/-- Intrinsic finite data for a regular one-parameter hyperelliptic family.

No root frames, clearances, subdivisions, braid words, period jets or
connection certificates are supplied by the caller; only the exact bivariate
coefficient table, fixed genus and degree parity, and exact regular parameter
region are given.
-/
structure RegularHyperellipticFamily where
  /-- The fixed genus of every regular fibre in the family. -/
  genus : Nat
  /-- Exact bivariate polynomial coefficients in `x` (outer) and parameter `t` (inner). -/
  coefficients : GaussianBivariate
  /-- Fixed odd (`2g + 1`) or even (`2g + 2`) outer degree shape. -/
  degreeShape :
    coefficients.coeffs.length - 1 = 2 * genus + 1 ∨
      coefficients.coeffs.length - 1 = 2 * genus + 2
  /-- The specified regular parameter region. -/
  region : Canonical → Prop
  /-- The leading coefficient in `x` does not vanish on the regular region. -/
  leading_nonzero :
    ∀ {parameter : Canonical}, region parameter →
      (coefficients.coeffs.headD 0).eval parameter ≠ 0
  /-- The derivative resultant does not vanish on the regular region. -/
  resultant_nonzero :
    ∀ {parameter : Canonical}, region parameter →
      (derivativeResultant coefficients (coefficients.coeffs.length - 1)).eval parameter ≠ 0

namespace RegularHyperellipticFamily

/-- The fixed outer degree of the family. -/
@[expose] def degree (family : RegularHyperellipticFamily) : Nat :=
  family.coefficients.coeffs.length - 1

/-- Every regular hyperelliptic family has positive outer degree. -/
theorem degree_positive (family : RegularHyperellipticFamily) : 0 < family.degree := by
  cases family.degreeShape with
  | inl odd => change 0 < family.coefficients.coeffs.length - 1; rw [odd]; exact Nat.zero_lt_succ _
  | inr even => change 0 < family.coefficients.coeffs.length - 1; rw [even]; exact Nat.zero_lt_succ _

/-- Every positive-genus regular hyperelliptic family has degree at least two. -/
theorem degree_ge_two_of_genus_pos (family : RegularHyperellipticFamily)
    (positive : 0 < family.genus) : 2 ≤ family.degree := by
  cases family.degreeShape with
  | inl odd => change 2 ≤ family.coefficients.coeffs.length - 1; omega0
  | inr even => change 2 ≤ family.coefficients.coeffs.length - 1; omega0

/-- Every even-degree regular hyperelliptic family has degree at least two. -/
theorem degree_ge_two_of_even (family : RegularHyperellipticFamily)
    (even : family.degree = 2 * family.genus + 2) : 2 ≤ family.degree := by
  omega0

/-- Construct the regular hyperelliptic curve at any parameter in the family's regular region. -/
def fibre (family : RegularHyperellipticFamily) (parameter : Canonical)
    (inside : family.region parameter) :
    {curve : HyperellipticCurve family.genus //
      curve.polynomial = atInner parameter family.coefficients} :=
  HyperellipticCurve.ofRegularSpecialization family.coefficients family.degreeShape parameter
    (family.leading_nonzero inside) (family.resultant_nonzero inside)

/-- Construct the full `2g × 2g` algebraic Gauss–Manin connection bank at any regular parameter. -/
def connectionBank (family : RegularHyperellipticFamily) (parameter : Canonical)
    (inside : family.region parameter) :=
  ConnectionBank.ofRegularSpecialization (genus := family.genus) family.coefficients
    family.degreeShape parameter (family.leading_nonzero inside) (family.resultant_nonzero inside)

/-- Construct the unconditional canonical period theorem result at any regular parameter. -/
def periodResult (family : RegularHyperellipticFamily) (parameter : Canonical)
    (inside : family.region parameter) :=
  riemann_period_theorem (family.fibre parameter inside).val

end RegularHyperellipticFamily

set_option genInjectivity false in
/-- Intrinsic finite data for a one-parameter simple-nodal hyperelliptic degeneration.

Retains only the exact bivariate coefficients, identified critical parameter
and affine node, exact simple-node factorization (order two with squarefree
cofactor) and nonzero transverse smoothing derivative.
-/
structure SimpleNodalHyperellipticFamily where
  /-- The fixed genus of nearby smooth fibres. -/
  genus : Nat
  /-- Exact bivariate polynomial coefficients in `x` (outer) and parameter `t` (inner). -/
  coefficients : GaussianBivariate
  /-- The critical parameter value of the nodal fibre. -/
  criticalParameter : Canonical
  /-- The affine spatial coordinate of the unique simple node. -/
  nodePoint : Canonical
  /-- Fixed odd (`2g + 1`) or even (`2g + 2`) outer degree shape. -/
  degreeShape :
    coefficients.coeffs.length - 1 = 2 * genus + 1 ∨
      coefficients.coeffs.length - 1 = 2 * genus + 2
  /-- The leading coefficient survives specialization at the critical parameter. -/
  leading_nonzero : (coefficients.coeffs.headD 0).eval criticalParameter ≠ 0
  /-- Exact order-two node with squarefree cofactor on the critical fibre. -/
  node : Nodal.Node (atInner criticalParameter coefficients) genus nodePoint
  /-- Nonzero transverse smoothing derivative at the node. -/
  transverse : Nodal.smoothingDerivative coefficients criticalParameter nodePoint ≠ 0

namespace SimpleNodalHyperellipticFamily

/-- The exact specialized polynomial on the critical fibre. -/
@[expose] def criticalPolynomial (family : SimpleNodalHyperellipticFamily) :
    CoefficientPolynomial :=
  atInner family.criticalParameter family.coefficients

/-- The critical fibre factors through `(x - nodePoint)^2` and its retained squarefree cofactor. -/
theorem critical_eval (family : SimpleNodalHyperellipticFamily) (point : Canonical) :
    family.criticalPolynomial.eval point =
      (point - family.nodePoint) ^ 2 * family.node.power.quotient.eval point :=
  family.node.eval point

/-- The retained cofactor does not vanish at the node. -/
theorem cofactor_nonzero (family : SimpleNodalHyperellipticFamily) :
    family.node.power.quotient.eval family.nodePoint ≠ 0 :=
  family.node.power.quotient_nonzero

end SimpleNodalHyperellipticFamily

set_option genInjectivity false in
/-- One oriented Gaussian-rational affine parameter leg. -/
structure AffineLeg where
  /-- Base point of the affine parametrization. -/
  origin : Canonical
  /-- Direction vector of the affine parametrization. -/
  direction : Canonical
  /-- Closed rational parameter interval. -/
  interval : Interval.Bounds

constructive_injectivity AffineLeg

namespace AffineLeg

/-- The literal starting parameter of an affine leg. -/
abbrev startPoint (leg : AffineLeg) : Canonical :=
  Affine.line leg.origin leg.direction leg.interval.lower

/-- The literal terminal parameter of an affine leg. -/
abbrev finishPoint (leg : AffineLeg) : Canonical :=
  Affine.line leg.origin leg.direction leg.interval.upper

/-- Reverse an affine leg while preserving both exact endpoints. -/
def reverse (leg : AffineLeg) : AffineLeg where
  origin := leg.origin + leg.direction * ⟨leg.interval.lower + leg.interval.upper, 0⟩
  direction := -leg.direction
  interval := leg.interval

/-- Adding two pure-real Gaussian rationals sums their real parts. -/
private theorem real_add (left right : Purelib.Data.Rat.Fraction.Rational) :
    (⟨left + right, 0⟩ : Canonical) = ⟨left, 0⟩ + ⟨right, 0⟩ := by
  apply Canonical.ext
  · rfl
  · change (0 : Purelib.Data.Rat.Fraction.Rational) = 0 + 0
    decide +kernel

/-- The reversed leg begins at the original leg's finish point. -/
theorem reverse_startPoint (leg : AffineLeg) : leg.reverse.startPoint = leg.finishPoint := by
  simp only [startPoint, finishPoint, reverse, Affine.line, Purelib.Data.Gaussian.Cast.Path.ofCoordinate]
  rw [real_add]
  ring1

/-- The reversed leg finishes at the original leg's start point. -/
theorem reverse_finishPoint (leg : AffineLeg) : leg.reverse.finishPoint = leg.startPoint := by
  simp only [startPoint, finishPoint, reverse, Affine.line, Purelib.Data.Gaussian.Cast.Path.ofCoordinate]
  rw [real_add]
  ring1

end AffineLeg

/-- Intrinsic whole-interval avoidance of leading-coefficient and resultant zeros on one affine leg.

This asserts only that no exact rational or algebraic zero obstruction exists on
the closed interval; no positive clearance floor or subdivision is supplied.
-/
def LegAvoidsSingular (family : RegularHyperellipticFamily) (leg : AffineLeg) : Prop :=
  Path.Prepared.ExactObstruction
      (Path.prepareCoarse family.coefficients leg.origin leg.direction leg.interval) →
    False

/-- Construct a total regular preparation on an admissible leg with no caller-supplied clearance. -/
def prepareLegRegular (family : RegularHyperellipticFamily) (leg : AffineLeg)
    (avoids : LegAvoidsSingular family leg) :
    {retained : Path.Prepared family.coefficients leg.origin leg.direction leg.interval //
      retained.Regular} :=
  match (Path.prepareCoarse family.coefficients leg.origin leg.direction leg.interval).inspectExact with
  | .inl regular => regular
  | .inr obstruction => False.elim (avoids obstruction)

/-- Construct total Stage-1 root continuation along an admissible leg of degree at least two. -/
def continueLegRoots (family : RegularHyperellipticFamily) (leg : AffineLeg)
    (avoids : LegAvoidsSingular family leg) (degreeGeTwo : 2 ≤ family.degree) :
    (retained : {data : Path.Prepared family.coefficients leg.origin leg.direction leg.interval //
      data.Regular}) × retained.val.RootContinuation :=
  let retained := prepareLegRegular family leg avoids
  ⟨retained, retained.property.continueRoots degreeGeTwo⟩

set_option genInjectivity false in
/-- An intrinsic finite piecewise-affine parameter path avoiding the family's singular locus.

No root frames, clearances, subdivisions, or braid words are supplied by the
caller; each leg carries only its affine parametrization and intrinsic
singular-set avoidance.
-/
inductive AdmissibleParameterPath (family : RegularHyperellipticFamily) :
    Canonical → Canonical → Type where
  /-- Stationary path at a single regular parameter. -/
  | nil (point : Canonical) (inside : family.region point) :
      AdmissibleParameterPath family point point
  /-- Prepend one intrinsically admissible affine leg. -/
  | cons {start finish : Canonical} (leg : AffineLeg)
      (avoids : LegAvoidsSingular family leg)
      (meeting : start = leg.startPoint)
      (tail : AdmissibleParameterPath family leg.finishPoint finish) :
      AdmissibleParameterPath family start finish

namespace AdmissibleParameterPath

variable {family : RegularHyperellipticFamily}

/-- Number of affine legs in an admissible parameter path. -/
@[expose] def legCount {start finish : Canonical} : AdmissibleParameterPath family start finish → Nat
  | .nil _ _ => 0
  | .cons _ _ _ tail => tail.legCount + 1

/-- Concatenate two admissible parameter paths sharing an intermediate endpoint. -/
@[expose] def append {start middle finish : Canonical} :
    AdmissibleParameterPath family start middle →
    AdmissibleParameterPath family middle finish →
    AdmissibleParameterPath family start finish
  | .nil _ _, second => second
  | .cons leg avoids meeting tail, second => .cons leg avoids meeting (tail.append second)

/-- Convert an admissible parameter path into a totally regular `AffineChain` without caller clearances. -/
@[expose] def toRegularChain {start finish : Canonical} :
    AdmissibleParameterPath family start finish →
    Path.Prepared.AffineChain family.coefficients start finish
  | .nil point _ => .nil point
  | .cons leg avoids meeting tail =>
    .cons (prepareLegRegular family leg avoids).val meeting tail.toRegularChain

/-- The finish endpoint of any admissible parameter path lies in `family.region`. -/
theorem finishRegion {start finish : Canonical} :
    AdmissibleParameterPath family start finish → family.region finish
  | .nil _ inside => inside
  | .cons _ _ _ tail => tail.finishRegion

/-- The leading coefficient of `family` does not vanish at the start endpoint of any admissible path. -/
theorem startLeading_nonzero {start finish : Canonical} :
    AdmissibleParameterPath family start finish →
    (family.coefficients.coeffs.headD 0).eval start ≠ 0
  | .nil _ inside => family.leading_nonzero inside
  | .cons leg avoids meeting _ =>
    let retained := prepareLegRegular family leg avoids
    let insideLower : leg.interval.Contains leg.interval.lower := ⟨le_rfl, leg.interval.valid⟩
    meeting.symm ▸ retained.val.leading.eval_nonzero retained.property.leadingPositive insideLower

/-- The derivative resultant of `family` does not vanish at the start endpoint of any admissible path. -/
theorem startResultant_nonzero {start finish : Canonical} :
    AdmissibleParameterPath family start finish →
    (derivativeResultant family.coefficients (family.coefficients.coeffs.length - 1)).eval start ≠ 0
  | .nil _ inside => family.resultant_nonzero inside
  | .cons leg avoids meeting _ =>
    let retained := prepareLegRegular family leg avoids
    let insideLower : leg.interval.Contains leg.interval.lower := ⟨le_rfl, leg.interval.valid⟩
    meeting.symm ▸ retained.val.resultant.eval_nonzero retained.property.resultantPositive insideLower

/-- The leading coefficient of `family` does not vanish at the finish endpoint of any admissible path. -/
theorem finishLeading_nonzero {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    (family.coefficients.coeffs.headD 0).eval finish ≠ 0 :=
  family.leading_nonzero path.finishRegion

/-- The derivative resultant of `family` does not vanish at the finish endpoint of any admissible path. -/
theorem finishResultant_nonzero {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    (derivativeResultant family.coefficients (family.coefficients.coeffs.length - 1)).eval finish ≠ 0 :=
  family.resultant_nonzero path.finishRegion

end AdmissibleParameterPath

/-! ## Legendre family specialization -/

/-- The exact bivariate Legendre polynomial `x^3 - (1 + λ) x^2 + λ x` over `GaussianBivariate`. -/
@[expose] def legendreBivariate : GaussianBivariate :=
  ⟨[DensePolynomial.constant 1, ⟨[-1, -1]⟩, ⟨[1, 0]⟩, 0]⟩

/-- Specializing `legendreBivariate` at `parameter` recovers `Legendre.Paths.polynomial parameter` literally. -/
theorem legendreBivariate_atInner (parameter : Canonical) :
    atInner parameter legendreBivariate = Paths.polynomial parameter := by
  apply DensePolynomial.ext
  change [((DensePolynomial.constant (1 : Canonical)).eval parameter),
      (⟨[-1, -1]⟩ : CoefficientPolynomial).eval parameter,
      (⟨[1, 0]⟩ : CoefficientPolynomial).eval parameter,
      (0 : CoefficientPolynomial).eval parameter] =
    [1, -(1 + parameter), parameter, 0]
  have c0 : (DensePolynomial.constant (1 : Canonical)).eval parameter = 1 := by
    change 0 * parameter + 1 = 1; ring1
  have c1 : (⟨[-1, -1]⟩ : CoefficientPolynomial).eval parameter = -(1 + parameter) := by
    change (0 * parameter + -1) * parameter + -1 = -(1 + parameter); ring1
  have c2 : (⟨[1, 0]⟩ : CoefficientPolynomial).eval parameter = parameter := by
    change (0 * parameter + 1) * parameter + 0 = parameter; ring1
  have c3 : (0 : CoefficientPolynomial).eval parameter = 0 := rfl
  rw [c0, c1, c2, c3]

/-- The leading coefficient of `legendreBivariate` evaluates identically to `1`. -/
theorem legendreBivariate_leading_eval (parameter : Canonical) :
    (legendreBivariate.coeffs.headD 0).eval parameter = 1 := by
  change 0 * parameter + 1 = 1
  ring1

/-- The derivative resultant of `legendreBivariate` evaluates to `-parameter^2 * (parameter - 1)^2`. -/
theorem legendreBivariate_resultant_eval (parameter : Canonical) :
    (derivativeResultant legendreBivariate (legendreBivariate.coeffs.length - 1)).eval parameter =
      -(parameter ^ 2 * (parameter - 1) ^ 2) := by
  rw [derivativeResultant_eq]
  have outer_eq : Bivariate.Derivative.outer legendreBivariate =
      ⟨[DensePolynomial.scale (3 : Canonical) (DensePolynomial.constant 1),
        DensePolynomial.scale (2 : Canonical) ⟨[-1, -1]⟩,
        DensePolynomial.scale (1 : Canonical) ⟨[1, 0]⟩]⟩ := by
    cases h : Bivariate.Derivative.outer legendreBivariate with
    | mk cs =>
      congr 1
      have h' : (Bivariate.Derivative.outer legendreBivariate).coeffs = cs := by rw [h]
      rw [← h', legendreBivariate,
        Bivariate.Derivative.outer_coeffs_cons_cons,
        Bivariate.Derivative.outer_coeffs_cons_cons,
        Bivariate.Derivative.outer_coeffs_cons_cons,
        Bivariate.Derivative.outer_coeffs_singleton]
      rfl
  change (Bivariate.Resultant.resultant legendreBivariate
      (Bivariate.Derivative.outer legendreBivariate) 3 2).eval parameter = _
  rw [outer_eq, ← DensePolynomial.eval_normalize]
  have poly_eq : (Bivariate.Resultant.resultant legendreBivariate
      ⟨[DensePolynomial.scale (3 : Canonical) (DensePolynomial.constant 1),
        DensePolynomial.scale (2 : Canonical) ⟨[-1, -1]⟩,
        DensePolynomial.scale (1 : Canonical) ⟨[1, 0]⟩]⟩ 3 2).normalize = ⟨[-1, 2, -1, 0, 0]⟩ := by
    decide +kernel
  rw [poly_eq]
  change ((((0 * parameter + -1) * parameter + 2) * parameter + -1) * parameter + 0) * parameter + 0 =
    -(parameter ^ 2 * (parameter - 1) ^ 2)
  ring1

/-- The Legendre family on `λ ≠ 0, λ ≠ 1` as an intrinsic `RegularHyperellipticFamily` of genus `1`. -/
def legendreRegularFamily : RegularHyperellipticFamily where
  genus := 1
  coefficients := legendreBivariate
  degreeShape := Or.inl rfl
  region := fun parameter => parameter ≠ 0 ∧ parameter ≠ 1
  leading_nonzero := by
    intro parameter _
    rw [legendreBivariate_leading_eval]
    decide +kernel
  resultant_nonzero := by
    intro parameter ⟨nonzero, notOne⟩
    rw [legendreBivariate_resultant_eval]
    intro zero
    have subNonzero : parameter - 1 ≠ 0 := fun h => notOne (by
      have := congrArg (fun v : Canonical => v + 1) h
      have left : parameter - 1 + 1 = parameter := by ring1
      have right : (0 : Canonical) + 1 = 1 := by ring1
      exact left.symm.trans (this.trans right))
    have p2 : parameter ^ 2 ≠ 0 := by
      have : parameter ^ 2 = parameter * parameter := by ring1
      rw [this]
      exact Canonical.mul_ne_zero nonzero nonzero
    have q2 : (parameter - 1) ^ 2 ≠ 0 := by
      have : (parameter - 1) ^ 2 = (parameter - 1) * (parameter - 1) := by ring1
      rw [this]
      exact Canonical.mul_ne_zero subNonzero subNonzero
    have prodZero : parameter ^ 2 * (parameter - 1) ^ 2 = 0 := by
      have := congrArg (fun v : Canonical => -v) zero
      have left : -(-(parameter ^ 2 * (parameter - 1) ^ 2)) = parameter ^ 2 * (parameter - 1) ^ 2 := by ring1
      have right : -(0 : Canonical) = 0 := by ring1
      exact left.symm.trans (this.trans right)
    exact Canonical.mul_ne_zero p2 q2 prodZero

/-- The regular region of `legendreRegularFamily` is literally `parameter ≠ 0 ∧ parameter ≠ 1`. -/
theorem legendreRegularFamily_region (parameter : Canonical) :
    legendreRegularFamily.region parameter ↔ parameter ≠ 0 ∧ parameter ≠ 1 := by
  rfl

/-- The coefficient table of `legendreRegularFamily` is literally `legendreBivariate`. -/
theorem legendreRegularFamily_coefficients :
    legendreRegularFamily.coefficients = legendreBivariate := by
  rfl

/-- The genus of `legendreRegularFamily` is one. -/
theorem legendreRegularFamily_genus :
    legendreRegularFamily.genus = 1 := by
  rfl

set_option genInjectivity false in
/-- Intrinsic data for either labelled Legendre nodal collision (`λ = 0` or `λ = 1`).

Unlike a transverse simple node (winding `1`), the Legendre parameter `λ` has
vanishing first smoothing derivative and computed smoothing-parameter winding
`2` (`Degeneration.smoothing_winding`), which drives the squared twist action.
-/
structure LegendreNodalFamily (site : Fin 2) where
  /-- Exact node certificate at `Degeneration.criticalValue site`. -/
  node : Nodal.Node (atInner (Degeneration.criticalValue site) legendreBivariate) 1
    (Degeneration.criticalValue site)
  /-- The labelled parameter derivative vanishes at the node. -/
  nontransverse :
    Nodal.smoothingDerivative legendreBivariate (Degeneration.criticalValue site)
      (Degeneration.criticalValue site) = 0
  /-- Computed smoothing-parameter winding around the critical value is two. -/
  smoothingWinding : Nat
  /-- The retained smoothing winding equals two. -/
  smoothingWinding_eq : smoothingWinding = 2

/-- Construct the squarefree certificate for a monic linear polynomial `x - c`. -/
private def linearSquarefree (root : Canonical)
    (nonzero : (Gaussian.LinearFactor.linearFactor root).isZero = false) :
    Gaussian.Squarefree.Basic.SquarefreeCertificate (Gaussian.LinearFactor.linearFactor root) :=
  Gaussian.Squarefree.Evaluation.ofEvalBezoutUnit (Gaussian.LinearFactor.linearFactor root)
    nonzero 1 (by decide +kernel) 0 (DensePolynomial.constant 1) (by
      intro point
      have d_eq : (Gaussian.GCD.derivative (Gaussian.LinearFactor.linearFactor root)).eval point = 1 := by
        change (Derivative.derivative (Gaussian.LinearFactor.linearFactor root)).eval point = 1
        rw [Derivative.eval_derivative]
        change (0 * point + 0) * point + (0 * point + 1) = 1
        ring1
      have z_eq : (0 : CoefficientPolynomial).eval point = 0 := rfl
      have o_eq : (DensePolynomial.constant (1 : Canonical)).eval point = 1 := by
        change 0 * point + 1 = 1; ring1
      rw [z_eq, o_eq, d_eq]
      ring1)

/-- Construct the intrinsic `LegendreNodalFamily` at site `0` (`λ = 0`). -/
private def legendreNodalZero : LegendreNodalFamily 0 :=
  let power : Gaussian.LinearFactor.RootPower
      (atInner (Degeneration.criticalValue 0) legendreBivariate) (Degeneration.criticalValue 0) :=
    { order := 2
      factor := Power.power (Gaussian.LinearFactor.linearFactor 0) 2
      factor_eq := rfl
      quotient := Gaussian.LinearFactor.linearFactor 1
      quotient_nonzero := by decide +kernel
      identity := by decide +kernel
      order_le := by decide +kernel }
  let node : Nodal.Node (atInner (Degeneration.criticalValue 0) legendreBivariate) 1
      (Degeneration.criticalValue 0) :=
    { degreeShape := .odd (by decide +kernel)
      power := power
      order_eq := rfl
      cofactorSquarefree := linearSquarefree 1 (by decide +kernel) }
  ⟨node, by rw [Nodal.smoothingDerivative_eq]; decide +kernel, 2, rfl⟩

/-- Construct the intrinsic `LegendreNodalFamily` at site `1` (`λ = 1`). -/
private def legendreNodalOne : LegendreNodalFamily 1 :=
  let power : Gaussian.LinearFactor.RootPower
      (atInner (Degeneration.criticalValue 1) legendreBivariate) (Degeneration.criticalValue 1) :=
    { order := 2
      factor := Power.power (Gaussian.LinearFactor.linearFactor 1) 2
      factor_eq := rfl
      quotient := Gaussian.LinearFactor.linearFactor 0
      quotient_nonzero := by decide +kernel
      identity := by decide +kernel
      order_le := by decide +kernel }
  let node : Nodal.Node (atInner (Degeneration.criticalValue 1) legendreBivariate) 1
      (Degeneration.criticalValue 1) :=
    { degreeShape := .odd (by decide +kernel)
      power := power
      order_eq := rfl
      cofactorSquarefree := linearSquarefree 0 (by decide +kernel) }
  ⟨node, by rw [Nodal.smoothingDerivative_eq]; decide +kernel, 2, rfl⟩

/-- Construct the intrinsic `LegendreNodalFamily` at `site = 0` or `site = 1`. -/
def legendreNodalFamily (site : Fin 2) : LegendreNodalFamily site :=
  match site with
  | ⟨0, _⟩ => legendreNodalZero
  | ⟨1, _⟩ => legendreNodalOne

end Purelib.Curves.Hyperelliptic.Family

end
