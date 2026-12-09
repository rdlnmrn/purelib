module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Family.Regular
public import Purelib.Curves.Hyperelliptic.Family.Nodal
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Path
public import Purelib.Curves.Legendre.Paths
public import Purelib.Geometry.Rational.Affine
public import Purelib.Riemann.Periods.PeriodTheorem
public import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Path.Composition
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
import Purelib.Tactic.Ring
import Purelib.RootIsolation.Owner.Family.Transport

/-! # Intrinsic finite hyperelliptic families and admissible parameter paths

Regular one-parameter hyperelliptic families and finite admissible parameter
paths with their total regular preparation.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Family

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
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

namespace RegularHyperellipticFamily

/-- Construct the unconditional canonical period theorem result at any regular parameter. -/
def periodResult (family : RegularHyperellipticFamily) (parameter : Canonical)
    (inside : family.region parameter) :=
  riemann_period_theorem (family.fibre parameter inside).val

end RegularHyperellipticFamily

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
    ring1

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

/- ## Legendre family specialization -/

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
    exact Purelib.Data.Gaussian.BoundaryCanonical.one_ne_zero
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

end Purelib.Curves.Hyperelliptic.Family

end

public section

namespace Purelib.Curves.Hyperelliptic.Preparation

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
open Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge
open Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootContinuation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Owner.Family.Transport (castOwnerFamily)

/-- Continue an already-isolated labelled owner family along every leg of an admissible path without blocking. -/
def followAdmissible (family : RegularHyperellipticFamily) (degreeGeTwo : 2 ≤ family.degree)
    {count : Nat} {origin direction : Canonical} {interval : Interval.Bounds}
    {previous : Path.Prepared family.coefficients origin direction interval}
    (fibre : RootFibre previous interval.upper)
    (owners : OwnerFamily (previous.polynomialAt interval.upper) count) :
    {start finish : Canonical} → (path : AdmissibleParameterPath family start finish) →
    (arrival : Affine.line origin direction interval.upper = start) →
    (attempt : Following family.coefficients count fibre owners path.toRegularChain arrival) ×
      {terminal : OwnerFamily (Specialization.atInner finish family.coefficients) count //
        attempt.terminalOwners = some terminal}
  | _, _, .nil point _, arrival =>
    let attempt : Following family.coefficients count fibre owners (.nil point) arrival :=
      .nil fibre owners arrival
    ⟨attempt,
      ⟨castOwnerFamily (congrArg (fun p => Specialization.atInner p family.coefficients) arrival) owners,
        Following.terminalOwners_nil fibre owners arrival⟩⟩
  | start, finish, .cons leg avoids meeting tail, arrival =>
    let retained := prepareLegRegular family leg avoids
    let built := Leg.build fibre owners (arrival.trans meeting) retained.property degreeGeTwo
    let rest := followAdmissible family degreeGeTwo built.terminalFibre built.terminalOwners tail rfl
    let frame : IncomingFrame family.coefficients count := ⟨origin, direction, interval, previous, fibre, owners⟩
    let step : PathStep family.coefficients :=
      ⟨start, finish, leg.origin, leg.direction, leg.interval, retained.val, meeting, tail.toRegularChain⟩
    ⟨.continued frame step arrival retained built rest.1,
      ⟨rest.2.val, (Following.terminalOwners_continued frame step arrival retained built rest.1).trans rest.2.property⟩⟩

set_option genInjectivity false in
/-- Complete Stage-1 prepared data for an intrinsic admissible hyperelliptic parameter path.

For a stationary path, retains the regular fibre curve and its isolated branch
data. For a nonempty path, retains the total root continuation, projected
charts, unblocked hinge following, total terminal root owners, and the complete
chart/word transport (preserving any unpaid seam or triple obstruction if
`wordComparison` is `none`).
-/
inductive PreparedPath (family : RegularHyperellipticFamily) :
    {start finish : Canonical} → AdmissibleParameterPath family start finish → Type 3 where
  /-- Stationary regular fibre preparation with isolated branch owners. -/
  | stationary {point : Canonical} (inside : family.region point)
      (curve : {c : HyperellipticCurve family.genus //
        c.polynomial = Specialization.atInner point family.coefficients})
      (branches : BranchIsolation.Data curve.val) :
      PreparedPath family (.nil point inside)
  /-- Nonempty piecewise-affine path with total root continuation and chart transport. -/
  | chain {start finish : Canonical} (leg : AffineLeg)
      (avoids : LegAvoidsSingular family leg) (meeting : start = leg.startPoint)
      (tail : AdmissibleParameterPath family leg.finishPoint finish)
      (retained : {data : Path.Prepared family.coefficients leg.origin leg.direction leg.interval //
        data.Regular})
      (first : retained.val.RootContinuation)
      (charts : RootFamilyTrace.Projected first.budget
        (retained.val.polynomialAt leg.interval.lower).natDegree first.trace first.initialFibre)
      (following : Following family.coefficients
        (retained.val.polynomialAt leg.interval.lower).natDegree
        first.terminalFibre first.terminal.val tail.toRegularChain rfl)
      (terminalOwners : OwnerFamily (Specialization.atInner finish family.coefficients)
        (retained.val.polynomialAt leg.interval.lower).natDegree)
      (terminalOwners_eq : following.terminalOwners = some terminalOwners)
      (chartTransport : PathChartTransport first charts following) :
      PreparedPath family (.cons leg avoids meeting tail)

constructive_injectivity PreparedPath

/-- Total intrinsic Stage-1 preparation for any admissible hyperelliptic path of degree at least two.

Computes all scalar clearances, root bounds, step budgets, subdivisions, root
continuations, separating charts, hinge transitions, and terminal root owners
internally without any caller-supplied frames, clearances, or braid words.
-/
def preparePath (family : RegularHyperellipticFamily) (degreeGeTwo : 2 ≤ family.degree)
    {start finish : Canonical} (path : AdmissibleParameterPath family start finish) :
    PreparedPath family path :=
  match path with
  | .nil point inside =>
    let curve := family.fibre point inside
    .stationary inside curve (BranchIsolation.data curve.val)
  | .cons leg avoids meeting tail =>
    let retained := prepareLegRegular family leg avoids
    let first := retained.property.continueRootsWithProjections degreeGeTwo
    let followed := followAdmissible family degreeGeTwo first.1.terminalFibre first.1.terminal.val tail rfl
    let chartTransport := first.1.preparePathCharts first.2 followed.1
    .chain leg avoids meeting tail retained first.1 first.2 followed.1
      followed.2.val followed.2.property chartTransport

namespace PreparedPath

/-- Extract the certified Artin word comparison when every cell seam and simultaneous class is paid. -/
def words? {family : RegularHyperellipticFamily} {start finish : Canonical}
    {path : AdmissibleParameterPath family start finish} (prepared : PreparedPath family path) :
    Option (Σ count : Nat, WordComparison count) :=
  match prepared with
  | .stationary _ _ _ => some ⟨family.degree, ⟨[], ⟨[], .refl []⟩⟩⟩
  | .chain _ _ _ _ retained _ _ _ _ _ transport =>
    transport.words?.map (fun comparison => ⟨(retained.val.polynomialAt _).natDegree, comparison⟩)

/-- A stationary prepared path always yields the empty Artin word comparison. -/
theorem words?_stationary (family : RegularHyperellipticFamily) (degreeGeTwo : 2 ≤ family.degree)
    (point : Canonical) (inside : family.region point) :
    (preparePath family degreeGeTwo (.nil point inside)).words? =
      some ⟨family.degree, ⟨[], ⟨[], .refl []⟩⟩⟩ := by
  rfl

end PreparedPath

set_option genInjectivity false in
/-- Exact coefficient-first obstruction on a raw affine leg list. -/
structure RawLegObstruction (family : RegularHyperellipticFamily) (leg : AffineLeg) : Type 1 where
  /-- Coarse scalar preparation of the failing leg. -/
  coarse : Path.Prepared family.coefficients leg.origin leg.direction leg.interval
  /-- The retained coarse preparation is the canonical one for this leg. -/
  coarse_eq : coarse = Path.prepareCoarse family.coefficients leg.origin leg.direction leg.interval
  /-- Exact rational or named algebraic zero obstructing regularity on this leg. -/
  obstruction : coarse.ExactObstruction

constructive_injectivity RawLegObstruction

/-- Checked coefficient-first preparation for a single raw affine leg without an avoidance proof. -/
def checkLeg (family : RegularHyperellipticFamily) (leg : AffineLeg) :
    Sum {retained : Path.Prepared family.coefficients leg.origin leg.direction leg.interval //
      retained.Regular} (RawLegObstruction family leg) :=
  let coarse := Path.prepareCoarse family.coefficients leg.origin leg.direction leg.interval
  match coarse.inspectExact with
  | .inl regular => .inl regular
  | .inr obs => .inr ⟨coarse, rfl, obs⟩

end Purelib.Curves.Hyperelliptic.Preparation

end
