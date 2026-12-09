module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Terminal
import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Indexed point coverage in the original linear curve atlas

The square or fan selector locates an actual original face and retains
its query. A finite named-point request selects one paid observation from
the original curve input and compares both affine channels of that query.
The fan apex uses its original inverse and component origin.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Progressive)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree}

/-- Place the supplied finite query at its original six-face position. -/
@[expose] def FiniteQuery.faceQuery {half : Fin 2} {outer inner : UnitParameter}
    (query : saved.FiniteQuery half outer inner) : saved.FaceQuery (Sphere.finiteIndex half) outer inner :=
  ⟨⟨.inl half, (Sphere.decode_finiteIndex half).symm⟩, query⟩

/-- Place the supplied radial query at its original six-face position. -/
@[expose] def FanQuery.faceQuery {side : Fin 4} {outer inner : UnitParameter}
    (query : saved.FanQuery side outer inner) : saved.FaceQuery (Sphere.infinityIndex side) outer inner :=
  ⟨⟨.inr side, (Sphere.decode_infinityIndex side).symm⟩, query⟩

/-- The radial clock at the original reciprocal fan apex. -/
abbrev apexClock : UnitParameter := ⟨0, by decide, by decide⟩

/-- Prepare an actual original apex query and its saved component-origin comparison.

At the first fan face, both clocks are zero. The same prepared inverse
supplies the origin comparison and its original face reading.
-/
def prepareApex (saved : LinearCharts curve degree) :
    (query : saved.FanQuery 0 apexClock apexClock) ×
      NamedEquivalent (CoherentNamed.ofApproximation query.inverse.unit.toApproximation).name
        (saved.charts.origin saved.component).value.name :=
  let query := saved.prepareFan 0 apexClock apexClock
  ⟨query, query.apex_equivalent⟩

/-- The actual prepared apex has zero saved component parameter at every stage. -/
theorem prepareApex_parameter (saved : LinearCharts curve degree) (stage : Nat) :
    saved.prepareApex.1.inverse.parameter.sample stage = 0 :=
  let query := saved.prepareApex.1
  let atApex := query.point_eq.trans (saved.fan_apex 0 apexClock)
  query.inverse.parameter_zero (fun index => (query.input_sample index).trans atApex) stage

namespace PointQuery

variable {point : Canonical}

/-- The original six-face index selected for this exact point query. -/
@[expose] def faceIndex (query : saved.PointQuery point) : Fin 6 :=
  Sum.elim (fun (branch : FiniteBranch saved point) => Sphere.finiteIndex branch.1.1)
    (fun (branch : FanBranch saved point) => Sphere.infinityIndex branch.1.1) query

/-- The actual two clocks of the selected square or reversed fan chart. -/
@[expose] def faceClocks (query : saved.PointQuery point) : UnitParameter × UnitParameter :=
  Sum.elim (fun (branch : FiniteBranch saved point) => finiteClocks branch.1)
    (fun (branch : FanBranch saved point) => fanClocks branch.1) query

/-- Read the original indexed face query of an already selected physical point.

The same finite terminal or reciprocal inverse remains in the result. The
decoder proof transports only its original face position; the selector
and local query are both reused.
-/
def faceQuery (query : saved.PointQuery point) :
    saved.FaceQuery query.faceIndex query.faceClocks.1 query.faceClocks.2 :=
  Sum.rec (motive := fun actual : saved.PointQuery point =>
      saved.FaceQuery actual.faceIndex actual.faceClocks.1 actual.faceClocks.2)
    (fun (branch : FiniteBranch saved point) => FiniteQuery.faceQuery branch.2.val)
    (fun (branch : FanBranch saved point) => FanQuery.faceQuery branch.2.1.val) query

/-- The finite face view retains the exact supplied finite query. -/
theorem faceQuery_finite (branch : FiniteBranch saved point) :
    faceQuery (.inl branch) = FiniteQuery.faceQuery branch.2.val := (rfl)

/-- The fan face view retains the exact supplied reciprocal query. -/
theorem faceQuery_fan (branch : FanBranch saved point) :
    faceQuery (.inr branch) = FanQuery.faceQuery branch.2.1.val := (rfl)

end PointQuery

set_option genInjectivity false in
/-- A paid named-point query in the original indexed atlas.

The search pays movement from one actual saved y reading. The selected
point query retains its own physical chart and both output channels.
The point receipt keeps the two independent named comparisons at their
requested starts, along with the actual input comparison used to derive them.
-/
structure PointRequest (saved : LinearCharts curve degree) (x y : CoherentNamed)
    (minimum inputLeftStart inputRightStart : Nat) (target : Rational)
    (xLeftStart xRightStart yLeftStart yRightStart : Nat) : Type 1 where
  /-- The retained canonical geometric input for the requested y name. -/
  input : {value : GeometricApproximation // value = GeometricApproximation.ofNamed y.name}
  /-- The finite search payment selecting the observation stage. -/
  payment : Search.Selection input.val.errorScale (Nat.max minimum inputRightStart)
    (Progressive.Terminal.inputTolerance saved.data sheets input.val target)
  /-- The retained y observation sampled at the selected payment stage. -/
  candidate : {value : Canonical // value = input.val.sample payment.stage}
  /-- The actual physical point query at the saved observation. -/
  query : saved.PointQuery candidate.val
  /-- The input comparison linking the selected chart input to the canonical y input. -/
  inputComparison : Comparison query.input.toApproximation input.val.toApproximation inputLeftStart inputRightStart
    (Progressive.Terminal.inputTolerance saved.data sheets input.val target)
  /-- Both original receipts for the same selected terminal. -/
  affineComparisons :
    Comparison (Name.Sampling.approximation query.terminal.image.1.name) (Name.Sampling.approximation x.name)
      xLeftStart xRightStart target ×
    Comparison (Name.Sampling.approximation query.terminal.image.2.name) (Name.Sampling.approximation y.name)
      yLeftStart yRightStart target

/-- Prepare a named-point request using the actual square or fan face of one paid observation.

The original x and y names and their displayed equation are the inputs.
One finite quarter search and one chart selection are run. The selected
terminal and the same y movement payment produce the two named receipts.
-/
def preparePointRequest (saved : LinearCharts curve degree) (x y : CoherentNamed)
    (equation : NamedEquivalent (Name.Coherent.Power.namedPower y sheets).name
      (Horner.polynomialEval curve.polynomial x).name)
    (minimum inputLeftStart inputRightStart : Nat) (target : Rational) (positive : 0 < target)
    (xLeftStart xRightStart yLeftStart yRightStart : Nat) :
    saved.PointRequest x y minimum inputLeftStart inputRightStart target
      xLeftStart xRightStart yLeftStart yRightStart := by
  let yInput := GeometricApproximation.ofNamed y.name
  let tolerance := Progressive.Terminal.inputTolerance saved.data sheets yInput target
  have tolerancePositive : 0 < tolerance :=
    Progressive.Terminal.inputTolerance_positive saved.data sheets yInput target positive
  let payment := Search.Selection.build yInput.errorScale yInput.errorScale_nonneg
    (Nat.max minimum inputRightStart) tolerance tolerancePositive
  let candidate := yInput.sample payment.stage
  let query := saved.preparePoint candidate
  let inputComparison : Comparison query.input.toApproximation yInput.toApproximation
      inputLeftStart inputRightStart tolerance :=
    ⟨inputLeftStart, payment.stage, Nat.le_refl _,
      (Nat.Order.le_max_right minimum inputRightStart).trans payment.lower, by
        intro left right _ rightLater
        have read : query.input.sample left = candidate := query.input_sample left
        have motion := yInput.later_close (earlier := payment.stage) (later := right) rightLater
        have direction := Gaussian.Norm.Bounds.normSq_sub_symm candidate (yInput.sample right)
        have moved := direction.trans_le motion
        have paid : quarterRadius yInput.errorScale payment.stage < tolerance :=
          payment.later_accurate (Nat.le_refl _)
        change normSq (query.input.sample left - yInput.sample right) < tolerance
        exact (congrArg (fun value : Canonical => normSq (value - yInput.sample right)) read).trans_lt
          (moved.trans_lt paid)⟩
  let xInput := GeometricApproximation.ofNamed x.name
  let images := Progressive.Terminal.compare_of_named_equation query.input xInput yInput query.terminal
    saved.data.root x y (GeometricApproximation.ofNamed_sample x.name)
    (GeometricApproximation.ofNamed_sample y.name) equation target positive inputComparison
    xLeftStart xRightStart yLeftStart yRightStart
  exact
    { input := ⟨yInput, rfl⟩
      payment := payment
      candidate := ⟨candidate, rfl⟩
      query := query
      inputComparison := inputComparison
      affineComparisons := images }

namespace PointRequest

variable {x y : CoherentNamed} {minimum inputLeftStart inputRightStart : Nat} {target : Rational}
  {xLeftStart xRightStart yLeftStart yRightStart : Nat}
  (request : saved.PointRequest x y minimum inputLeftStart inputRightStart target
    xLeftStart xRightStart yLeftStart yRightStart)

/-- The retained y observation stage selected by the actual finite payment. -/
@[expose] def stage : Nat := request.payment.stage

/-- The retained query's input reads the original y observation at every query stage. -/
theorem query_sample (index : Nat) :
    request.query.input.sample index = request.input.val.sample request.stage :=
  (request.query.input_sample index).trans request.candidate.property

end PointRequest

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
