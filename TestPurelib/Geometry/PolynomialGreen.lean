module

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.PolynomialForm.Green
import Purelib.Geometry.Surfaces.Atlas.BoxImage
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Integration.Box.Common.Tagged
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.Axis.Full
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Intersection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Polygons.SignedArea.EdgeRefinement
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.NatCast
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Geometry.Plane.PolynomialForm.Pullback.Strip
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Integration.Polynomial.Multivariate.HorizontalStrip
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.PolynomialForm.Pullback.Family
import Purelib.CCL.Progressive.IntegrationPrograms
import Purelib.Integration.Polynomial.Gaussian.Partition.Source
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Rational.Box.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original polynomial-map patches with a curved shared seam

Both actual maps have rational inverse coordinate formulas. Their common
parabolic seam has a varying one-form coefficient, and its two oriented
source parameters are reversed. The actual stored derivative/boundary banks
supply the signed coefficient Green moments and source cancellation. The
sewn original program also compares with the exact independent parabolic
strip moment of the same physical density.
-/

namespace TestPurelib.Geometry.PolynomialGreen

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational.Coefficientwise (CoefficientwiseEqual)
open Purelib.CCL.Progressive
open Purelib.Integration.Polynomial.Gaussian.Partition
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Store the actual nonlinear shear map with its two original polynomial numerator tables. -/
private def firstMap : RationalMap :=
  let first := Sparse.atom 0
  let second := Sparse.atom 1
  let denominator := Sparse.constant 1
  ⟨⟨Sparse.add first (Sparse.mul second second), denominator⟩, ⟨second, denominator⟩⟩

/-- Store the adjacent original nonlinear map with its orientation-preserving swapped coordinates. -/
private def secondMap : RationalMap :=
  let first := Sparse.atom 0
  let second := Sparse.atom 1
  let denominator := Sparse.constant 1
  ⟨⟨Sparse.add (Sparse.sub (Sparse.constant 2) second) (Sparse.mul first first), denominator⟩,
    ⟨first, denominator⟩⟩

/-- The same original first map has literal unit denominators. -/
private theorem firstUnit : firstMap.UnitDenominators := ⟨rfl, rfl⟩

/-- The same original second map has literal unit denominators. -/
private theorem secondUnit : secondMap.UnitDenominators := ⟨rfl, rfl⟩

/-- The original first map reads its genuine polynomial shear coordinates. -/
private theorem first_eval (point : Point Rational) :
    firstMap.eval point = ⟨point.x + point.y * point.y, point.y⟩ := by
  have first := firstUnit.coordinate_eval point 0
  have second := firstUnit.coordinate_eval point 1
  change (Sparse.add (Sparse.atom 0) (Sparse.mul (Sparse.atom 1) (Sparse.atom 1))).eval
    (Point.environment point) = (firstMap.eval point).x at first
  change (Sparse.atom 1).eval (Point.environment point) = (firstMap.eval point).y at second
  rewrite [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_atom,
    Point.environment_zero, Point.environment_one] at first
  rewrite [Sparse.eval_atom, Point.environment_one] at second
  exact Point.ext first.symm second.symm

/-- The original second map reads its genuine swapped shear coordinates. -/
private theorem second_eval (point : Point Rational) :
    secondMap.eval point = ⟨2 - point.y + point.x * point.x, point.x⟩ := by
  have first := secondUnit.coordinate_eval point 0
  have second := secondUnit.coordinate_eval point 1
  change (Sparse.add (Sparse.sub (Sparse.constant 2) (Sparse.atom 1))
    (Sparse.mul (Sparse.atom 0) (Sparse.atom 0))).eval (Point.environment point) =
      (secondMap.eval point).x at first
  change (Sparse.atom 0).eval (Point.environment point) = (secondMap.eval point).y at second
  rewrite [Sparse.eval_add, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_mul,
    Sparse.eval_atom, Sparse.eval_atom, Point.environment_zero, Point.environment_one] at first
  rewrite [Sparse.eval_atom, Point.environment_zero] at second
  exact Point.ext first.symm second.symm

/-- Every original ambient point has its explicit rational inverse through the original first shear map. -/
example (point : Point Rational) :
    firstMap.eval ⟨point.x - point.y * point.y, point.y⟩ = point := by
  rewrite [first_eval]
  apply Point.ext
  · change point.x - point.y * point.y + point.y * point.y = point.x
    ring1
  · rfl

/-- The distinct second original map also has its actual rational inverse without a root premise. -/
example (point : Point Rational) :
    secondMap.eval ⟨point.y, 2 + point.y * point.y - point.x⟩ = point := by
  rewrite [second_eval]
  apply Point.ext
  · change 2 - (2 + point.y * point.y - point.x) + point.y * point.y = point.x
    ring1
  · rfl

/-- Retain the original first/second/Jacobian banks for the supplied first map once. -/
private def firstExpressions := RationalMap.Expressions.ofMap firstMap

/-- Retain the original first/second/Jacobian banks for the supplied second map once. -/
private def secondExpressions := RationalMap.Expressions.ofMap secondMap

/-- Keep the actual varying original one-form coefficients in one sparse bank. -/
private def original : VectorData (Sparse Rational 2) 2 :=
  let first := Sparse.atom 0
  let second := Sparse.atom 1
  vectorOfFn (fun component => if component = 0 then Sparse.neg second else Sparse.mul first first)

/-- Both original coordinate restriction tables agree on the same parabolic seam. -/
private theorem seam : firstMap.RightTopSeam Box.unit secondMap Box.unit := by
  refine ⟨rfl, rfl, ?_⟩
  intro component
  have positions : component = 0 ∨ component = 1 := by
    have all : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
    exact all component
  rcases positions with rfl | rfl
  · change CoefficientwiseEqual ⟨[1, 0, 1]⟩ ⟨[1, 0, 1]⟩
    intro degree
    rfl
  · change CoefficientwiseEqual ⟨[0, 1]⟩ ⟨[0, 1]⟩
    intro degree
    rfl

/-- Retain the actual polynomial boundary cache of the first supplied map and original form. -/
private def firstBoundary :=
  let pulled := PolynomialForm.Pullback.coefficients firstExpressions original
  PolynomialBoundary.ofPolynomials Box.unit (pulled 0) (pulled 1)

/-- Retain the distinct actual boundary cache for the second supplied map and same original form. -/
private def secondBoundary :=
  let pulled := PolynomialForm.Pullback.coefficients secondExpressions original
  PolynomialBoundary.ofPolynomials Box.unit (pulled 0) (pulled 1)

/-- The original shared coordinate tables identify every actual seam point. -/
example (parameter : Rational) :
    firstMap.eval ⟨1, parameter⟩ = secondMap.eval ⟨parameter, 1⟩ :=
  seam.points firstUnit secondUnit parameter

/-- Actual differentiation of those same coordinate tables identifies both supplied first-bank tangents. -/
example (parameter : Rational) (component : Fin 2) :
    ((firstExpressions.first.get 1).get component).eval (Point.environment ⟨1, parameter⟩) =
      ((secondExpressions.first.get 0).get component).eval (Point.environment ⟨parameter, 1⟩) :=
  seam.partials firstUnit secondUnit firstExpressions secondExpressions parameter component

/-- The actual increasing and descending source samples cancel after their true parameter reversal. -/
example : firstBoundary.rightSource.integralSample + secondBoundary.topSource.integralSample = 0 :=
  PolynomialForm.Pullback.seam_samples_cancel seam firstUnit secondUnit
    firstExpressions secondExpressions original firstBoundary secondBoundary

/-- The two original pulled-curl moments equal their six remaining original oriented source readings. -/
example :
    (⟨Sparse.rectangleIntegral Box.unit
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients firstExpressions original)), 0⟩ : Canonical) +
      ⟨Sparse.rectangleIntegral Box.unit
        (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients secondExpressions original)), 0⟩ =
      firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
        secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
        firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample :=
  PolynomialForm.Pullback.green_sewn seam firstUnit secondUnit firstExpressions secondExpressions
    original firstBoundary secondBoundary

/-- The actual first cached polynomial boundary has its nonzero exact coefficient integral. -/
example : firstBoundary.integral = (⟨8 / 3, 0⟩ : Canonical) := by decide

/-- The distinct second cached boundary has its own exact coefficient integral. -/
example : secondBoundary.integral = (⟨14 / 3, 0⟩ : Canonical) := by decide

/-- Retain the actual first four-side source before constructing its program. -/
private def firstSource := firstBoundary.source

/-- Retain the distinct actual second source and all its original segment occurrences. -/
private def secondSource := secondBoundary.source

/-- The actual first source uses its supplied original finite partition policy. -/
private def firstPolicy : IntegrationPrograms.PartitionPolicy firstSource := .uniform 0 1

/-- The actual second source retains an independent finite partition policy. -/
private def secondPolicy : IntegrationPrograms.PartitionPolicy secondSource := .uniform 1 2

/-- Build the original first program from its already retained source occurrence bank. -/
private def firstProgram := IntegrationPrograms.polynomialProgram firstSource firstPolicy

/-- Build the independent original second program from its same stored sources. -/
private def secondProgram := IntegrationPrograms.polynomialProgram secondSource secondPolicy

/-- The independent ambient strip's left profile is the parabola. -/
private def firstPhysicalLeft : Sparse Rational 2 :=
  Sparse.mul (Sparse.atom 1) (Sparse.atom 1)

/-- The independent ambient strip's right profile is the translate of the same parabola by one. -/
private def firstPhysicalRight : Sparse Rational 2 := Sparse.add (Sparse.constant 1) firstPhysicalLeft

/-- Read the original left physical profile at the supplied ordinate. -/
private theorem firstPhysicalLeft_eval (ordinate : Rational) :
    firstPhysicalLeft.ordinateProfile ordinate = ordinate * ordinate := by
  change (Sparse.mul (Sparse.atom 1) (Sparse.atom 1)).eval
    (fun index => if index.val = 0 then 0 else ordinate) = _
  rewrite [Sparse.eval_mul, Sparse.eval_atom]
  rfl

/-- Read the original right physical profile at the supplied ordinate. -/
private theorem firstPhysicalRight_eval (ordinate : Rational) :
    firstPhysicalRight.ordinateProfile ordinate = 1 + ordinate * ordinate := by
  change (Sparse.add (Sparse.constant 1) firstPhysicalLeft).eval
    (fun index => if index.val = 0 then 0 else ordinate) = _
  rewrite [Sparse.eval_add, Sparse.eval_constant]
  exact congrArg (fun value : Rational => 1 + value) (firstPhysicalLeft_eval ordinate)

/-- The existing curved chart covers exactly the independent ambient strip.

The forward direction keeps its original source box point. The converse
constructs the actual rational inverse and proves that its source coordinates
lie in that same box.
-/
private theorem firstPhysical_image (physical : Point Rational) :
    (∃ parameter : Point Rational, Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
      firstMap.eval parameter = physical) ↔
      0 ≤ physical.y ∧ physical.y ≤ 1 ∧ firstPhysicalLeft.ordinateProfile physical.y ≤ physical.x ∧
        physical.x ≤ firstPhysicalRight.ordinateProfile physical.y := by
  constructor
  · rintro ⟨parameter, ⟨left, right, bottom, top⟩, image⟩
    rewrite [← image, first_eval, firstPhysicalLeft_eval, firstPhysicalRight_eval]
    refine ⟨bottom, top, ?_, Arithmetic.add_le_add_right_direct right _⟩
    exact (show parameter.y * parameter.y = 0 + parameter.y * parameter.y by ring1).trans_le
      (Arithmetic.add_le_add_right_direct left _)
  · intro inside
    rw [firstPhysicalLeft_eval, firstPhysicalRight_eval] at inside
    let offset := physical.y * physical.y
    have left : 0 ≤ physical.x - offset := Arithmetic.sub_nonneg_direct inside.2.2.1
    have right : physical.x - offset ≤ 1 :=
      (Arithmetic.sub_le_iff_le_add_direct).mpr inside.2.2.2
    refine ⟨⟨physical.x - offset, physical.y⟩, ⟨left, right, inside.1, inside.2.1⟩, ?_⟩
    rewrite [first_eval]
    exact Point.ext (show physical.x - offset + physical.y * physical.y = physical.x by
      dsimp only [offset]
      ring1) rfl

/-- Independently integrate the physical density over the original parabolic strip. -/
private def firstPhysicalMoment : Rational :=
  Sparse.horizontalStripMoment 0 1 firstPhysicalLeft firstPhysicalRight (PolynomialForm.exterior original)

/-- The original source bank integrates to the independent physical strip moment.

The source program retains the existing ordered boundary cache. The actual
first derivative bank gives its signed density moment, and the two original
mapped sides meet the independent profiles.
-/
private theorem firstProgram_strip (stage : Nat) :
    firstProgram.geometric.sample stage = (⟨firstPhysicalMoment, 0⟩ : Canonical) := by
  have sourceMoment :=
    PolynomialForm.Pullback.exterior_moment_eq firstUnit firstExpressions original Box.unit
  have physicalMoment := PolynomialForm.Pullback.density_horizontalStrip firstUnit firstExpressions
    Box.unit firstPhysicalLeft firstPhysicalRight (PolynomialForm.exterior original) rfl
    (by
      intro ordinate _ _
      rewrite [first_eval, firstPhysicalLeft_eval]
      change 0 + ordinate * ordinate = ordinate * ordinate
      ring1)
    (by
      intro ordinate _ _
      rewrite [first_eval, firstPhysicalRight_eval]
      rfl)
  have originalSample := (IntegrationPrograms.polynomialProgram_sample firstSource firstPolicy stage).trans
    firstBoundary.source_sample
  refine originalSample.trans (firstBoundary.green.trans ?_)
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (sourceMoment.trans physicalMoment)

/-- The outer independent physical strip ends at the parabola translated by two. -/
private def outerPhysicalRight : Sparse Rational 2 := Sparse.add (Sparse.constant 2) firstPhysicalLeft

/-- Read the actual outer right physical profile at the original ordinate. -/
private theorem outerPhysicalRight_eval (ordinate : Rational) :
    outerPhysicalRight.ordinateProfile ordinate = 2 + ordinate * ordinate := by
  change (Sparse.add (Sparse.constant 2) firstPhysicalLeft).eval
    (fun index => if index.val = 0 then 0 else ordinate) = _
  rewrite [Sparse.eval_add, Sparse.eval_constant]
  exact congrArg (fun value : Rational => 2 + value) (firstPhysicalLeft_eval ordinate)

/-- The original axis-swapped second chart covers the adjoining ambient strip.

Its inverse keeps the physical ordinate as the first original parameter.
Subtracting the physical abscissa from the outer profile gives the second
original parameter and proves membership in the same source box.
-/
private theorem secondPhysical_image (physical : Point Rational) :
    (∃ parameter : Point Rational, Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
      secondMap.eval parameter = physical) ↔
      0 ≤ physical.y ∧ physical.y ≤ 1 ∧ firstPhysicalRight.ordinateProfile physical.y ≤ physical.x ∧
        physical.x ≤ outerPhysicalRight.ordinateProfile physical.y := by
  constructor
  · rintro ⟨parameter, ⟨left, right, bottom, top⟩, image⟩
    rewrite [← image, second_eval, firstPhysicalRight_eval, outerPhysicalRight_eval]
    have a := Arithmetic.add_le_add_right_direct (Arithmetic.sub_le_sub_left_direct top 2)
      (parameter.x * parameter.x)
    have b := Arithmetic.add_le_add_right_direct (Arithmetic.sub_le_sub_left_direct bottom 2)
      (parameter.x * parameter.x)
    exact ⟨left, right, a, b⟩
  · intro inside
    rw [firstPhysicalRight_eval, outerPhysicalRight_eval] at inside
    let offset := 2 + physical.y * physical.y
    have bottom : 0 ≤ offset - physical.x := Arithmetic.sub_nonneg_direct inside.2.2.2
    have top : offset - physical.x ≤ 1 := (Arithmetic.sub_le_sub_left_direct inside.2.2.1 offset).trans_eq
      (show offset - (1 + physical.y * physical.y) = 1 by
        dsimp only [offset]
        ring1)
    refine ⟨⟨physical.y, offset - physical.x⟩, ⟨inside.1, inside.2.1, bottom, top⟩, ?_⟩
    rewrite [second_eval]
    exact Point.ext (show 2 - (offset - physical.x) + physical.y * physical.y = physical.x by
      dsimp only [offset]
      ring1) rfl

/-- The three independent physical profiles are ordered at every original ordinate. -/
private theorem physicalProfiles_ordered (ordinate : Rational) :
    firstPhysicalLeft.ordinateProfile ordinate ≤ firstPhysicalRight.ordinateProfile ordinate ∧
      firstPhysicalRight.ordinateProfile ordinate ≤ outerPhysicalRight.ordinateProfile ordinate := by
  rw [firstPhysicalLeft_eval, firstPhysicalRight_eval, outerPhysicalRight_eval]
  constructor
  · calc
      _ = (0 : Rational) + ordinate * ordinate := by ring1
      _ ≤ _ := Arithmetic.add_le_add_right_direct (show (0 : Rational) ≤ 1 by decide) _
  · exact Arithmetic.add_le_add_right_direct (show (1 : Rational) ≤ 2 by decide) _

/-- The two original chart images cover the independently described wide strip.

Choosing by the shared profile selects a genuine original inverse. The
common closed image is exactly the profile graph.
-/
example (physical : Point Rational) :
    ((∃ parameter : Point Rational, Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
        firstMap.eval parameter = physical) ∨
      (∃ parameter : Point Rational, Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
        secondMap.eval parameter = physical)) ↔
      0 ≤ physical.y ∧ physical.y ≤ 1 ∧ firstPhysicalLeft.ordinateProfile physical.y ≤ physical.x ∧
        physical.x ≤ outerPhysicalRight.ordinateProfile physical.y := by
  rw [firstPhysical_image, secondPhysical_image]
  obtain ⟨firstBeforeMiddle, middleBeforeLast⟩ := physicalProfiles_ordered physical.y
  constructor
  · intro image
    rcases image with ⟨bottom, top, left, right⟩ | ⟨bottom, top, left, right⟩
    · exact ⟨bottom, top, left, right.trans middleBeforeLast⟩
    · exact ⟨bottom, top, firstBeforeMiddle.trans left, right⟩
  · rintro ⟨bottom, top, left, right⟩
    rcases Basic.le_total physical.x (firstPhysicalRight.ordinateProfile physical.y) with first | last
    · exact Or.inl ⟨bottom, top, left, first⟩
    · exact Or.inr ⟨bottom, top, last, right⟩

/-- The two original closed chart images intersect exactly in their bounded shared physical profile. -/
example (physical : Point Rational) :
    ((∃ parameter : Point Rational, Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
        firstMap.eval parameter = physical) ∧
      (∃ parameter : Point Rational, Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
        secondMap.eval parameter = physical)) ↔
      0 ≤ physical.y ∧ physical.y ≤ 1 ∧ physical.x = firstPhysicalRight.ordinateProfile physical.y := by
  rw [firstPhysical_image, secondPhysical_image]
  constructor
  · rintro ⟨⟨bottom, top, _, first⟩, ⟨_, _, last, _⟩⟩
    exact ⟨bottom, top, Basic.le_antisymm _ _ first last⟩
  · rintro ⟨bottom, top, shared⟩
    rw [shared]
    obtain ⟨firstBeforeMiddle, middleBeforeLast⟩ := physicalProfiles_ordered physical.y
    exact ⟨⟨bottom, top, firstBeforeMiddle, le_rfl⟩, ⟨bottom, top, le_rfl, middleBeforeLast⟩⟩

/-- Independently integrate the same target density over the adjoining second strip. -/
private def secondPhysicalMoment : Rational :=
  Sparse.horizontalStripMoment 0 1 firstPhysicalRight outerPhysicalRight (PolynomialForm.exterior original)

/-- The retained second source program reads the independent ambient moment at every actual stage.

The original lower and upper sides meet the profiles in reversed order.
Their original oriented terms give the positive independent strip moment.
-/
private theorem secondProgram_strip (stage : Nat) :
    secondProgram.geometric.sample stage = (⟨secondPhysicalMoment, 0⟩ : Canonical) := by
  have sourceMoment :=
    PolynomialForm.Pullback.exterior_moment_eq secondUnit secondExpressions original Box.unit
  have physicalMoment := PolynomialForm.Pullback.density_horizontalStrip_swapped secondUnit secondExpressions
    Box.unit firstPhysicalRight outerPhysicalRight (PolynomialForm.exterior original) rfl
    (by
      intro ordinate _ _
      rewrite [second_eval, firstPhysicalRight_eval]
      rfl)
    (by
      intro ordinate _ _
      rewrite [second_eval, outerPhysicalRight_eval]
      rfl)
  have originalSample := (IntegrationPrograms.polynomialProgram_sample secondSource secondPolicy stage).trans
    secondBoundary.source_sample
  refine originalSample.trans (secondBoundary.green.trans ?_)
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (sourceMoment.trans physicalMoment)

/-- The surviving ordered source list reads six existing segment owners from the two supplied source banks. -/
private def outerSource : Source.PolynomialPath :=
  [firstSource[0]'(by decide), secondSource[3]'(by decide), secondSource[0]'(by decide),
    secondSource[1]'(by decide), firstSource[2]'(by decide), firstSource[3]'(by decide)]

/-- The actual outer source sums exactly those six original cached segment samples. -/
private theorem outerSource_sample : Source.sourceSample outerSource =
    firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
      secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
      firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample := by
  change firstBoundary.bottomSource.integralSample + (secondBoundary.leftSource.integralSample +
    (secondBoundary.bottomSource.integralSample + (secondBoundary.rightSource.integralSample +
      (firstBoundary.topSource.integralSample + (firstBoundary.leftSource.integralSample + 0))))) = _
  ring1

/-- The actual original outer program consumes the same already retained six-source list. -/
private def outerProgram := IntegrationPrograms.polynomialProgram outerSource (.uniform 0 2)

/-- Every actual outer stage reads those same six original source samples. -/
private theorem outerSamples (stage : Nat) : outerProgram.geometric.sample stage =
    firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
      secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
      firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample :=
  (IntegrationPrograms.polynomialProgram_sample outerSource (.uniform 0 2) stage).trans outerSource_sample

/-- The original surviving six-source program equals the independent whole physical strip moment.

The original shared seam is canceled by its two actual oriented source
samples. The ambient integral is computed directly from the two external
profiles, and the common profile disappears by exact section additivity.
-/
example (stage : Nat) : outerProgram.geometric.sample stage =
    (⟨Sparse.horizontalStripMoment 0 1 firstPhysicalLeft outerPhysicalRight (PolynomialForm.exterior original), 0⟩ :
      Canonical) := by
  have outer := (outerSamples stage).trans (PolynomialForm.Pullback.integral_sewn seam firstUnit secondUnit
    firstExpressions secondExpressions original firstBoundary secondBoundary).symm
  have first := (IntegrationPrograms.polynomialProgram_sample firstSource firstPolicy stage).trans
    firstBoundary.source_sample
  have second := (IntegrationPrograms.polynomialProgram_sample secondSource secondPolicy stage).trans
    secondBoundary.source_sample
  calc
    _ = firstBoundary.integral + secondBoundary.integral := outer
    _ = firstProgram.geometric.sample stage + secondProgram.geometric.sample stage := congrArg₂ (· + ·)
      first.symm second.symm
    _ = _ := by
      rw [firstProgram_strip, secondProgram_strip]
      exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
        (Sparse.horizontalStripMoment_add 0 1 firstPhysicalLeft firstPhysicalRight outerPhysicalRight
          (PolynomialForm.exterior original))

/-- The derived original seam comparison consumes all three already stored actual program outputs. -/
private def outputComparison :=
  PolynomialForm.Pullback.outputs_sewn seam firstUnit secondUnit firstExpressions secondExpressions original
    firstBoundary secondBoundary firstPolicy secondPolicy firstProgram secondProgram rfl rfl
    outerProgram.geometric outerSamples

/-- Actual program addition realizes the original six-source outer program, with independently supplied partitions. -/
example : Equivalence.NamedEquivalent (CoherentNamed.add firstProgram.output secondProgram.output).name
    (CoherentNamed.ofApproximation outerProgram.geometric.toApproximation).name := outputComparison


namespace PatchFamily

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed)

open Purelib.Geometry.Plane.PolynomialForm.Pullback
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Gaussian.Norm.Sum
open Purelib.Riemann.Periods
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- The third original shear patch turns both parameter axes and shares the second patch's upper image edge. -/
private def thirdMap : RationalMap :=
  let first := Sparse.sub (Sparse.constant 2) (Sparse.atom 0)
  let second := Sparse.sub (Sparse.constant 2) (Sparse.atom 1)
  let denominator := Sparse.constant 1
  ⟨⟨Sparse.add first (Sparse.mul second second), denominator⟩, ⟨second, denominator⟩⟩

/-- The same third map retains its original literal unit denominators. -/
private theorem thirdUnit : thirdMap.UnitDenominators := ⟨rfl, rfl⟩

/-- The third original coordinate tables read their actual polynomial formulas. -/
private theorem third_eval (point : Point Rational) :
    thirdMap.eval point = ⟨2 - point.x + (2 - point.y) * (2 - point.y), 2 - point.y⟩ := by
  have first := thirdUnit.coordinate_eval point 0
  have second := thirdUnit.coordinate_eval point 1
  change (Sparse.add (Sparse.sub (Sparse.constant 2) (Sparse.atom 0))
    (Sparse.mul (Sparse.sub (Sparse.constant 2) (Sparse.atom 1))
      (Sparse.sub (Sparse.constant 2) (Sparse.atom 1)))).eval (Point.environment point) =
      (thirdMap.eval point).x at first
  change (Sparse.sub (Sparse.constant 2) (Sparse.atom 1)).eval (Point.environment point) =
    (thirdMap.eval point).y at second
  simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_mul,
    Sparse.eval_atom, Point.environment_zero, Point.environment_one] at first second
  exact Point.ext first.symm second.symm

/-- The third original map has its explicit rational inverse on every original point. -/
example (point : Point Rational) :
    thirdMap.eval ⟨2 + point.y * point.y - point.x, 2 - point.y⟩ = point := by
  rewrite [third_eval]
  apply Point.ext
  · change 2 - (2 + point.y * point.y - point.x) +
      (2 - (2 - point.y)) * (2 - (2 - point.y)) = point.x
    ring1
  · change 2 - (2 - point.y) = point.y
    ring1

/-- Retain the actual third first/second/Jacobian bank once. -/
private def thirdExpressions := RationalMap.Expressions.ofMap thirdMap

/-- Retain the third actual polynomial boundary cache with the same original varying one-form. -/
private def thirdBoundary :=
  let pulled := PolynomialForm.Pullback.coefficients thirdExpressions original
  PolynomialBoundary.ofPolynomials Box.unit (pulled 0) (pulled 1)

/-- Retain the actual third four-side source list before compiling its program. -/
private def thirdSource := thirdBoundary.source

/-- The third source uses its own original finite partition policy. -/
private def thirdPolicy : IntegrationPrograms.PartitionPolicy thirdSource := .uniform 2 1

/-- The original third program consumes its already stored source occurrences. -/
private def thirdProgram := IntegrationPrograms.polynomialProgram thirdSource thirdPolicy

/-- Adopt all three actual original maps, including the two pre-existing patch owners. -/
private def maps : VectorData RationalMap 3 := .cons firstMap (.cons secondMap (.cons thirdMap .nil))

/-- Keep the original unit boxes at their actual bounded patch indices. -/
private def boxes : VectorData Box 3 := .cons Box.unit (.cons Box.unit (.cons Box.unit .nil))

/-- Adopt the same three already retained original expression banks without rebuilding a map derivative. -/
private def expressions : Family.Expressions maps :=
  .cons firstExpressions (.cons secondExpressions (.cons thirdExpressions .nil))

/-- Adopt the original three cached boundary records at the same original map/expression indices. -/
private def boundaries : Family.Boundaries maps boxes expressions original :=
  .cons firstBoundary (.cons secondBoundary (.cons thirdBoundary .nil))

/-- Adopt the three actual original source lists, preserving the first two stored source owners. -/
private def sources : VectorData Source.PolynomialPath 3 :=
  .cons firstSource (.cons secondSource (.cons thirdSource .nil))

/-- Adopt the same original source policies at their actual cached source rows. -/
private def policies : Family.Policies sources := .cons firstPolicy (.cons secondPolicy (.cons thirdPolicy .nil))

/-- Adopt all three already stored cached programs without invoking any original program builder again. -/
private def programs : VectorData CachedProgram 3 :=
  .cons firstProgram (.cons secondProgram (.cons thirdProgram .nil))

/-- The three original bounded positions have their explicit finite alternatives. -/
private theorem position (index : Fin 3) : index = 0 ∨ index = 1 ∨ index = 2 := by
  have all : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  exact all index

/-- The same original source rows retain their original boundary construction identities. -/
private theorem sourcesOriginal : Family.SourcesOriginal boundaries sources := by
  intro index
  rcases position index with rfl | rfl | rfl <;> rfl

/-- Each actual retained map has its own original whole-plane polynomial domain evidence. -/
private theorem unit (index : Fin 3) : (maps.get index).UnitDenominators := by
  rcases position index with rfl | rfl | rfl
  · exact firstUnit
  · exact secondUnit
  · exact thirdUnit

/-- The same retained programs keep their original source/policy constructor provenance. -/
private theorem programsOriginal (index : Fin 3) : programs.get index =
    IntegrationPrograms.polynomialProgram (sources.get index) (policies.get index) := by
  rcases position index with rfl | rfl | rfl <;> rfl

/-- The second and third original coordinate restriction tables agree at their actual shared seam. -/
private theorem secondThird : secondMap.RightTopSeam Box.unit thirdMap Box.unit := by
  refine ⟨rfl, rfl, ?_⟩
  intro component
  have positions : component = 0 ∨ component = 1 := by
    have all : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
    exact all component
  rcases positions with rfl | rfl
  · change CoefficientwiseEqual ⟨[3, -1]⟩ ⟨[3, -1]⟩
    intro degree
    rfl
  · change CoefficientwiseEqual ⟨[1]⟩ ⟨[1]⟩
    intro degree
    rfl

/-- The actual two retained internal pair occurrences join three original patches. -/
private def seams : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

/-- The original exterior order traverses all eight surviving side occurrences of the three patches. -/
private def outer : List (Family.Occurrence 3) :=
  [(0, 0), (1, 3), (1, 0), (2, 3), (2, 0), (2, 1), (0, 2), (0, 3)]

/-- The existing constructive checker retains success or an indexed obstruction on the actual side inventory. -/
private def incidenceCheck := Permutation.certify (Family.occurrences 3) (outer ++ Family.paired seams)

/-- The actual finite checker succeeds on those same supplied source and target occurrence lists. -/
private theorem incidenceAccepted : incidenceCheck.isOk = true := by decide

/-- Adopt the original checker's success certificate without recomputing its occurrence extraction. -/
private def incidenceCertificate : Permutation.Certificate (Family.occurrences 3) (outer ++ Family.paired seams) :=
  match observed : incidenceCheck with
  | .ok certificate => certificate
  | .error _ => False.elim (by
      have accepted := incidenceAccepted
      rewrite [observed] at accepted
      cases accepted)

/-- The original retained checker certificate supplies the exact constructive side incidence. -/
private theorem incidence : Family.Incidence outer seams := incidenceCertificate.permutation

/-- Every actual listed internal pair has the genuine original coordinate-seam witness. -/
private theorem geometry (pair : Fin 3 × Fin 3) (member : pair ∈ seams) :
    (maps.get pair.1).RightTopSeam (boxes.get pair.1) (maps.get pair.2) (boxes.get pair.2) := by
  change pair ∈ [(0, 1), (1, 2)] at member
  rcases Membership.mem_cons.mp member with equal | member
  · cases equal
    exact seam
  · rcases Membership.mem_cons.mp member with equal | member
    · cases equal
      exact secondThird
    · cases member

/-- The outer source list reads the existing segment owners at all eight original exterior occurrences. -/
private def outerSource : Source.PolynomialPath := outer.map (Family.side sources sourcesOriginal)

/-- Build the original outer program only after its actual source occurrence cache has been retained. -/
private def outerProgram := IntegrationPrograms.polynomialProgram outerSource (.uniform 1 2)

/-- Every actual outer stage reads the same original eight cached source segments. -/
private theorem outerSamples (stage : Nat) : outerProgram.geometric.sample stage =
    Basic.gaussianSum (outer.map (fun occurrence => (Family.side sources sourcesOriginal occurrence).integralSample)) :=
  (IntegrationPrograms.polynomialProgram_sample outerSource (.uniform 1 2) stage).trans (by
    rewrite [Source.sourceSample_eq_gaussianSum]
    rfl)

/-- The finite source comparison adopts all three original cached programs and the stored outer view. -/
private def outputComparison := Family.outputs_outer boundaries sources sourcesOriginal unit outer seams incidence
  geometry policies programs programsOriginal outerProgram.geometric outerSamples

/-- The original signed target density on each mapped patch sews to the original outer source occurrences. -/
example : Purelib.Algebra.FiniteSum.Fin.sumFin (fun index =>
    (⟨Sparse.rectangleIntegral (boxes.get index)
      (PolynomialForm.Pullback.density (expressions.get index) (PolynomialForm.exterior original)), 0⟩ :
        Canonical)) =
    Basic.gaussianSum (outer.map (fun occurrence => (Family.side sources sourcesOriginal occurrence).integralSample)) :=
  Family.density_outer boundaries sources sourcesOriginal unit outer seams incidence geometry

/-- The original three program outputs sew operationally to the independently retained outer program. -/
example : Equivalence.NamedEquivalent (sumNamed (fun index => (programs.get index).output)).name
    (PeriodMatrix.geometricNamed outerProgram.geometric).name := outputComparison

end PatchFamily

end TestPurelib.Geometry.PolynomialGreen
