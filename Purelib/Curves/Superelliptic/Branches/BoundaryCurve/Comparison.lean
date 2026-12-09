module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Geometry.Rational.Affine.Triangle.Comparison
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

import Purelib.Curves.Superelliptic.Branches.MeshCoords

import Purelib.Curves.Superelliptic.Branches.Holes.Overlap

import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap

import Purelib.Data.Rat.Geometric.QuarterRadius

import Purelib.Data.Nat.Order

import Purelib.Data.Rat.Fraction.Cast.Order

import Purelib.Data.Rat.Fraction.Cast

/-!
# Finite comparison of the original boundary endpoint samples

An actual comparison of both saved cap y programs transports back to the
same original geometric input streams. A positive signed margin selects
their finite comparison tolerance; both original starting stages and all
independent later samples remain in the retained Comparison certificate.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent NamedEquivalent)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- Equivalent retained cap-y programs compare their same original geometric input streams.

Both original preparations and the supplied named comparison are actual
values. Their y-channel readbacks transport that comparison to the saved
input programs without choosing sample stages or changing any request.
-/
public def inputs_equivalent {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {firstIndex lastIndex : Fin polygon.joinedReadings.length} {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (first : Preparation polygon firstIndex firstTime firstUnit)
    (last : Preparation polygon lastIndex lastTime lastUnit)
    (same : NamedEquivalent first.coordinate.image.2.name last.coordinate.image.2.name) :
    Equivalent (first.readings.overlap (row polygon firstIndex)).input.toApproximation
      (last.readings.overlap (row polygon lastIndex)).input.toApproximation := by
  let firstInput := (first.readings.overlap (row polygon firstIndex)).input
  let lastInput := (last.readings.overlap (row polygon lastIndex)).input
  have names : NamedEquivalent firstInput.toApproximation.toNamed lastInput.toApproximation.toNamed := by
    have original := same
    rewrite [Progressive.image_second, Progressive.image_second] at original
    exact original
  exact GeometricApproximation.equivalent_of_named firstInput lastInput names

/-- Removing a zero spatial term changes only the retained rational numerator. -/
private theorem zero_spatial_allowance (first last margin : Fraction.Rational) :
    16 * (0 + first + last) / margin = 16 * (first + last) / margin :=
  congrArg (fun reading : Fraction.Rational => 16 * (reading + last) / margin) (Fraction.Field.zero_add first)

/-- Two equally weighted rational residuals have their original doubled quotient scale. -/
private theorem doubled_residual_division (reading margin : Fraction.Rational) :
    16 * (reading + reading) / margin = (32 / margin) * reading := by
  have coefficient : (16 : Fraction.Rational) + 16 = 32 :=
    (congrArg₂ (fun first last : Fraction.Rational => first + last)
      (Fraction.Cast.natCast_eq_fromInt 16) (Fraction.Cast.natCast_eq_fromInt 16)).trans
      ((show Fraction.Cast.fromInt 16 + Fraction.Cast.fromInt 16 = Fraction.Cast.fromInt 32 by decide).trans
        (Fraction.Cast.natCast_eq_fromInt 32).symm)
  calc
    16 * (reading + reading) / margin = (16 * reading + 16 * reading) / margin :=
      congrArg (fun value : Fraction.Rational => value / margin) (Fraction.Field.left_distrib 16 reading reading)
    _ = (reading * 16 + reading * 16) / margin :=
      congrArg (fun value : Fraction.Rational => value / margin)
        (congrArg₂ (fun first last : Fraction.Rational => first + last)
          (Fraction.Field.mul_comm 16 reading) (Fraction.Field.mul_comm 16 reading))
    _ = (reading * (16 + 16)) / margin :=
      congrArg (fun value : Fraction.Rational => value / margin) (Fraction.Field.left_distrib reading 16 16).symm
    _ = (reading * 32) / margin :=
      congrArg (fun value : Fraction.Rational => reading * value / margin) coefficient
    _ = (32 * reading) / margin :=
      congrArg (fun value : Fraction.Rational => value / margin) (Fraction.Field.mul_comm reading 32)
    _ = (32 * reading) * margin⁻¹ := Fraction.Field.div_eq_mul_inv_direct _ _
    _ = (32 * margin⁻¹) * reading :=
      (Fraction.Field.mul_assoc 32 reading margin⁻¹).trans
        ((congrArg (fun value : Fraction.Rational => 32 * value) (Fraction.Field.mul_comm reading margin⁻¹)).trans
          (Fraction.Field.mul_assoc 32 margin⁻¹ reading).symm)
    _ = (32 / margin) * reading :=
      congrArg (fun value : Fraction.Rational => value * reading) (Fraction.Field.div_eq_mul_inv_direct 32 margin).symm

/-- Two original unit-scale quarter residuals give the same exact doubled-margin quarter allowance. -/
private theorem doubled_quarter_allowance (margin : Fraction.Rational) (stage : Nat) :
    16 * (quarterRadius 1 stage + quarterRadius 1 stage) / margin = quarterRadius (32 / margin) stage := by
  let power := (1 / 4 : Fraction.Rational) ^ stage
  have original : quarterRadius 1 stage = power :=
    (quarterRadius_eq_mul_pow 1 stage).trans (Fraction.Field.one_mul power)
  exact (congrArg (fun value : Fraction.Rational => 16 * (value + value) / margin) original).trans
    ((doubled_residual_division power margin).trans (quarterRadius_eq_mul_pow (32 / margin) stage).symm)

/-- Actual saved inputs at the same original edge time have one original geometric residual bound.

Each overlap keeps its own cofinal clamp and actual original source.
Equal time removes only the spatial term in the occurrence movement law;
the two independent residuals retain their original derivative margin.
-/
public theorem same_time_inputs_bound {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {index : Fin polygon.joinedReadings.length} {time : Fraction.Rational}
    {firstUnit : 0 ≤ time ∧ time ≤ 1} {lastUnit : 0 ≤ time ∧ time ≤ 1}
    (first : Preparation polygon index time firstUnit) (last : Preparation polygon index time lastUnit)
    (firstInput lastInput : GeometricApproximation)
    (first_eq : firstInput = (first.readings.overlap (row polygon index)).input)
    (last_eq : lastInput = (last.readings.overlap (row polygon index)).input) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (firstInput.sample stage - lastInput.sample stage) ≤
      quarterRadius ((32 : Fraction.Rational) /
        (boundary.occurrence (cycle.source (row polygon index)).position).derivativeMargin) stage := by
  let entry := row polygon index
  let occurrence := boundary.occurrence (cycle.source entry).position
  let firstOriginal := first.readings.samples entry
  let lastOriginal := last.readings.samples entry
  let firstOverlap := first.readings.overlap entry
  let lastOverlap := last.readings.overlap entry
  let firstStage := max firstOverlap.floor stage
  let lastStage := max lastOverlap.floor stage
  have firstSample : firstInput.sample stage = firstOriginal.geometric.sample firstStage :=
    (congrArg (fun input : GeometricApproximation => input.sample stage) first_eq).trans
      ((firstOverlap.input_sample stage).trans
        (congrArg (fun source : GeometricApproximation => source.sample firstStage) firstOverlap.source_eq))
  have lastSample : lastInput.sample stage = lastOriginal.geometric.sample lastStage :=
    (congrArg (fun input : GeometricApproximation => input.sample stage) last_eq).trans
      ((lastOverlap.input_sample stage).trans
        (congrArg (fun source : GeometricApproximation => source.sample lastStage) lastOverlap.source_eq))
  have movement : Gaussian.Norm.Basic.normSq
      (firstOriginal.geometric.sample firstStage - lastOriginal.geometric.sample lastStage) ≤
      16 * (occurrence.movementScale *
        (BoundaryCurve.parameter polygon index time - BoundaryCurve.parameter polygon index time) ^ 2 +
        quarterRadius 1 firstStage + quarterRadius 1 lastStage) / occurrence.derivativeMargin :=
    firstOriginal.movement_bound lastOriginal firstStage lastStage
  have spatialZero : occurrence.movementScale *
      (BoundaryCurve.parameter polygon index time - BoundaryCurve.parameter polygon index time) ^ 2 = 0 := by
    ring1
  have spatialReading := congrArg (fun spatial : Fraction.Rational =>
    16 * (spatial + quarterRadius 1 firstStage + quarterRadius 1 lastStage) / occurrence.derivativeMargin)
      spatialZero
  have noSpatial : Gaussian.Norm.Basic.normSq
      (firstOriginal.geometric.sample firstStage - lastOriginal.geometric.sample lastStage) ≤
      16 * (quarterRadius 1 firstStage + quarterRadius 1 lastStage) / occurrence.derivativeMargin :=
    movement.trans_eq (spatialReading.trans
      (zero_spatial_allowance (quarterRadius 1 firstStage) (quarterRadius 1 lastStage) occurrence.derivativeMargin))
  have firstResidual : quarterRadius 1 firstStage ≤ quarterRadius 1 stage :=
    quarterRadius_antitone (by decide) (Data.Nat.Order.le_max_right _ _)
  have lastResidual : quarterRadius 1 lastStage ≤ quarterRadius 1 stage :=
    quarterRadius_antitone (by decide) (Data.Nat.Order.le_max_right _ _)
  have paid := Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstResidual lastResidual)
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le) occurrence.derivativeMargin_positive
  have scalar : 16 * (quarterRadius 1 stage + quarterRadius 1 stage) / occurrence.derivativeMargin =
      quarterRadius ((32 : Fraction.Rational) / occurrence.derivativeMargin) stage :=
    doubled_quarter_allowance occurrence.derivativeMargin stage
  have sourceSamples := congrArg₂ (fun source target : Canonical =>
    Gaussian.Norm.Basic.normSq (source - target)) firstSample lastSample
  exact ((sourceSamples.trans_le noSpatial).trans paid).trans_eq scalar

/-- Same-time preparations give a finite comparison of their actual saved input streams.

The supplied original input values and their readback identities are
retained arguments. The owned geometric residual procedure chooses paid
independent later stages; no strip program or coordinate cache is produced.
-/
public def same_time_inputs_equivalent {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {index : Fin polygon.joinedReadings.length} {time : Fraction.Rational}
    {firstUnit : 0 ≤ time ∧ time ≤ 1} {lastUnit : 0 ≤ time ∧ time ≤ 1}
    (first : Preparation polygon index time firstUnit) (last : Preparation polygon index time lastUnit)
    (firstInput lastInput : GeometricApproximation)
    (first_eq : firstInput = (first.readings.overlap (row polygon index)).input)
    (last_eq : lastInput = (last.readings.overlap (row polygon index)).input) :
    Equivalent firstInput.toApproximation lastInput.toApproximation := by
  let occurrence := boundary.occurrence (cycle.source (row polygon index)).position
  let scale := (32 : Fraction.Rational) / occurrence.derivativeMargin
  have scaleNonnegative : 0 ≤ scale := (Field.div_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) occurrence.derivativeMargin_positive).le
  exact GeometricApproximation.equivalent_of_residual firstInput lastInput scale scaleNonnegative
    (same_time_inputs_bound first last firstInput lastInput first_eq last_eq)

/-- Compare two retained original input streams through their supplied actual cap-y comparison.

The two coordinates are actual values. Their original y-owner readbacks
transport the supplied named comparison to their own geometric streams;
no equality of independently sampled rational readings is inferred.
The margin and bound are supplied positive scalars retained by the query.
-/
public def compare_inputs {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {firstIndex lastIndex : Fin polygon.joinedReadings.length} {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (first : Preparation polygon firstIndex firstTime firstUnit)
    (last : Preparation polygon lastIndex lastTime lastUnit)
    (same : NamedEquivalent first.coordinate.image.2.name last.coordinate.image.2.name)
    (firstStart lastStart : Nat) (margin bound : Fraction.Rational)
    (marginPositive : 0 < margin) (boundPositive : 0 < bound) :
    Comparison (first.readings.overlap (row polygon firstIndex)).input.toApproximation
      (last.readings.overlap (row polygon lastIndex)).input.toApproximation
      firstStart lastStart (margin ^ 2 / bound) := by
  let equivalent := inputs_equivalent first last same
  exact equivalent.compare firstStart lastStart (margin ^ 2 / bound)
    (Field.div_pos_direct (Arithmetic.exact_rational_sq_pos marginPositive.ne') boundPositive)

/-- One retained original endpoint comparison preserves two outgoing determinant margins at all later stages.

Both readings have the same supplied origin and the same moved endpoint.
The actual Comparison keeps the separate stream indices. A single positive
uniform edge bound pays both original determinant stability estimates.
-/
public theorem compared_sides {path : ParameterPath overlaps requested} {polygon : Polygon path}
    {firstIndex lastIndex : Fin polygon.joinedReadings.length} {firstTime lastTime : Fraction.Rational}
    {firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1} {lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1}
    (first : Preparation polygon firstIndex firstTime firstUnit)
    (last : Preparation polygon lastIndex lastTime lastUnit)
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (comparison : Comparison (first.readings.overlap (row polygon firstIndex)).input.toApproximation
      (last.readings.overlap (row polygon lastIndex)).input.toApproximation
      firstStart lastStart (margin ^ 2 / bound))
    (marginNonnegative : 0 ≤ margin) (boundPositive : 0 < bound)
    (origin innerTarget outerTarget : Canonical)
    (innerBound : Gaussian.Norm.Basic.normSq (innerTarget - origin) ≤ bound)
    (outerBound : Gaussian.Norm.Basic.normSq (outerTarget - origin) ≤ bound)
    {firstStage lastStage : Nat}
    (firstLater : comparison.leftIndex ≤ firstStage) (lastLater : comparison.rightIndex ≤ lastStage)
    (innerMargin : 2 * margin < Affine.Triangle.determinant origin innerTarget
      ((last.readings.overlap (row polygon lastIndex)).input.sample lastStage))
    (outerMargin : 2 * margin < Affine.Triangle.determinant origin outerTarget
      ((last.readings.overlap (row polygon lastIndex)).input.sample lastStage)) :
    margin < Affine.Triangle.determinant origin innerTarget
        ((first.readings.overlap (row polygon firstIndex)).input.sample firstStage) ∧
      margin < Affine.Triangle.determinant origin outerTarget
        ((first.readings.overlap (row polygon firstIndex)).input.sample firstStage) := by
  let query := (first.readings.overlap (row polygon firstIndex)).input.sample firstStage
  let reference := (last.readings.overlap (row polygon lastIndex)).input.sample lastStage
  have close : Gaussian.Norm.Basic.normSq (query - reference) < margin ^ 2 / bound :=
    comparison.close firstLater lastLater
  exact Affine.Triangle.determinant_margins_of_close origin innerTarget outerTarget query reference
    marginNonnegative boundPositive innerBound outerBound close innerMargin outerMargin

end Preparation

namespace EndpointBank

/-- One positive scalar bounds both inner edges and all four retained input streams at their supplied join.

The two interior readings and the two endpoint readings are actual values
from the same retained bank and original polygon. Only their saved
squared-norm bounds are read; no program, sample or bank is produced.
-/
public def comparisonBound {path : ParameterPath overlaps requested} (polygon : Polygon path)
    (bank : EndpointBank polygon) (index next : Fin polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation polygon index u uUnit) (atV : Preparation polygon next v vUnit)
    (join incoming outgoing : Canonical) : Fraction.Rational :=
  let origin := Gaussian.Norm.Basic.normSq join
  let inner := max (Gaussian.Norm.Basic.normSq (incoming - join))
    (Gaussian.Norm.Basic.normSq (outgoing - join))
  let interior := max (2 * ((atU.readings.overlap (row polygon index)).input.centerBound + origin))
    (2 * ((atV.readings.overlap (row polygon next)).input.centerBound + origin))
  let endpoints := max (2 * (((bank.target index).readings.overlap (row polygon index)).input.centerBound + origin))
    (2 * (((bank.source next).readings.overlap (row polygon next)).input.centerBound + origin))
  1 + max inner (max interior endpoints)

/-- The same saved scalar bounds both inner differences and every independently indexed original input sample.

Each stream retains its own stage. The bound reads each stream's
original geometric center bound and uses the direct Gaussian difference
estimate; it does not identify samples from equivalent programs.
-/
public theorem comparisonBound_bounds {path : ParameterPath overlaps requested} (polygon : Polygon path)
    (bank : EndpointBank polygon) (index next : Fin polygon.joinedReadings.length)
    {u v : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atU : Preparation polygon index u uUnit) (atV : Preparation polygon next v vUnit)
    (join incoming outgoing : Canonical) :
    let bound := comparisonBound polygon bank index next atU atV join incoming outgoing
    0 < bound ∧ Gaussian.Norm.Basic.normSq (incoming - join) ≤ bound ∧
      Gaussian.Norm.Basic.normSq (outgoing - join) ≤ bound ∧
        (∀ stage, Gaussian.Norm.Basic.normSq
          ((atU.readings.overlap (row polygon index)).input.sample stage - join) ≤ bound) ∧
          (∀ stage, Gaussian.Norm.Basic.normSq
            ((atV.readings.overlap (row polygon next)).input.sample stage - join) ≤ bound) ∧
            (∀ stage, Gaussian.Norm.Basic.normSq
              (((bank.target index).readings.overlap (row polygon index)).input.sample stage - join) ≤ bound) ∧
              (∀ stage, Gaussian.Norm.Basic.normSq
                (((bank.source next).readings.overlap (row polygon next)).input.sample stage - join) ≤ bound) := by
  let firstInner := Gaussian.Norm.Basic.normSq (incoming - join)
  let lastInner := Gaussian.Norm.Basic.normSq (outgoing - join)
  let firstInterior := 2 * ((atU.readings.overlap (row polygon index)).input.centerBound +
    Gaussian.Norm.Basic.normSq join)
  let lastInterior := 2 * ((atV.readings.overlap (row polygon next)).input.centerBound +
    Gaussian.Norm.Basic.normSq join)
  let firstEndpoint := 2 * (((bank.target index).readings.overlap (row polygon index)).input.centerBound +
    Gaussian.Norm.Basic.normSq join)
  let lastEndpoint := 2 * (((bank.source next).readings.overlap (row polygon next)).input.centerBound +
    Gaussian.Norm.Basic.normSq join)
  let maximum := max (max firstInner lastInner)
    (max (max firstInterior lastInterior) (max firstEndpoint lastEndpoint))
  have innerMaximum : max firstInner lastInner ≤ maximum := Basic.le_max_left _ _
  have interiorMaximum : max firstInterior lastInterior ≤ maximum :=
    (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  have endpointMaximum : max firstEndpoint lastEndpoint ≤ maximum :=
    (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have maximumNonnegative : 0 ≤ maximum :=
    (Gaussian.Norm.Basic.normSq_nonneg (incoming - join)).trans
      ((Basic.le_max_left firstInner lastInner).trans innerMaximum)
  have maximumBound : maximum ≤ 1 + maximum := by
    exact (show maximum = 0 + maximum by ring1).trans_le
      (Arithmetic.add_le_add_right_direct (show (0 : Fraction.Rational) ≤ 1 by decide) maximum)
  have firstInnerBound : firstInner ≤ 1 + maximum :=
    ((Basic.le_max_left _ _).trans innerMaximum).trans maximumBound
  have lastInnerBound : lastInner ≤ 1 + maximum :=
    ((Basic.le_max_right _ _).trans innerMaximum).trans maximumBound
  have firstInteriorBound : firstInterior ≤ 1 + maximum :=
    ((Basic.le_max_left _ _).trans interiorMaximum).trans maximumBound
  have lastInteriorBound : lastInterior ≤ 1 + maximum :=
    ((Basic.le_max_right _ _).trans interiorMaximum).trans maximumBound
  have firstEndpointBound : firstEndpoint ≤ 1 + maximum :=
    ((Basic.le_max_left _ _).trans endpointMaximum).trans maximumBound
  have lastEndpointBound : lastEndpoint ≤ 1 + maximum :=
    ((Basic.le_max_right _ _).trans endpointMaximum).trans maximumBound
  have streamBound (input : GeometricApproximation) (stage : Nat) :
      Gaussian.Norm.Basic.normSq (input.sample stage - join) ≤
        2 * (input.centerBound + Gaussian.Norm.Basic.normSq join) :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (input.sample_bounded stage)
          (Basic.le_refl (Gaussian.Norm.Basic.normSq join))) (by decide))
  change 0 < 1 + maximum ∧ _
  exact ⟨Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) maximumNonnegative,
    firstInnerBound, lastInnerBound,
    fun stage => (streamBound _ stage).trans firstInteriorBound,
    fun stage => (streamBound _ stage).trans lastInteriorBound,
    fun stage => (streamBound _ stage).trans firstEndpointBound,
    fun stage => (streamBound _ stage).trans lastEndpointBound⟩

/-- A one-sided positive secant payment supplies half of its weaker signed margin.

The argument is one actual positive time-gap payment. At a zero gap this
operation is not used; the corresponding weak geometric margin is zero.
-/
public def sideMargin (payment : Fraction.Rational) : Fraction.Rational := payment / 160

/-- The one-sided margin is positive and pays exactly the same original secant amount. -/
public theorem sideMargin_paid {payment : Fraction.Rational} (positive : 0 < payment) :
    0 < sideMargin payment ∧ 160 * sideMargin payment = payment := by
  have scalePositive : (0 : Fraction.Rational) < 160 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 160) (by decide)
  constructor
  · exact Field.div_pos_direct positive scalePositive
  · change 160 * (payment / 160) = payment
    exact (Fraction.Field.mul_comm _ _).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne')

/-- The same retained endpoint programs and their original paid input-stream comparison.

This exact type view keeps both named channel comparisons and the original
sample comparison, including its distinct starting indices and scalar
tolerance. It introduces no new owner, data or comparison procedure.
-/
@[expose] public def SeamComparison {path : ParameterPath overlaps requested} (polygon : Polygon path)
    (bank : EndpointBank polygon) (index next : Fin polygon.joinedReadings.length)
    (firstStart lastStart : Nat) (margin bound : Fraction.Rational) : Type :=
  (NamedEquivalent (bank.target index).coordinate.image.1.name (bank.source next).coordinate.image.1.name ×
    NamedEquivalent (bank.target index).coordinate.image.2.name (bank.source next).coordinate.image.2.name) ×
  Comparison ((bank.target index).readings.overlap (row polygon index)).input.toApproximation
    ((bank.source next).readings.overlap (row polygon next)).input.toApproximation
    firstStart lastStart (margin ^ 2 / bound)

/-- Retain both actual cyclic endpoint-program comparisons and one paid input-sample comparison.

The supplied next position is the same original cyclic successor as its
scalar proof states. Both Preparation values are read from this identical
saved bank, and the original cyclicJoin consumes this bank and count once.
The result keeps both channel comparisons together with the original
Comparison, including its distinct later indices and complete tail law.
-/
public def compare_seam {path : ParameterPath overlaps requested} (polygon : Polygon path)
    (bank : EndpointBank polygon) (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (bank_eq : bank = ofPolygon polygon count count_eq) (embedded : polygon.Embedded)
    (index next : Fin polygon.joinedReadings.length)
    (next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index)
    (firstStart lastStart : Nat) (margin bound : Fraction.Rational)
    (marginPositive : 0 < margin) (boundPositive : 0 < bound) :
    SeamComparison polygon bank index next firstStart lastStart margin bound := by
  let original := cyclicJoin polygon bank count count_eq bank_eq embedded index
  let joined :=
    (original.1.transport rfl
        (congrArg (fun position => (bank.source position).coordinate.image.1.name) next_eq).symm,
      original.2.transport rfl
        (congrArg (fun position => (bank.source position).coordinate.image.2.name) next_eq).symm)
  let comparison := Preparation.compare_inputs (bank.target index) (bank.source next) joined.2
    firstStart lastStart margin bound marginPositive boundPositive
  exact ⟨joined, comparison⟩

end EndpointBank

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
