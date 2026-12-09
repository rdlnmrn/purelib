module

import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.Curve
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
public import Purelib.RationalFunctions.Curve.Cayley
public import Purelib.RationalFunctions.Curve.Logarithm
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Tactic.Ring

/-!
# A genuine nonlinear polynomial logarithm source path

The same retained original source stages for reduced endpoints zero and
one quarter are pulled back through q(t)=t²/4. The actual physical rational
curve (1+q)/(1-q) runs from 1 to 5/3 and has its original differential cache.
The source programs retain the same anchored endpoints, while actual chain
derivatives and finite FTC establish the new cells' full dz/z admission.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Retain the genuine nonlinear reduced polynomial with its original descending coefficients. -/
@[expose] public def reduced : DensePolynomial Canonical := ⟨[1 / 4, 0, 0]⟩

/-- Compute the genuine reduced derivative once from its original coefficient owner. -/
private def reducedDerivative := Dense.Derivative.derivative reduced

/-- The retained reduced polynomial reads exactly t²/4 at its original parameter. -/
private theorem reduced_eval (time : Rational) :
    reduced.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate ((1 / 4) * time * time) := by
  change ((0 * Gaussian.Cast.Path.ofCoordinate time + (1 / 4 : Canonical)) *
    Gaussian.Cast.Path.ofCoordinate time + 0) * Gaussian.Cast.Path.ofCoordinate time + 0 = _
  rw [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add, Gaussian.Basic.add_zero, Gaussian.Basic.add_zero]
  have quarter : (1 / 4 : Canonical) = coordinate (1 / 4) := by decide
  rw [quarter, coordinate_mul, coordinate_mul]
  rfl

/-- The same retained coefficient derivative reads exactly t/2. -/
private theorem derivative_eval (time : Rational) :
    reducedDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate ((1 / 2) * time) := by
  change (0 * Gaussian.Cast.Path.ofCoordinate time + (1 / 2 : Canonical)) *
    Gaussian.Cast.Path.ofCoordinate time + 0 = _
  rw [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add, Gaussian.Basic.add_zero]
  have half : (1 / 2 : Canonical) = coordinate (1 / 2) := by decide
  rw [half, coordinate_mul]
  rfl

/-- Every original unit parameter has a genuinely guarded reduced value. -/
private theorem guard (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Gaussian.Norm.Basic.normSq (reduced.eval (Gaussian.Cast.Path.ofCoordinate time)) ≤ 1 / 9 := by
  rw [reduced_eval]
  change ((1 / 4) * time * time) ^ 2 + 0 ^ 2 ≤ _
  have power := Arithmetic.pow_le_pow_direct lower upper 4
  have scale := Arithmetic.mul_le_mul_of_nonneg_right_direct power (by decide : (0 : Rational) ≤ 1 / 16)
  have identity : ((1 / 4 : Rational) * time * time) ^ 2 + 0 ^ 2 = time ^ 4 * (1 / 16) := by
    calc
      _ = time ^ 4 * ((1 / 4) * (1 / 4)) := by ring1
      _ = _ := by rw [show (1 / 4 : Rational) * (1 / 4) = 1 / 16 by decide]
  rw [identity]
  exact scale.trans (by decide)

/-- The actual retained reduced derivative has squared norm at most one quarter on the whole cell. -/
private theorem derivative_bound (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Gaussian.Norm.Basic.normSq (reducedDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) ≤ 1 / 4 := by
  rw [derivative_eval]
  change ((1 / 2) * time) ^ 2 + 0 ^ 2 ≤ _
  have power := Arithmetic.pow_le_pow_direct lower upper 2
  have scale := Arithmetic.mul_le_mul_of_nonneg_right_direct power (by decide : (0 : Rational) ≤ 1 / 4)
  have identity : ((1 / 2 : Rational) * time) ^ 2 + 0 ^ 2 = time ^ 2 * (1 / 4) := by
    calc
      _ = time ^ 2 * ((1 / 2) * (1 / 2)) := by ring1
      _ = _ := by rw [show (1 / 2 : Rational) * (1 / 2) = 1 / 4 by decide]
  rw [identity]
  exact scale

/-- Retain the actual original nonlinear rational curve. -/
@[expose] public def curve := Cayley.curve reduced

/-- Retain its genuine original numerator and denominator derivative caches once. -/
public def differential := Differential.ofCurve curve

/-- The actual nonlinear curve starts at the original unit anchor. -/
public theorem first_point : curve.point 0 = 1 := by
  change (Cayley.curve reduced).point _ = _
  rw [Cayley.point, reduced_eval]
  decide

/-- The actual nonlinear curve finishes at five thirds. -/
public theorem last_point : curve.point 1 = coordinate (5 / 3) := by
  change (Cayley.curve reduced).point _ = _
  rw [Cayley.point, reduced_eval]
  decide

/-- Adopt the original unit anchor through the actual first-point equality. -/
private def seed := Chart.Anchor.Unit.exactOneAnchor.castExact first_point.symm

/-- The original starting physical point is nonzero. -/
private theorem first_nonzero : curve.point 0 ≠ 0 := by rw [first_point]; decide

/-- The original reanchor denominator is nonzero at the actual endpoint. -/
private theorem endpoint_denominator : (curve.point 0)⁻¹ * curve.point 1 + 1 ≠ 0 := by
  rw [first_point, last_point]
  decide

/-- The actual original reanchor endpoint lies in the reduced source disk. -/
private theorem endpoint_bound : Gaussian.Norm.Basic.normSq
    (((curve.point 0)⁻¹ * curve.point 1 - 1) / ((curve.point 0)⁻¹ * curve.point 1 + 1)) ≤ 1 / 9 := by
  rw [first_point, last_point]
  decide

/-- Compute the original reanchored target chart once. -/
private def terminal := seed.reanchorExact first_nonzero (curve.point 1) endpoint_denominator endpoint_bound

/-- Retain the original starting branch and its actual output cache once. -/
public def source : BranchAt curve := BranchAt.ofChart 0 seed

/-- The original starting branch retains the exact unit anchor's output. -/
public theorem source_output : BranchAt.output source = Chart.Anchor.Unit.exactOneAnchor.output := by
  rw [BranchAt.output_eq]
  change (Chart.Anchor.Unit.exactOneAnchor.castExact first_point.symm).output = _
  exact Chart.Anchored.AnchoredChart.castExact_output _ _

/-- Retain the original terminal branch and its actual output cache once. -/
public def target : BranchAt curve := BranchAt.ofChart 1 terminal

/-- The supplied original nonlinear source branch retains its actual initial parameter. -/
public theorem source_time : source.time = 0 := by
  rw [source]
  rfl

/-- The supplied original nonlinear terminal branch retains its actual final parameter. -/
public theorem target_time : target.time = 1 := by
  rw [target]
  rfl

/-- The actual retained original target's reduced input is one quarter. -/
private theorem terminal_reduced : Reconstruction.exactReducedValue (curve.point 1) terminal.chart =
    coordinate (1 / 4) := by
  change ((curve.point 0)⁻¹ * curve.point 1 - 1) / ((curve.point 0)⁻¹ * curve.point 1 + 1) = _
  rw [first_point, last_point]
  decide

/-- Retain the original affine source coordinate used by the original reanchor program. -/
private def originalCoordinate := Spatial.Coordinate.build 0
  (Reconstruction.exactReducedValue (curve.point 1) terminal.chart)

/-- Retain each original source stage with its original value, derivative and affine cell. -/
private def originalStages depth := Local.Primitive.Stage.build originalCoordinate depth

/-- Retain the original anchored primitive edge over those exact original stages and endpoints. -/
public def originalEdge : PrimitiveEdge (BranchAt.output source) (BranchAt.output target) :=
  (seed.reanchorExactEdge first_nonzero (curve.point 1) endpoint_denominator endpoint_bound terminal rfl
    originalStages).castEndpoints (BranchAt.output_eq source).symm (BranchAt.output_eq target).symm

/-- The supplied original edge consumes those original source-stage samples literally. -/
private theorem original_samples (depth : Nat) : (originalStages depth).path.integralSample =
    (originalEdge.program.model depth).integralSample := by
  rewrite [originalEdge]
  rewrite (config := {transparency := .default})
    [PrimitiveEdge.castEndpoints_program, Chart.Anchored.AnchoredChart.reanchorExactEdge_program]
  rfl

/-- Every stage of the original affine reanchor program retains exactly one cell.

The witness is the original source stage's retained pullback model, before
the separate nonlinear parameter composition used by `cell`.
-/
public theorem original_edge_singleton (depth : Nat) :
    ∃ model, (originalEdge.program.model depth).cells = [model] := by
  rewrite [originalEdge]
  rewrite (config := {transparency := .default})
    [PrimitiveEdge.castEndpoints_program, Chart.Anchored.AnchoredChart.reanchorExactEdge_program]
  exact ⟨(originalStages depth).pullback.model, rfl⟩

/-- The supplied original affine source program admits its genuine reduced straight segment.

This reads the actual retained original stage cells. Its error statement
concerns the affine reduced source before nonlinear composition, and its
same original displacement pays the complete weighted source allowance.
-/
public theorem original_affine_error (depth : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (cell : Integration.Polynomial.Gaussian.Cell.Basic.CellModel)
    (member : cell ∈ (originalEdge.program.model depth).cells) :
    Gaussian.Norm.Basic.normSq (cell.displacement *
      Ascending.Gaussian.Evaluation.eval cell.polynomial (Gaussian.Cast.Path.ofCoordinate time) -
        coordinate (1 / 4) * (2 / (1 - (Geometry.Rational.Affine.line 0 (coordinate (1 / 4)) time) ^ 2))) ≤
      cell.weightedAllowance := by
  have model : originalEdge.program.model depth = (originalStages depth).path := by
    rewrite [originalEdge]
    rewrite (config := {transparency := .default})
      [PrimitiveEdge.castEndpoints_program, Chart.Anchored.AnchoredChart.reanchorExactEdge_program]
    rfl
  rw [model] at member
  change cell ∈ [(originalStages depth).pullback.model] at member
  cases member with
  | head =>
    have estimate := (originalStages depth).weighted_cell_differential_error_le (by decide)
      (Reconstruction.exactReducedValue_disk (curve.point 1) terminal.chart) time lower upper
    rw [Gaussian.Basic.sub_zero] at estimate
    have reading :
        Reconstruction.exactReducedValue (curve.point 1) terminal.chart *
          (2 / (1 - (Geometry.Rational.Affine.line 0
            (Reconstruction.exactReducedValue (curve.point 1) terminal.chart) time) ^ 2)) =
        coordinate (1 / 4) * (2 / (1 - (Geometry.Rational.Affine.line 0 (coordinate (1 / 4)) time) ^ 2)) :=
      congrArg (fun finish : Canonical => finish *
        (2 / (1 - (Geometry.Rational.Affine.line 0 finish time) ^ 2))) terminal_reduced
    have error_eq := congrArg (fun value : Canonical => Gaussian.Norm.Basic.normSq
      ((originalStages depth).pullback.model.displacement *
        Ascending.Gaussian.Evaluation.eval (originalStages depth).pullback.model.polynomial
          (Gaussian.Cast.Path.ofCoordinate time) - value)) reading
    exact error_eq.symm.le.trans estimate
  | tail _ absent => cases absent

/-- The nonlinear reduced curve starts at the same original source coordinate. -/
private theorem reduced_first : reduced.eval 0 = 0 := by
  have reading := reduced_eval 0
  exact reading

/-- The nonlinear reduced curve finishes at the same original retained target coordinate. -/
private theorem reduced_last : reduced.eval 1 =
    Reconstruction.exactReducedValue (curve.point 1) terminal.chart := by
  rw [terminal_reduced]
  exact reduced_eval 1

/-- Retain one original unit coordinate shared outside all nonlinear stage production. -/
private def unit := Spatial.Coordinate.build 0 1

/-- Compose each retained source stage with the same original nonlinear curve and derivative caches. -/
private def stages depth := Local.Primitive.Curve.Stage.build (originalStages depth)
  reduced reducedDerivative unit (1 / 4) (by decide)

/-- Derive the actual nonlinear primitive edge at the same original anchored endpoints. -/
private def edge := Local.Primitive.Curve.primitiveEdge originalEdge originalStages stages rfl
  reduced_first reduced_last (by decide) original_samples

/-- The nonlinear edge retains each supplied actual composed stage as its sole original cell. -/
private theorem edge_model (depth : Nat) : edge.program.model depth = (stages depth).path := by
  unfold edge
  erw [Local.Primitive.Curve.primitiveEdge_program, Local.Primitive.Curve.program_model]

/-- The original identity physical-parameter map uses its actual numerator and denominator tables. -/
public def map : RationalPolynomial :=
  ⟨Ascending.Rational.Basic.linear 0 1, Ascending.Rational.Basic.constant 1⟩

/-- The original identity map reads the same supplied Gaussian parameter. -/
public theorem map_eval (time : Rational) : map.eval (Gaussian.Cast.Path.ofCoordinate time) =
    Gaussian.Cast.Path.ofCoordinate time := by
  change (0 + Gaussian.Cast.Path.ofCoordinate time * (Gaussian.Scale.scale 1 1 +
    Gaussian.Cast.Path.ofCoordinate time * 0)) / (Gaussian.Scale.scale 1 1 +
    Gaussian.Cast.Path.ofCoordinate time * 0) = _
  have scale : Gaussian.Scale.scale 1 (1 : Canonical) = 1 := by decide
  rw [scale, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.mul_one,
    Gaussian.Basic.zero_add, Algebra.Field.ExplicitField.div_one]

/-- The identity map's actual quotient-rule derivative is one. -/
public theorem map_derivative (time : Rational) :
    map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 1 := by
  change ((Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) *
    (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) -
    (0 + Gaussian.Cast.Path.ofCoordinate time * (Gaussian.Scale.scale 1 1 +
      Gaussian.Cast.Path.ofCoordinate time * 0)) * 0) /
      ((Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) *
        (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0)) = _
  have scale : Gaussian.Scale.scale 1 (1 : Canonical) = 1 := by decide
  rw [scale, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.one_mul]
  rw [Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero, Algebra.Field.ExplicitField.div_one]

/-- The same original physical map covers the actual unit interval with its genuine Jacobian. -/
private theorem parameterization : Parameterization map source.time target.time := by
  refine ⟨by decide, ?_, ?_, map_eval 0, map_eval 1, ?_, ?_, ?_⟩
  · intro time _ _
    change Gaussian.Scale.scale 1 (1 : Canonical) + Gaussian.Cast.Path.ofCoordinate time * 0 ≠ 0
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    decide
  · intro time _ _
    rw [map_eval]
    rfl
  · intro time lower upper
    rw [map_eval]
    exact ⟨lower, upper⟩
  · intro time lower upper
    exact ⟨time, lower, upper, map_eval time⟩
  · intro time _ _
    rw [map_derivative]
    decide

/-- The genuine nonlinear source cells admit the actual original curve's full dz/z differential. -/
private theorem admission : Admission differential edge.program map := by
  intro depth time lower upper
  rw [map_eval]
  refine ⟨Cayley.defined reduced time (guard time lower upper),
    Cayley.nonzero reduced time (guard time lower upper), ?_⟩
  intro cell member
  rw [edge_model] at member
  change cell ∈ [(stages depth).pullback.model] at member
  cases member with
  | head =>
    rw [map_derivative, Gaussian.Basic.mul_one, (stages depth).cell_value,
      (stages depth).weightedAllowance]
    change Gaussian.Norm.Basic.normSq ((stages depth).derivative.eval (Gaussian.Cast.Path.ofCoordinate time) -
      differential.tangent time / (Cayley.curve reduced).point time) ≤ _
    have physical := Cayley.logarithmic_derivative reduced reducedDerivative rfl differential time
      (guard time lower upper)
    calc
      _ = Gaussian.Norm.Basic.normSq ((stages depth).derivative.eval (Gaussian.Cast.Path.ofCoordinate time) -
          (2 / (1 - (reduced.eval (Gaussian.Cast.Path.ofCoordinate time)) ^ 2)) *
            reducedDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) :=
        congrArg (fun value : Canonical => Gaussian.Norm.Basic.normSq
          ((stages depth).derivative.eval (Gaussian.Cast.Path.ofCoordinate time) - value)) physical
      _ ≤ _ := (stages depth).differential_error_le (Gaussian.Cast.Path.ofCoordinate time)
        (guard time lower upper) (derivative_bound time lower upper)
  | tail _ absent => cases absent

/-- Adopt the original physical map and derived edge with their actual full-cell source certificate. -/
public def cell : Cell differential source target := Cell.ofData differential source target
  (map, edge) ⟨parameterization, admission⟩

/-- The actual retained nonlinear cell adopts the same original identity parameter-map cache. -/
public theorem cell_map : Cell.map cell = map := by
  rw [cell]
  exact Cell.ofData_map _ _ _ _ _

/-- The actual physical cell retains the derived original-endpoint primitive edge literally. -/
example : Cell.primitive cell = edge := Cell.ofData_primitive _ _ _ _ _

/-- Each stage of the retained nonlinear cell's primitive has exactly one original cell.

The witness is the pullback model already retained by the composed stage; the
primitive edge and stage are the same ones used to construct `cell`.
-/
public theorem cell_primitive_singleton (depth : Nat) :
    ∃ model, ((Cell.primitive cell).program.model depth).cells = [model] := by
  rw [show Cell.primitive cell = edge from Cell.ofData_primitive _ _ _ _ _, edge_model]
  exact ⟨(stages depth).pullback.model, rfl⟩

/-- The whole nonlinear curve is zero excluding on its original unit interval. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : curve.point time ≠ 0 :=
  Cayley.nonzero reduced time (guard time lower upper)

/-- The actual nonlinear sample equality is derived from the original finite polynomial FTC. -/
example (depth : Nat) : (edge.program.model depth).integralSample =
    (originalEdge.program.model depth).integralSample := by
  rw [edge_model]
  exact Local.Primitive.Curve.samples originalStages stages rfl reduced_first reduced_last
    originalEdge.program original_samples depth

/-- The actual nonlinear original source output is the same original anchored endpoint difference. -/
example : Equivalence.NamedEquivalent edge.program.output.name
    (primitiveDifference (BranchAt.output source) (BranchAt.output target)).name := edge.integral_eq_difference

/-- The retained derivative is zero at the genuine nonlinear initial point. -/
example : reducedDerivative.eval 0 = 0 := derivative_eval 0

/-- The original quotient-rule physical tangent is zero at the nonlinear initial endpoint. -/
public theorem initial_tangent : differential.tangent 0 = 0 := by
  have reading := Cayley.tangent_cleared reduced reducedDerivative rfl differential 0 (guard 0 (by decide) (by decide))
  change differential.tangent 0 * (1 - reduced.eval 0) ^ 2 = 2 * reducedDerivative.eval 0 at reading
  have slope : reducedDerivative.eval 0 = 0 := derivative_eval 0
  rw [reduced_first, slope, Gaussian.Basic.sub_zero, show (1 : Canonical) ^ 2 = 1 by decide,
    Gaussian.Basic.mul_one, Gaussian.Basic.mul_zero] at reading
  exact reading

/-- The genuine nonlinear physical midpoint differs from the affine reduced-source midpoint. -/
example : curve.point (1 / 2) = coordinate (17 / 15) := by
  change (Cayley.curve reduced).point _ = _
  rw [Cayley.point, reduced_eval]
  decide

/-- The original rational identity map, with its displayed ascending tables. -/
private def identityQuotient : RationalPolynomial := ⟨⟨[0, 1]⟩, ⟨[1]⟩⟩

/-- The original closed unit interval used for the reduction. -/
private def identityInterval : Rat.Interval.Bounds := ⟨0, 1, by decide⟩

/-- The original denominator is nonzero at every real coordinate. -/
private theorem identity_defined (time : Rational) :
    identityQuotient.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  apply identityQuotient.defined_scalar time
  change (1 : Rational) + time * 0 ≠ 0
  rw [Fraction.Field.mul_zero_direct, add_zero]
  decide

/-- The original quotient reads the input coordinate. -/
private theorem identity_reading (time : Rational) :
    identityQuotient.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate time := by
  have nonzero : Polynomial.Ascending.Rational.Evaluation.scalarEval time identityQuotient.denominator ≠ 0 := by
    change (1 : Rational) + time * 0 ≠ 0
    rw [Fraction.Field.mul_zero_direct, add_zero]
    decide
  change identityQuotient.eval (⟨time, 0⟩ : Canonical) = coordinate time
  rw [identityQuotient.eval_scalar time nonzero]
  congr 1
  change ((0 : Rational) + time * (1 + time * 0)) / (1 + time * 0) = time
  rw [Fraction.Field.mul_zero_direct, add_zero, Fraction.Field.mul_one_direct,
    Fraction.Field.zero_add]
  have cancel := Fraction.Field.div_mul_cancel_of_ne time 1 (by decide)
  rw [Fraction.Field.mul_one_direct] at cancel
  exact cancel

/-- The actual original identity quotient has square at most one on its interval. -/
private theorem identity_bounded (time : Rational) (inside : identityInterval.Contains time) :
    (identityQuotient.eval (Gaussian.Cast.Path.ofCoordinate time)).re ^ 2 ≤ 1 := by
  rw [identity_reading]
  change time ^ 2 ≤ 1
  have bound := identityInterval.sq_le_squareBound inside
  have computed : identityInterval.squareBound = 1 := by decide
  rw [computed] at bound
  exact bound

/-- Construct the floor from the original quotient and its actual range proof. -/
private def identityFloor := identityQuotient.reducedFloor identityInterval 1
  (fun time _ => identity_defined time) identity_bounded

/-- The constructed reduced denominator has a positive whole-interval floor. -/
example : 0 < identityFloor.floor ∧ ∀ time, identityInterval.Contains time →
    identityFloor.floor ≤ identityFloor.result.qFactor.eval time ^ 2 :=
  ⟨identityFloor.positive, identityFloor.lower⟩

/-- The same constructed factors read the original quotient at each interval point. -/
example (time : Rational) (inside : identityInterval.Contains time) :
    (⟨identityFloor.result.pFactor.eval time / identityFloor.result.qFactor.eval time, 0⟩ : Canonical) =
      coordinate time :=
  (identityFloor.readback time inside).symm.trans (identity_reading time)

/-- The identity quotient with the original common factor `t² - 1/2`. -/
private def nonsquareQuotient : RationalPolynomial :=
  ⟨⟨[0, -1 / 2, 0, 1]⟩, ⟨[-1 / 2, 0, 1]⟩⟩

/-- The original denominator is nonzero at every rational parameter. -/
private theorem nonsquare_denominator (time : Rational) :
    Polynomial.Ascending.Rational.Evaluation.scalarEval time nonsquareQuotient.denominator ≠ 0 := by
  change (-1 / 2 : Rational) + time * (0 + time * (1 + time * 0)) ≠ 0
  have negativeHalf : (-1 / 2 : Rational) = -(1 / 2 : Rational) := by decide
  have reading : (-1 / 2 : Rational) + time * (0 + time * (1 + time * 0)) =
      time ^ 2 - 1 / 2 := by rw [negativeHalf]; ring1
  rw [reading]
  intro zero
  apply (Fraction.Square.inspect (1 / 2 : Rational)).not_square_of_missing (by decide +kernel) time
  calc
    time * time = (time ^ 2 - 1 / 2) + 1 / 2 := by ring1
    _ = 1 / 2 := by rw [zero]; ring1

/-- The displayed original denominator supplies the original quotient domain. -/
private theorem nonsquare_defined (time : Rational) :
    nonsquareQuotient.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  nonsquareQuotient.defined_scalar time (nonsquare_denominator time)

/-- The original quotient reads the parameter after cancelling its actual nonzero factor. -/
private theorem nonsquare_reading (time : Rational) :
    nonsquareQuotient.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate time := by
  change nonsquareQuotient.eval (⟨time, 0⟩ : Canonical) = coordinate time
  rw [nonsquareQuotient.eval_scalar time (nonsquare_denominator time)]
  congr 1
  change ((0 : Rational) + time * (-1 / 2 + time * (0 + time * (1 + time * 0)))) /
    (-1 / 2 + time * (0 + time * (1 + time * 0))) = time
  have factor : (-1 / 2 : Rational) + time * (0 + time * (1 + time * 0)) ≠ 0 :=
    nonsquare_denominator time
  have denominatorOne : (1 : Rational) ≠ 0 := by decide
  have equal := Fraction.Field.div_eq_div_of_cross_mul factor denominatorOne
    (show ((0 : Rational) + time * (-1 / 2 + time * (0 + time * (1 + time * 0)))) * 1 =
      time * (-1 / 2 + time * (0 + time * (1 + time * 0))) by ring1)
  have unit : time / 1 = time := by
    have cancel := Fraction.Field.div_mul_cancel_of_ne time 1 denominatorOne
    rw [Fraction.Field.mul_one_direct] at cancel
    exact cancel
  exact equal.trans unit

/-- The original quotient's retained unit-interval readings have a square bound of one. -/
private theorem nonsquare_bounded (time : Rational) (inside : identityInterval.Contains time) :
    (nonsquareQuotient.eval (Gaussian.Cast.Path.ofCoordinate time)).re ^ 2 ≤ 1 := by
  rw [nonsquare_reading]
  change time ^ 2 ≤ 1
  have bound := identityInterval.sq_le_squareBound inside
  have computed : identityInterval.squareBound = 1 := by decide
  rw [computed] at bound
  exact bound

/-- The original common-factor quotient supplies its own reduced-denominator floor. -/
private def nonsquareFloor := nonsquareQuotient.reducedFloor identityInterval 1
  (fun time _ => nonsquare_defined time) nonsquare_bounded

/-- The constructed floor and readback retain the original nonconstant quotient. -/
example (time : Rational) (inside : identityInterval.Contains time) :
    0 < nonsquareFloor.floor ∧
      nonsquareFloor.floor ≤ nonsquareFloor.result.qFactor.eval time ^ 2 ∧
      (⟨nonsquareFloor.result.pFactor.eval time / nonsquareFloor.result.qFactor.eval time, 0⟩ : Canonical) =
        coordinate time :=
  ⟨nonsquareFloor.positive, nonsquareFloor.lower time inside,
    (nonsquareFloor.readback time inside).symm.trans (nonsquare_reading time)⟩

end TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath
