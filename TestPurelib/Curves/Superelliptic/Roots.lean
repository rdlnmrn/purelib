module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.DerivativeSeparation
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.RootIsolation.Newton.Restart.Separated.Preparation
import Purelib.RootIsolation.Power.Bounds
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation
import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic

open Purelib.RootIsolation.Power.Frame.Preparation

open Purelib
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Derivative
open Purelib.RootIsolation.Power.Frame

/-! # Superelliptic roots constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Riemann.Branches

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation.RootOwnerFrames

section

open Purelib.Approximation.Gaussian

section

open Purelib.RootIsolation

/-- The actual nonzero curve fibre constructs a complete original power-root frame with its retained sheet count. -/
private def curve_power_frame {sheets : Nat} (curve : Curve sheets) (point : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval point ≠ 0) :=
  Power.Frame.ofParameter nonzero curve.rootDegree curve.sheetsAtLeastTwo

/-- All original degree-one curve fibres retain their complete three-sheet occurrence frame. -/
private def linear_power_frame := curve_power_frame linearCurve.toCurve

/-- Degree two's original fibres construct the same complete three-sheet occurrence frame. -/
private def quadratic_power_frame := curve_power_frame quadraticCurve.toCurve

/-- Degree four's original fibres retain the same complete original occurrence-frame interface. -/
private def quartic_power_frame := curve_power_frame quarticCurve.toCurve

/-- Degree five's other coprime residue constructs the same original three-sheet occurrence frame. -/
private def quintic_power_frame := curve_power_frame quinticCurve.toCurve

/-- The same occurrence-frame interface also constructs the complete quadratic power-root family. -/
private def double_power_frame (parameter : Gaussian.Basic.Canonical) (nonzero : parameter ≠ 0) :=
  Power.Frame.ofParameter nonzero ⟨2, by decide⟩ (by decide)

/-- Classifying any retained original power-root occurrence returns its same original finite degree index. -/
private theorem power_frame_select_self {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} (frame : Power.Frame nonzero degree)
    (index : Fin degree.value) : (frame.select (frame.owners index)).index = index :=
  Power.Frame.select_self frame index

/-- Every original queried power-root track compares to the actual retained occurrence selected by the same frame. -/
private def power_frame_comparison {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} (frame : Power.Frame nonzero degree)
    (occurrence : RootIsolation.Power.Occurrence parameter degree)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (frame.select occurrence).equivalent.compare leftStart rightStart target positive

/-- Construct a stationary local power-root move from the same automatically retained original frame. -/
private def stationary_power_move (parameter : Gaussian.Basic.Canonical) (nonzero : parameter ≠ 0)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) :=
  let realized := Power.Frame.Realization.ofParameter nonzero degree atLeastTwo
  Power.Frame.Move.ofFrames atLeastTwo realized.2.val realized.2.val realized.separated (by
    intro index
    rw [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact (realized.2.val.owners index).2.initial.clearance.positive)

/-- The complete cubic frame constructs its local transport without a supplied row or matching. -/
private def stationary_cubic_move (parameter : Gaussian.Basic.Canonical) (nonzero : parameter ≠ 0) :=
  stationary_power_move parameter nonzero ⟨3, by decide⟩ (by decide)

/-- The quadratic root frame consumes the same original-owner local transport constructor. -/
private def stationary_double_move (parameter : Gaussian.Basic.Canonical) (nonzero : parameter ≠ 0) :=
  stationary_power_move parameter nonzero ⟨2, by decide⟩ (by decide)

/-- Local power-root transport keeps each original source occurrence and its same original initial box. -/
private theorem power_move_ownership {source target : Gaussian.Basic.Canonical}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0} {degree : Nat.Positive.RootDegree}
    {first : Power.Frame sourceNonzero degree}
    {last : Power.Frame targetNonzero degree}
    (move : Power.Frame.Move first last) (index : Fin degree.value) :
    (move.row index).original = first.owners index ∧
      (move.row index).continued.2.initial.box = (move.row index).original.2.initial.box :=
  ⟨(move.row index).original_eq, (move.row index).initial_eq⟩

/-- Every stored target index belongs to the actual continued root program's retained target-frame classification. -/
private theorem power_move_matching {source target : Gaussian.Basic.Canonical}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0} {degree : Nat.Positive.RootDegree}
    {first : Power.Frame sourceNonzero degree}
    {last : Power.Frame targetNonzero degree}
    (move : Power.Frame.Move first last) (index : Fin degree.value) :
    move.matching.forward index = (move.row index).selected.index ∧
      move.matching.backward (move.matching.forward index) = index :=
  ⟨move.matching_forward index, move.matching.backward_forward index⟩

/-- A retained local transport returns whole-program comparisons for its actual continued roots. -/
private def power_move_comparison {source target : Gaussian.Basic.Canonical}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0} {degree : Nat.Positive.RootDegree}
    {first : Power.Frame sourceNonzero degree}
    {last : Power.Frame targetNonzero degree}
    (move : Power.Frame.Move first last) (index : Fin degree.value)
    (leftStart rightStart : Nat) (targetBound : Fraction.Rational) (positive : 0 < targetBound) :=
  (move.row index).selected.equivalent.compare leftStart rightStart targetBound positive

/-- Construct all prepared root programs from one retained original fibre frame and its same original support. -/
private def prepared_power_roots
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (point : Gaussian.Basic.Canonical) (nonzero : polynomial.eval point ≠ 0) :
    (original : Power.Frame.Realization (polynomial.eval point) degree) ×
      (prepared : Power.Frame.Preparation original.2.val
        (Power.Frame.preparationSeparation nonzero degree)) × Power.Frame.Preparation.Realization prepared :=
  let original := Power.Frame.Realization.ofParameter nonzero degree atLeastTwo
  let prepared := Power.Frame.Preparation.ofFrame original.2.val original.supported
  ⟨original, prepared, prepared.realize atLeastTwo⟩

/-- Genus zero constructs the complete prepared cubic fibre without supplied radius or movement evidence. -/
private def linear_prepared_roots := prepared_power_roots linearCurve.polynomial
  linearCurve.toCurve.rootDegree linearCurve.toCurve.sheetsAtLeastTwo

/-- Degree two automatically prepares its same original complete three-sheet root frame. -/
private def quadratic_prepared_roots := prepared_power_roots quadraticCurve.polynomial
  quadraticCurve.toCurve.rootDegree quadraticCurve.toCurve.sheetsAtLeastTwo

/-- Degree four's original fibre constructs all prepared roots with one common positive boundary margin. -/
private def quartic_prepared_roots := prepared_power_roots quarticCurve.polynomial
  quarticCurve.toCurve.rootDegree quarticCurve.toCurve.sheetsAtLeastTwo

/-- Degree five constructs the same complete original-owner preparation in the other coprime residue class. -/
private def quintic_prepared_roots := prepared_power_roots quinticCurve.polynomial
  quinticCurve.toCurve.rootDegree quinticCurve.toCurve.sheetsAtLeastTwo

/-- The original quartic double cover shares the prepared-root constructor at root degree two. -/
private def quartic_double_prepared_roots := prepared_power_roots quarticDoubleCurve.polynomial
  ⟨2, by decide⟩ (by decide)

/-- The retained winding witness belongs strictly to both the original owner and its same prepared root box. -/
private theorem prepared_root_ownership {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {frame : Power.Frame nonzero degree}
    {ambient : Rational.Box}
    {separation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient}
    {prepared : Power.Frame.Preparation frame separation} (realized : Power.Frame.Preparation.Realization prepared)
    (index : Fin degree.value) :
    (prepared.owner index).source.box.StrictInterior (frame.owners index).2.initial.box ∧
      (prepared.owner index).source.box.StrictInterior (realized.row index).continued.val.2.initial.box ∧
      (realized.row index).continued.val.2.initial.clearance.bound = realized.bound := by
  have strict := (prepared.owner index).source_strict_prepared
  rewrite [← realized.row_box index] at strict
  exact ⟨(prepared.owner index).source_strict_original, strict, realized.row_bound index⟩

/-- Prepared roots return actual whole-program comparisons to their same original retained sheet indices. -/
private def prepared_root_comparison {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {frame : Power.Frame nonzero degree}
    {ambient : Rational.Box}
    {separation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient}
    {prepared : Power.Frame.Preparation frame separation} (realized : Power.Frame.Preparation.Realization prepared)
    (index : Fin degree.value) (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (realized.row index).agreement.compare leftStart rightStart target positive

/-- The complete prepared frame keeps its same stored root tracks, common margin and original owner separation. -/
private theorem prepared_frame_geometry {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {frame : Power.Frame nonzero degree} {ambient : Rational.Box}
    {separation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient}
    {prepared : Power.Frame.Preparation frame separation} (realized : Power.Frame.Preparation.Realization prepared)
    (separated : Power.Frame.InitialSeparated frame) (index : Fin degree.value) :
    Power.Frame.InitialSeparated realized.toFrame ∧
      (realized.toFrame.owners index).2.initial.clearance.bound = realized.bound ∧
      (realized.toFrame.select (realized.toFrame.owners index)).index = index :=
  ⟨realized.toFrame_separated separated, realized.toFrame_bound index, Power.Frame.select_self _ index⟩

/-- The actual prepared cubic or quadratic frame constructs finite matching from its one retained positive margin. -/
private def prepared_frame_move {parameter target : Gaussian.Basic.Canonical}
    {nonzero : parameter ≠ 0} {targetNonzero : target ≠ 0} {degree : Nat.Positive.RootDegree}
    {frame : Power.Frame nonzero degree} {ambient : Rational.Box}
    {separation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient}
    {prepared : Power.Frame.Preparation frame separation} (realized : Power.Frame.Preparation.Realization prepared)
    (atLeastTwo : 2 ≤ degree.value) (separated : Power.Frame.InitialSeparated frame)
    (last : Power.Frame targetNonzero degree)
    (small : Gaussian.Norm.Basic.normSq (parameter - target) < realized.bound) :=
  realized.move atLeastTwo separated last small

/-- Stored prepared boxes read their actual coordinate centres with the same original common radius. -/
private theorem prepared_root_box_center {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {degree : Nat.Positive.RootDegree} {frame : Power.Frame nonzero degree} {ambient : Rational.Box}
    {separation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient}
    {prepared : Power.Frame.Preparation frame separation} (realized : Power.Frame.Preparation.Realization prepared)
    (index : Fin degree.value) :
    (realized.toFrame.owners index).2.initial.box =
      Rational.Box.Square.Centered.Affine.centeredSquare (realized.center index) prepared.radius
        prepared.radius_positive.le := realized.toFrame_box index

/-- Actual local transport rows bound the matched cached root centres by three common radii. -/
private theorem prepared_move_centers {parameter target : Gaussian.Basic.Canonical}
    {nonzero : parameter ≠ 0} {targetNonzero : target ≠ 0} {degree : Nat.Positive.RootDegree}
    {frame : Power.Frame nonzero degree} {lastFrame : Power.Frame targetNonzero degree}
    {ambient targetAmbient : Rational.Box}
    {separation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) ambient}
    {targetSeparation : Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial target degree) targetAmbient}
    {prepared : Power.Frame.Preparation frame separation}
    {lastPrepared : Power.Frame.Preparation lastFrame targetSeparation}
    (first : Power.Frame.Preparation.Realization prepared) (last : Power.Frame.Preparation.Realization lastPrepared)
    (sameRadius : prepared.radius = lastPrepared.radius) (move : Power.Frame.Move first.toFrame last.toFrame)
    (index : Fin degree.value) :
    (Rational.Box.Square.Centered.Affine.centeredSquare (first.center index) (3 * prepared.radius)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) prepared.radius_positive.le)).Contains
        (last.center (move.targetIndex index)) := first.move_centers_close last sameRadius move index

/-- Construct one common preparation budget from the actual original clear segment and displayed root degree. -/
private def segment_root_budget
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (degree : Nat.Positive.RootDegree)
    {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) :=
  Segment.Budget.ofSegment segment degree

/-- A whole clear segment automatically constructs its sampled fibres and consecutive power-frame transports. -/
private def segment_power_trace
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (degree : Nat.Positive.RootDegree)
    (atLeastTwo : 2 ≤ degree.value) {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) (within : segment.WithinAmbient) :=
  let budget := Segment.Budget.ofSegment segment degree
  let first : ClearSheetContinuation.Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let last : ClearSheetContinuation.Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let source := Segment.Budget.Fibre.ofEndpoint budget within atLeastTwo first
  budget.trace within atLeastTwo first last (by decide) source

/-- The retained whole-segment trace reaches its original endpoint and has exactly the computed dyadic edge count. -/
private theorem segment_trace_coverage
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {degree : Nat.Positive.RootDegree}
    {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
    (budget : Segment.Budget segment degree) (within : segment.WithinAmbient)
    (atLeastTwo : 2 ≤ degree.value)
    (first last : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : first.parameter ≤ last.parameter)
    (source : Segment.Budget.Fibre budget first) :
    (budget.trace within atLeastTwo first last ordered source).endpoint = last ∧
      (budget.trace within atLeastTwo first last ordered source).targets.length = 2 ^ budget.depth first last := by
  refine ⟨budget.trace_endpoint within atLeastTwo first last ordered source, ?_⟩
  rewrite [budget.trace_targets within atLeastTwo first last ordered source]
  exact ClearSheetContinuation.Subdivision.dyadicTargets_length _ first last

/-- Composing the stored actual edge matchings retains both inverse laws on the original sheet index type. -/
private theorem segment_trace_matching
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {degree : Nat.Positive.RootDegree}
    {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
    {budget : Segment.Budget segment degree}
    {first : ClearSheetContinuation.Subdivision.Endpoint}
    {source : Segment.Budget.Fibre budget first}
    (trace : Segment.Budget.Trace budget first source) (index : Fin degree.value) :
    trace.matching.backward (trace.matching.forward index) = index ∧
      trace.matching.forward (trace.matching.backward index) = index :=
  ⟨trace.matching.backward_forward index, trace.matching.forward_backward index⟩

/-- Construct all actual roots at a segment parameter using the same original retained budget and fibre frame. -/
private def segment_prepared_roots
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {degree : Nat.Positive.RootDegree}
    {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
    (budget : Segment.Budget segment degree) (within : segment.WithinAmbient)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) (atLeastTwo : 2 ≤ degree.value) :
    (original : Power.Frame.Realization (polynomial.eval (segment.pointAt parameter)) degree) ×
      Segment.Budget.Realization budget parameter inside original.2.val :=
  let original := Power.Frame.Realization.ofParameter (segment.pointAt_eval_ne_zero parameter inside) degree atLeastTwo
  ⟨original, budget.realize within parameter inside original.2.val original.supported atLeastTwo⟩

/-- Actual prepared roots at different segment parameters retain exactly one common radius and boundary margin. -/
private theorem segment_preparation_uniform
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {degree : Nat.Positive.RootDegree}
    {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish}
    {budget : Segment.Budget segment degree}
    {first last : Fraction.Rational} {firstInside : 0 ≤ first ∧ first ≤ 1} {lastInside : 0 ≤ last ∧ last ≤ 1}
    {firstNonzero : polynomial.eval (segment.pointAt first) ≠ 0}
    {lastNonzero : polynomial.eval (segment.pointAt last) ≠ 0}
    {firstFrame : Power.Frame firstNonzero degree} {lastFrame : Power.Frame lastNonzero degree}
    (left : Segment.Budget.Realization budget first firstInside firstFrame)
    (right : Segment.Budget.Realization budget last lastInside lastFrame) :
    left.prepared.radius = right.prepared.radius ∧ left.roots.bound = right.roots.bound :=
  ⟨left.radius_eq.trans right.radius_eq.symm, left.bound_eq.trans right.bound_eq.symm⟩

/-- The fixed root ambient keeps the same slope and Taylor budgets across distinct nonunit radicands. -/
private theorem power_bounds_change_radicand (degree : Nat.Positive.RootDegree) (ambient : Rational.Box) :
    Dense.Gaussian.Bounds.Box.denseLipschitzBound
      (Power.Gaussian.rootPolynomial (⟨1 / 16, 0⟩ : Gaussian.Basic.Canonical) degree) ambient =
        Dense.Gaussian.Bounds.Box.denseLipschitzBound
          (Power.Gaussian.rootPolynomial (⟨2, 0⟩ : Gaussian.Basic.Canonical) degree) ambient ∧
    Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial (⟨1 / 16, 0⟩ : Gaussian.Basic.Canonical) degree) ambient =
        Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
          (Power.Gaussian.rootPolynomial (⟨2, 0⟩ : Gaussian.Basic.Canonical) degree) ambient :=
  ⟨Power.Bounds.denseLipschitzBound_polynomial_eq _ _ degree ambient,
    Power.Bounds.denseTaylorRemainderBound_polynomial_eq _ _ degree ambient⟩

/-- Every actual clear segment supplies one uniform derivative margin for its original power-root degree. -/
private def segment_power_derivative_separation
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (degree : Nat.Positive.RootDegree) {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (rootAmbient : Rational.Box) (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :=
  Power.Gaussian.DerivativeSeparation.ofClearSegment segment degree rootAmbient parameter inside

section

variable {segmentAmbient : Rational.Box} {segmentStart segmentFinish : Gaussian.Basic.Canonical}

/-- Genus zero constructs an automatic three-sheet trace over its complete original clear segment. -/
private def linear_segment_trace :=
  segment_power_trace linearCurve.polynomial linearCurve.toCurve.rootDegree (by decide)
    (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree two constructs the actual finite cubic frame chain without supplied movement certificates. -/
private def quadratic_segment_trace :=
  segment_power_trace quadraticCurve.polynomial quadraticCurve.toCurve.rootDegree (by decide)
    (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree four retains its original polynomial throughout the automatic whole-segment power-frame chain. -/
private def quartic_segment_trace :=
  segment_power_trace quarticCurve.polynomial quarticCurve.toCurve.rootDegree (by decide)
    (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree five's other coprime residue uses the same automatic finite cubic edge tracer. -/
private def quintic_segment_trace :=
  segment_power_trace quinticCurve.polynomial quinticCurve.toCurve.rootDegree (by decide)
    (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- The original quartic double cover constructs the shared automatic two-sheet edge tracer. -/
private def quartic_double_segment_trace := segment_power_trace quarticDoubleCurve.polynomial ⟨2, by decide⟩ (by decide)
  (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Genus zero constructs one positive budget over its whole actual clear segment. -/
private def linear_segment_budget := segment_root_budget linearCurve.polynomial linearCurve.toCurve.rootDegree
  (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree two retains one common cubic-root budget for every actual radicand of a clear segment. -/
private def quadratic_segment_budget := segment_root_budget quadraticCurve.polynomial quadraticCurve.toCurve.rootDegree
  (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree four constructs the same whole-segment budget from its original polynomial and cubic root degree. -/
private def quartic_segment_budget := segment_root_budget quarticCurve.polynomial quarticCurve.toCurve.rootDegree
  (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree five uses the same common cubic-root budgets in the other coprime residue class. -/
private def quintic_segment_budget := segment_root_budget quinticCurve.polynomial quinticCurve.toCurve.rootDegree
  (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- The original quartic double cover constructs the same whole-segment root budget at degree two. -/
private def quartic_double_segment_budget := segment_root_budget quarticDoubleCurve.polynomial ⟨2, by decide⟩
  (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Genus zero has the same positive derivative margin throughout every retained clear affine segment. -/
private def linear_segment_derivative_separation := segment_power_derivative_separation linearCurve.polynomial
  linearCurve.toCurve.rootDegree (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree two's actual polynomial segment supplies the whole-segment three-sheet derivative certificate. -/
private def quadratic_segment_derivative_separation := segment_power_derivative_separation quadraticCurve.polynomial
  quadraticCurve.toCurve.rootDegree (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree four retains its original polynomial and displayed cubic degree in every segment certificate. -/
private def quartic_segment_derivative_separation := segment_power_derivative_separation quarticCurve.polynomial
  quarticCurve.toCurve.rootDegree (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- Degree five's other coprime residue uses the same uniform power-family segment margin. -/
private def quintic_segment_derivative_separation := segment_power_derivative_separation quinticCurve.polynomial
  quinticCurve.toCurve.rootDegree (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

/-- The original quartic double cover uses the same retained-segment constructor at root degree two. -/
private def quartic_double_segment_derivative_separation := segment_power_derivative_separation
  quarticDoubleCurve.polynomial ⟨2, by decide⟩
    (ambient := segmentAmbient) (start := segmentStart) (finish := segmentFinish)

end

open Purelib.Polynomial.Power.Gaussian in
/-- Different actual segment parameters retain exactly the same residual threshold and derivative margin. -/
private theorem segment_derivative_uniform
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient rootAmbient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) (degree : Nat.Positive.RootDegree)
    (first last : Fraction.Rational) (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    (DerivativeSeparation.ofClearSegment segment degree rootAmbient first firstInside).threshold =
      (DerivativeSeparation.ofClearSegment segment degree rootAmbient last lastInside).threshold ∧
    (DerivativeSeparation.ofClearSegment segment degree rootAmbient first firstInside).margin =
      (DerivativeSeparation.ofClearSegment segment degree rootAmbient last lastInside).margin :=
  ⟨(DerivativeSeparation.ofClearSegment_threshold segment degree rootAmbient first firstInside).trans
      (DerivativeSeparation.ofClearSegment_threshold segment degree rootAmbient last lastInside).symm,
    (DerivativeSeparation.ofClearSegment_margin segment degree rootAmbient first firstInside).trans
      (DerivativeSeparation.ofClearSegment_margin segment degree rootAmbient last lastInside).symm⟩

/-- A small nonunit radicand constructs a positive cubic derivative certificate without a unit-norm assumption. -/
private def small_radicand_derivative_separation (ambient : Rational.Box) :=
  Power.Gaussian.DerivativeSeparation.parameterDerivativeSeparation
    (parameter := (⟨1 / 16, 0⟩ : Gaussian.Basic.Canonical)) (1 / 256)
    (by
      rw [show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256]
      decide)
    (by
      rw [show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256,
        show (16 : Fraction.Rational) = Fraction.Cast.fromInt 16 from Fraction.Cast.natCast_eq_fromInt 16]
      decide)
    ⟨3, by decide⟩ ambient

/-- A small nonunit cubic radicand retains its computed quarter-bound threshold and clipped positive margin. -/
private theorem small_radicand_derivative_bounds (ambient : Rational.Box) :
    (small_radicand_derivative_separation ambient).threshold = 1 / 1024 ∧
      (small_radicand_derivative_separation ambient).margin = 1 / 1024 := by
  constructor
  · change (1 / 256 : Fraction.Rational) / 4 = 1 / 1024
    rw [show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256,
      show (1024 : Fraction.Rational) = Fraction.Cast.fromInt 1024 from Fraction.Cast.natCast_eq_fromInt 1024]
    decide
  · change min (1 / 8 : Fraction.Rational) ((1 / 256 : Fraction.Rational) / 4) = 1 / 1024
    rw [show (256 : Fraction.Rational) = Fraction.Cast.fromInt 256 from Fraction.Cast.natCast_eq_fromInt 256,
      show (1024 : Fraction.Rational) = Fraction.Cast.fromInt 1024 from Fraction.Cast.natCast_eq_fromInt 1024]
    decide

end

end

end TestPurelib.Curves.Superelliptic.Inputs
