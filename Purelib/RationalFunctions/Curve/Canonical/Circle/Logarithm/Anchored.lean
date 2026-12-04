module

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Reanchor
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
public import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Tactic.Ring

/-!
# Original circle reanchoring and source primitive edges

Each target is a point on the same original supplied circle at the actual
restored parameter. Its original source branch output becomes the next
chart correction. The exact fractional point relation proves the local
guard and reduced input; supplied source stages retain their own cells.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitiveEdge)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Gaussian

/-- Scaling the restored original circle point by its inverse anchor gives the actual unit-circle point. -/
theorem scaled_point (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (denominator : 1 - anchor * time ≠ 0) :
    ((circle base).point anchor)⁻¹ * (circle base).point ((anchor + time) / (1 - anchor * time)) =
      (circle 1).point time := by
  rw [Parameter.point_restore_base base anchor time denominator, ← Gaussian.Basic.mul_assoc,
    Gaussian.Basic.Canonical.inv_mul_cancel _ (point_nonzero base baseNonzero anchor), Gaussian.Basic.one_mul]

/-- The actual reanchored original circle target retains the nonzero Cayley denominator. -/
theorem denominator (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) :
    ((circle base).point anchor)⁻¹ * (circle base).point ((anchor + time) / (1 - anchor * time)) + 1 ≠ 0 := by
  rw [scaled_point base baseNonzero anchor time guard]
  exact point_add_one_nonzero time

/-- The actual Cayley quotient of the restored original circle point is its same imaginary relative parameter. -/
theorem reduced (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) :
    ((((circle base).point anchor)⁻¹ * (circle base).point ((anchor + time) / (1 - anchor * time))) - 1) /
      ((((circle base).point anchor)⁻¹ * (circle base).point ((anchor + time) / (1 - anchor * time))) + 1) =
        (⟨0, time⟩ : Canonical) := by
  rw [scaled_point base baseNonzero anchor time guard]
  exact cayley_coordinate time

/-- Reanchor the original supplied branch at its actual restored circle point using the proved local source domain. -/
@[expose] def reanchor (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor))) :
    Chart.Anchored.AnchoredChart
      (CoherentNamed.Coherence.exact ((circle base).point ((anchor + time) / (1 - anchor * time)))) :=
  source.reanchorExact (point_nonzero base baseNonzero anchor) _ (denominator base baseNonzero anchor time guard)
    (by rw [reduced base baseNonzero anchor time guard]; exact bound)

/-- The original reanchored chart reads the actual imaginary relative parameter from its own reduced-input owner. -/
theorem reanchor_reduced (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor))) :
    Reconstruction.exactReducedValue ((circle base).point ((anchor + time) / (1 - anchor * time)))
      (reanchor base baseNonzero anchor time guard bound source).chart = (⟨0, time⟩ : Canonical) :=
  reduced base baseNonzero anchor time guard

/-- Circle reanchoring retains the supplied actual branch output as its correction name. -/
theorem reanchor_correction (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor))) :
    (reanchor base baseNonzero anchor time guard bound source).chart.correction = source.output.name := rfl

/-- Adopt the same original reanchored branch at a supplied equal original target parameter. -/
def reanchorAt (base : Canonical) (baseNonzero : base ≠ 0) (anchor time target : Rational)
    (target_eq : (anchor + time) / (1 - anchor * time) = target)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor))) :
    Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point target)) :=
  target_eq ▸ reanchor base baseNonzero anchor time guard bound source

/-- Adopting an equal original target parameter retains the actual reduced source coordinate. -/
theorem reanchorAt_reduced (base : Canonical) (baseNonzero : base ≠ 0) (anchor time target : Rational)
    (target_eq : (anchor + time) / (1 - anchor * time) = target)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor))) :
    Reconstruction.exactReducedValue ((circle base).point target)
      (reanchorAt base baseNonzero anchor time target target_eq guard bound source).chart =
        (⟨0, time⟩ : Canonical) := by
  cases target_eq
  exact reanchor_reduced base baseNonzero anchor time guard bound source

/-- Equal-parameter adoption preserves the exact original correction name. -/
theorem reanchorAt_correction (base : Canonical) (baseNonzero : base ≠ 0) (anchor time target : Rational)
    (target_eq : (anchor + time) / (1 - anchor * time) = target)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor))) :
    (reanchorAt base baseNonzero anchor time target target_eq guard bound source).chart.correction =
      source.output.name := by
  cases target_eq
  rfl

/-- Construct the genuine original source-program primitive edge for this same restored circle target.

The original coordinate and finite stage family remain supplied inputs. The
result adopts their actual cells while retaining both original anchored
endpoint outputs and the source correction. -/
def edge (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor)))
    (terminal : Chart.Anchored.AnchoredChart
      (CoherentNamed.Coherence.exact ((circle base).point ((anchor + time) / (1 - anchor * time)))))
    (terminal_eq : terminal = reanchor base baseNonzero anchor time guard bound source)
    {coordinate : Spatial.Coordinate 0
      (Reconstruction.exactReducedValue ((circle base).point ((anchor + time) / (1 - anchor * time))) terminal.chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) :
    PrimitiveEdge source.output terminal.output :=
  source.reanchorExactEdge (point_nonzero base baseNonzero anchor) _
    (denominator base baseNonzero anchor time guard)
    (by rw [reduced base baseNonzero anchor time guard]; exact bound) terminal terminal_eq stages

/-- The original circle source edge adopts the same supplied target chart and source-stage cells. -/
theorem edge_model (base : Canonical) (baseNonzero : base ≠ 0) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor)))
    (terminal : Chart.Anchored.AnchoredChart
      (CoherentNamed.Coherence.exact ((circle base).point ((anchor + time) / (1 - anchor * time)))))
    (terminal_eq : terminal = reanchor base baseNonzero anchor time guard bound source)
    {coordinate : Spatial.Coordinate 0
      (Reconstruction.exactReducedValue ((circle base).point ((anchor + time) / (1 - anchor * time))) terminal.chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) (depth : Nat) :
    (edge base baseNonzero anchor time guard bound source terminal terminal_eq stages).program.model depth =
      (stages depth).path := by
  have sameProgram := source.reanchorExactEdge_program
    (point_nonzero base baseNonzero anchor) _ (denominator base baseNonzero anchor time guard)
    (by rw [reduced base baseNonzero anchor time guard]; exact bound) terminal terminal_eq stages
  exact congrArg (fun program : RefinementProgram => program.model depth) sameProgram

/-- Adopt the genuine original primitive edge and supplied target at an equal original target parameter. -/
def edgeAt (base : Canonical) (baseNonzero : base ≠ 0) (anchor time target : Rational)
    (target_eq : (anchor + time) / (1 - anchor * time) = target)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor)))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point target)))
    (terminal_eq : terminal = reanchorAt base baseNonzero anchor time target target_eq guard bound source)
    {coordinate : Spatial.Coordinate 0 (Reconstruction.exactReducedValue ((circle base).point target) terminal.chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) :
    PrimitiveEdge source.output terminal.output := by
  cases target_eq
  exact edge base baseNonzero anchor time guard bound source terminal terminal_eq stages

/-- Equal-parameter primitive-edge adoption preserves the supplied target and source cells. -/
theorem edgeAt_model (base : Canonical) (baseNonzero : base ≠ 0) (anchor time target : Rational)
    (target_eq : (anchor + time) / (1 - anchor * time) = target)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point anchor)))
    (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point target)))
    (terminal_eq : terminal = reanchorAt base baseNonzero anchor time target target_eq guard bound source)
    {coordinate : Spatial.Coordinate 0 (Reconstruction.exactReducedValue ((circle base).point target) terminal.chart)}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth) (depth : Nat) :
    (edgeAt base baseNonzero anchor time target target_eq guard bound source terminal terminal_eq stages).program.model
      depth = (stages depth).path := by
  cases target_eq
  exact edge_model base baseNonzero anchor time guard bound source terminal terminal_eq stages depth

/-- Read the original circle tangent under the actual restoring map and its original quotient-rule Jacobian. -/
@[expose] def restoredTurning (base : Canonical) (differential : RationalCurve.Differential (circle base))
    (anchor time : Rational) : Rational :=
    Differential.eta
      (⟨((circle base).point ((anchor + time) / (1 - anchor * time))).re,
        ((circle base).point ((anchor + time) / (1 - anchor * time))).im⟩ : Pair Rational 1)
      ⟨(differential.tangent ((anchor + time) / (1 - anchor * time))).re,
        (differential.tangent ((anchor + time) / (1 - anchor * time))).im⟩ *
      ((Parameter.restore anchor).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re

/-- The same supplied original circle differential pulls back to the original kernel under the actual restoring map.

The retained quotient tangent and the original rational map's actual
derivative both occur in the identity. Their denominator domains and the
original nonzero circle base are explicit. -/
theorem restored_eta (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) :
    restoredTurning base differential anchor time =
        (kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re := by
  dsimp only [restoredTurning]
  rw [turning_pullback base baseNonzero differential, Parameter.restore_derivative anchor time guard, kernel_eval]
  change (2 / (1 + ((anchor + time) / (1 - anchor * time)) ^ 2)) *
    ((1 + anchor ^ 2) / (1 - anchor * time) ^ 2) = 2 / (1 + time ^ 2)
  rw [Rat.Fraction.Field.mul_comm]
  exact Parameter.kernel_restore anchor time guard

/-- The actual source derivative admits that same original restored-circle differential with its actual Jacobian. -/
theorem source_restored_eta {first last : Canonical} {coordinate : Spatial.Coordinate first last} {depth : Nat}
    (stage : Local.Primitive.Stage coordinate depth) (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (anchor time : Rational)
    (guard : 1 - anchor * time ≠ 0) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9) :
    Gaussian.Norm.Basic.normSq
      (stage.derivative.eval (⟨0, time⟩ : Canonical) * Gaussian.Constants.imaginaryUnit -
        (⟨0, restoredTurning base differential anchor time⟩ : Canonical)) ≤
      quarterRadius 9 depth := by
  rw [restored_eta base baseNonzero differential anchor time guard, kernel_eval]
  change Gaussian.Norm.Basic.normSq
    (stage.derivative.eval (⟨0, time⟩ : Canonical) * Gaussian.Constants.imaginaryUnit -
      (⟨0, 2 / (1 + time ^ 2)⟩ : Canonical)) ≤ quarterRadius 9 depth
  rw [← cayley_differential time]
  have factor : stage.derivative.eval (⟨0, time⟩ : Canonical) * Gaussian.Constants.imaginaryUnit -
      (2 / (1 - (⟨0, time⟩ : Canonical) ^ 2)) * Gaussian.Constants.imaginaryUnit =
    (stage.derivative.eval (⟨0, time⟩ : Canonical) - 2 / (1 - (⟨0, time⟩ : Canonical) ^ 2)) *
      Gaussian.Constants.imaginaryUnit := by ring1
  rw [factor, Gaussian.Norm.Basic.normSq_mul,
    show Gaussian.Norm.Basic.normSq Gaussian.Constants.imaginaryUnit = (1 : Rational) by decide,
    Rat.Fraction.Field.mul_one_direct]
  exact stage.derivative_error_le bound

/-- The actual retained source cell admits the same original restored-circle tangent with both parameter Jacobians.

The original reduced endpoints identify the source cell's actual affine
coordinate. The restoring denominator and reduced-disk bound are required
at its actual current point; endpoint evidence alone is not substituted. -/
theorem source_cell_restored_eta {first last : Canonical} {coordinate : Spatial.Coordinate first last} {depth : Nat}
    (stage : Local.Primitive.Stage coordinate depth) (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (anchor start stop parameter : Rational)
    (start_eq : first = ⟨0, start⟩) (stop_eq : last = ⟨0, stop⟩)
    (guard : 1 - anchor * (start + parameter * (stop - start)) ≠ 0)
    (bound : Gaussian.Norm.Basic.normSq (⟨0, start + parameter * (stop - start)⟩ : Canonical) ≤ 1 / 9) :
    Gaussian.Norm.Basic.normSq
      (stage.pullback.model.displacement *
        Evaluation.eval stage.pullback.model.polynomial
          (Gaussian.Cast.Path.ofCoordinate parameter) -
        (⟨0, (stop - start) * restoredTurning base differential anchor
          (start + parameter * (stop - start))⟩ : Canonical)) ≤
      (stop - start) ^ 2 * quarterRadius 9 depth := by
  have actualPoint : first + Gaussian.Cast.Path.ofCoordinate parameter * (last - first) =
      (⟨0, start + parameter * (stop - start)⟩ : Canonical) := by
    rw [start_eq, stop_eq]
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  have value := stage.pullback.eval_local (Gaussian.Cast.Path.ofCoordinate parameter)
  rw [actualPoint] at value
  have displacement : stage.pullback.model.displacement = (⟨0, stop - start⟩ : Canonical) := by
    rw [stage.pullback.displacement_eq, coordinate.displacement_eq, start_eq, stop_eq]
    apply Gaussian.Basic.ext
    · exact show (0 : Rational) - 0 = 0 by decide
    · rfl
  have admission := source_restored_eta stage base baseNonzero differential anchor
    (start + parameter * (stop - start)) guard bound
  rw [restored_eta base baseNonzero differential anchor _ guard, kernel_eval] at admission
  rw [value, displacement, restored_eta base baseNonzero differential anchor _ guard, kernel_eval]
  change Gaussian.Norm.Basic.normSq
    ((⟨0, stop - start⟩ : Canonical) * stage.derivative.eval (⟨0, start + parameter * (stop - start)⟩ : Canonical) -
      (⟨0, (stop - start) * (2 / (1 + (start + parameter * (stop - start)) ^ 2))⟩ : Canonical)) ≤ _
  have factor : (⟨0, stop - start⟩ : Canonical) *
        stage.derivative.eval (⟨0, start + parameter * (stop - start)⟩ : Canonical) -
      (⟨0, (stop - start) * (2 / (1 + (start + parameter * (stop - start)) ^ 2))⟩ : Canonical) =
      Gaussian.Scale.scale (stop - start)
        (stage.derivative.eval (⟨0, start + parameter * (stop - start)⟩ : Canonical) *
          Gaussian.Constants.imaginaryUnit -
          (⟨0, 2 / (1 + (start + parameter * (stop - start)) ^ 2)⟩ : Canonical)) := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Constants.imaginaryUnit] <;> ring1
  rw [factor, Gaussian.Scale.normSq_scale]
  exact Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct admission
    (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct (stop - start))

/-- A signed original source cell admits its restored-circle differential under its actual guard.

The reduced endpoint may have either sign. Its original disk certificate
extends along the retained affine coordinate; the restoring denominator is
required at the actual point, independently of the endpoint's sign.
-/
theorem source_cell_restored_eta_guarded {first last : Canonical} {coordinate : Spatial.Coordinate first last}
    {depth : Nat} (stage : Local.Primitive.Stage coordinate depth) (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (anchor stop parameter : Rational)
    (start_eq : first = 0) (stop_eq : last = ⟨0, stop⟩)
    (guard : 1 - anchor * (parameter * stop) ≠ 0)
    (finishBound : Gaussian.Norm.Basic.normSq last ≤ 1 / 9)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      Gaussian.Norm.Basic.normSq
        (stage.pullback.model.displacement *
          Evaluation.eval stage.pullback.model.polynomial
            (Gaussian.Cast.Path.ofCoordinate parameter) -
          (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical)) ≤
        stage.pullback.model.weightedAllowance := by
  have actualPoint : Geometry.Rational.Affine.line first (last - first) parameter =
      (⟨0, parameter * stop⟩ : Canonical) := by
    rw [start_eq, stop_eq]
    apply Gaussian.Basic.ext <;>
      simp only [Geometry.Rational.Affine.line, Gaussian.Cast.Path.ofCoordinate,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1
  have startBound : Gaussian.Norm.Basic.normSq first ≤ 1 / 9 := by
    rw [start_eq]
    decide
  have pointBound := Geometry.Rational.Affine.normSq_line_le startBound finishBound lower upper
  rw [actualPoint] at pointBound
  have scalar : (0 : Rational) + parameter * (stop - 0) = parameter * stop := by ring1
  have admission := source_cell_restored_eta stage base baseNonzero differential anchor 0 stop parameter
    start_eq stop_eq (scalar.symm ▸ guard) (scalar.symm ▸ pointBound)
  rw [scalar, show stop - (0 : Rational) = stop by ring1] at admission
  have allowance : stage.pullback.model.weightedAllowance = stop ^ 2 * quarterRadius 9 depth := by
    rw [stage.pullback.weightedAllowance_eq, start_eq, stop_eq, Gaussian.Basic.sub_zero]
    change (0 * 0 + stop * stop) * quarterRadius 9 depth = _
    ring1
  exact ⟨Parameter.restore_defined anchor _ guard, allowance.symm ▸ admission⟩

/-- Every point of a guarded original source cell admits the supplied restored-circle differential.

The original endpoint disk bound extends along its actual retained affine
coordinate. Unit-interval parameter bounds prove the restoring denominator
throughout the cell, and the error is paid by that same cell's allowance.
-/
theorem source_cell_restored_eta_unit {first last : Canonical} {coordinate : Spatial.Coordinate first last}
    {depth : Nat} (stage : Local.Primitive.Stage coordinate depth) (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (anchor stop parameter : Rational)
    (start_eq : first = 0) (stop_eq : last = ⟨0, stop⟩)
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (finishBound : Gaussian.Norm.Basic.normSq last ≤ 1 / 9)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      Gaussian.Norm.Basic.normSq
        (stage.pullback.model.displacement *
          Evaluation.eval stage.pullback.model.polynomial
            (Gaussian.Cast.Path.ofCoordinate parameter) -
          (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical)) ≤
        stage.pullback.model.weightedAllowance := by
  have relativeUpper : parameter * stop ≤ 1 / 3 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct upper stopLower).trans
      (by simpa only [Rat.Fraction.Field.one_mul] using stopUpper)
  have positive := Parameter.restore_denominator_pos anchorLower anchorUpper relativeUpper
  have guard : 1 - anchor * (parameter * stop) ≠ 0 := by
    intro zero
    exact (lt_irrefl (0 : Rational)) (zero ▸ positive)
  exact source_cell_restored_eta_guarded stage base baseNonzero differential anchor stop parameter
    start_eq stop_eq guard finishBound lower upper

/-- Whole-cell differential admission of an original source program under one restoring chart.

This proposition retains the original program and supplied circle
differential. Unlike a single local observation, it quantifies over every
actual model cell and its whole unit parameter interval, with that cell's
own weighted allowance and the original restoring-map domain.
-/
abbrev RestoredAdmission {base : Canonical} (differential : RationalCurve.Differential (circle base))
    (program : RefinementProgram) (anchor stop : Rational) : Prop :=
  ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 →
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial
            (Gaussian.Cast.Path.ofCoordinate parameter) -
            (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical)) ≤
          cell.weightedAllowance

/-- Supplied original source stages transfer signed whole-cell admission to their retained program models.

The stage family, reduced endpoint, program and circle differential remain
the original inputs. The actual restoring guard is required throughout
the unit cell; no ordering or positivity is imposed on its signed endpoint.
-/
theorem admission_of_stages {finish : Canonical} {coordinate : Spatial.Coordinate 0 finish}
    (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (program : RefinementProgram)
    (models : ∀ depth, program.model depth = (stages depth).path)
    (base : Canonical) (baseNonzero : base ≠ 0) (differential : RationalCurve.Differential (circle base))
    (anchor stop : Rational) (finish_eq : finish = ⟨0, stop⟩)
    (guard : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 → 1 - anchor * (parameter * stop) ≠ 0)
    (finishBound : Gaussian.Norm.Basic.normSq finish ≤ 1 / 9) :
    RestoredAdmission differential program anchor stop := by
  intro depth parameter lower upper
  have admission := source_cell_restored_eta_guarded (stages depth) base baseNonzero differential anchor stop
    parameter rfl finish_eq (guard parameter lower upper) finishBound lower upper
  refine ⟨admission.1, ?_⟩
  intro cell member
  rw [models depth] at member
  change cell ∈ [(stages depth).pullback.model] at member
  cases member with
  | head => exact admission.2
  | tail _ absent => cases absent

/-- The original retained cells admit real restored-circle turning with their actual domains and weighted allowances.

The supplied differential, program and restoring window remain indices.
This is the exact real-coefficient whole-cell view obtained from genuine
minus-imaginary-unit source scaling, with no replacement model or payment.
-/
abbrev RealRestoredAdmission {base : Canonical} (differential : RationalCurve.Differential (circle base))
    (program : RefinementProgram) (anchor stop : Rational) : Prop :=
  ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 →
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Gaussian.Cast.Path.ofCoordinate parameter) -
            (⟨stop * restoredTurning base differential anchor (parameter * stop), 0⟩ : Canonical)) ≤
          cell.weightedAllowance

/-- Scaling the actual original source models retains the differential pullback with its scaled target and payment.

This is integrand linearity on the same original restoring chart and curve,
not geometric path reversal. Every actual scaled model cell comes from its
retained original occurrence, including that cell's original allowance. -/
theorem restored_admission_scaled {base : Canonical} {differential : RationalCurve.Differential (circle base)}
    {program : RefinementProgram} {anchor stop : Rational}
    (admission : RestoredAdmission differential program anchor stop) (factor : Canonical)
    (depth : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ ((program.scale factor).model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Gaussian.Cast.Path.ofCoordinate parameter) -
            factor * (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical)) ≤
          cell.weightedAllowance := by
  have actual := admission depth parameter lower upper
  refine ⟨actual.1, ?_⟩
  intro cell member
  change cell ∈ ((program.model depth).cells.map (fun cell => cell.scale factor)) at member
  obtain ⟨original, originalMember, cellEq⟩ := Data.List.Map.mem_map.mp member
  cases cellEq
  have originalBound := actual.2 original originalMember
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at originalBound ⊢
  exact original.scale_weighted_error factor _ _ originalBound

/-- Actual minus-imaginary scaling admits the real turning coefficient on the same original model cells.

The retained program is the actual scaled program. Its own polynomial,
displacement and weighted allowance pay the real coefficient throughout
every original unit cell, with the same original restoring-domain witness.
-/
theorem restored_admission_real_scaled {base : Canonical}
    {differential : RationalCurve.Differential (circle base)}
    {program : RefinementProgram} {anchor stop : Rational}
    (admission : RestoredAdmission differential program anchor stop)
    (depth : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ ((program.scale (⟨0, -1⟩ : Canonical)).model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Gaussian.Cast.Path.ofCoordinate parameter) -
            (⟨stop * restoredTurning base differential anchor (parameter * stop), 0⟩ : Canonical)) ≤
          cell.weightedAllowance := by
  have actual := restored_admission_scaled admission (⟨0, -1⟩ : Canonical) depth parameter lower upper
  refine ⟨actual.1, ?_⟩
  intro cell member
  have paid := actual.2 cell member
  have reading (value : Rational) : (⟨0, -1⟩ : Canonical) * ⟨0, value⟩ = ⟨value, 0⟩ := by
    apply Gaussian.Basic.ext
    · change (0 : Rational) * 0 - (-1) * value = value
      ring1
    · change (0 : Rational) * value + (-1) * 0 = 0
      ring1
  rewrite [reading] at paid
  exact paid

/-- Exact multiplication by minus the imaginary unit reads the real turning form with unchanged original payment.

The original source program and every retained model cell remain unchanged.
Only its weighted value is acted on by this norm-one scalar; the original
restoring domain and weighted allowance are inherited pointwise.
-/
theorem restored_admission_real {base : Canonical} {differential : RationalCurve.Differential (circle base)}
    {program : RefinementProgram} {anchor stop : Rational}
    (admission : RestoredAdmission differential program anchor stop)
    (depth : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Gaussian.Norm.Basic.normSq
          ((-Gaussian.Constants.imaginaryUnit) *
            (cell.displacement * Evaluation.eval cell.polynomial
              (Gaussian.Cast.Path.ofCoordinate parameter)) -
            (⟨stop * restoredTurning base differential anchor (parameter * stop), 0⟩ : Canonical)) ≤
          cell.weightedAllowance := by
  have actual := admission depth parameter lower upper
  refine ⟨actual.1, ?_⟩
  intro cell member
  have bound := actual.2 cell member
  have target : (-Gaussian.Constants.imaginaryUnit) *
      (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical) =
        (⟨stop * restoredTurning base differential anchor (parameter * stop), 0⟩ : Canonical) := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.neg_re,
        Gaussian.Basic.neg_im, Gaussian.Constants.imaginaryUnit] <;> ring1
  have factor : (-Gaussian.Constants.imaginaryUnit) *
        (cell.displacement * Evaluation.eval cell.polynomial
          (Gaussian.Cast.Path.ofCoordinate parameter)) -
        (⟨stop * restoredTurning base differential anchor (parameter * stop), 0⟩ : Canonical) =
      (-Gaussian.Constants.imaginaryUnit) *
        (cell.displacement * Evaluation.eval cell.polynomial
          (Gaussian.Cast.Path.ofCoordinate parameter) -
          (⟨0, stop * restoredTurning base differential anchor (parameter * stop)⟩ : Canonical)) := by
    rw [← target]
    ring1
  rw [factor, Gaussian.Norm.Basic.normSq_mul,
    show Gaussian.Norm.Basic.normSq (-Gaussian.Constants.imaginaryUnit) = (1 : Rational) by decide,
    Rat.Fraction.Field.one_mul]
  exact bound

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

end
