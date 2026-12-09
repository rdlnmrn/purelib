module

public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track
public import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.RootIsolation.Power.Unit.Box.Residual
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Geometry.Rational.Box.Refinement

/-!
# Quantitative readings of the original unit-root moves

The original robust owner radius already pays the inverse Taylor budget.
Its boundary-independent residual bound gives the same derivative margin
at every displayed point. Actual source and transported cache readings
therefore have a movement bound with their original independent residual
allowances, without constructing another inverse family or moving a box.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Track

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Track
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian

/-- The actual source and original transported cached programs obey the same radicand movement estimate.

The source track is identified only by its original robust initial box.
The supplied transported track is the exact original legacy move track,
and both certified names retain their existing state caches. Independent
sample indices keep both original geometric residual allowances.
-/
theorem cached_samples_displacement_le
    {source target : Basic.Canonical}
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (targetTrack : {value : Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val) (sourceIndex targetIndex : Nat) :
    Norm.Basic.normSq (targetProgram.approximation.sample targetIndex -
      sourceProgram.approximation.sample sourceIndex) ≤
      128 * (Norm.Basic.normSq (target - source) +
        quarterRadius (CoherentRoot.residualScale (Power.Gaussian.rootPolynomial target degree)
          (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree))
          targetTrack.val) targetIndex +
        quarterRadius (CoherentRoot.residualScale (Power.Gaussian.rootPolynomial source degree)
          sourceAmbient sourceTrack) sourceIndex) := by
  let first := targetProgram.approximation.sample targetIndex
  let second := sourceProgram.approximation.sample sourceIndex
  let firstError := quarterRadius (CoherentRoot.residualScale (Power.Gaussian.rootPolynomial target degree)
    (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree))
    targetTrack.val) targetIndex
  let secondError := quarterRadius (CoherentRoot.residualScale (Power.Gaussian.rootPolynomial source degree)
    sourceAmbient sourceTrack) sourceIndex
  have secondInside := Eq.mp (congrArg (fun box : Box => box.Contains second) source_eq)
    (sourceProgram.sample_initial_inside sourceIndex)
  have targetRefines : targetTrack.val.initial.box.Refines
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index) := by
    have original :
        (unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index).initial.box.Refines
        (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
          sourceUnit degree atLeastTwo index) := by
      change (unitTransportedIsolatedState sourceUnit targetUnit degree atLeastTwo small index).box.Refines _
      exact Box.Refinement.StrictInterior.refines
        (unitTransportedIsolatedState_refines sourceUnit targetUnit degree atLeastTwo small index)
    exact Eq.mpr (congrArg (fun track => track.initial.box.Refines
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)) targetTrack.property) original
  have firstInside := targetRefines.contains (targetProgram.sample_initial_inside targetIndex)
  have firstResidual : Norm.Basic.normSq (first ^ degree.value - target) ≤ firstError := by
    have retained := Eq.mpr (congrArg (fun approximation : CoherentRoot.Approximation =>
      Norm.Basic.normSq ((Power.Gaussian.rootPolynomial target degree).eval
        (approximation.sample targetIndex)) ≤ firstError) targetProgram.approximation_eq)
      (targetProgram.residual targetIndex)
    exact Eq.mp (congrArg (fun value => Norm.Basic.normSq value ≤ firstError)
      (Power.Gaussian.rootPolynomial_eval target first degree)) retained
  have secondResidual : Norm.Basic.normSq (second ^ degree.value - source) ≤ secondError := by
    have retained := Eq.mpr (congrArg (fun approximation : CoherentRoot.Approximation =>
      Norm.Basic.normSq ((Power.Gaussian.rootPolynomial source degree).eval
        (approximation.sample sourceIndex)) ≤ secondError) sourceProgram.approximation_eq)
      (sourceProgram.residual sourceIndex)
    exact Eq.mp (congrArg (fun value => Norm.Basic.normSq value ≤ secondError)
      (Power.Gaussian.rootPolynomial_eval source second degree)) retained
  exact Power.Unit.Box.Residual.normSq_sub_le_radicand_and_residuals
    (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree atLeastTwo index
    firstInside secondInside firstResidual secondResidual

/-- Compute one cofinal floor paying the remaining movement allowance for the same cached legacy programs.

One original quarter-radius search pays the sum of their retained residual
scales. The initial-box and complete-track readbacks remain unchanged, and
every independently later pair differs by the original fixed radicand term
plus the requested positive allowance.
-/
def cached_samples_displacement_tail
    {source target : Basic.Canonical}
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (ownerIndex : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo ownerIndex)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (targetTrack : {value : Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small ownerIndex})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val) (start : Nat)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    {floor : Nat // start ≤ floor ∧ ∀ targetIndex sourceIndex, floor ≤ targetIndex → floor ≤ sourceIndex →
      Norm.Basic.normSq (targetProgram.approximation.sample targetIndex -
        sourceProgram.approximation.sample sourceIndex) < 128 * Norm.Basic.normSq (target - source) + epsilon} := by
  exact Equivalence.Comparison.quarterMovementFloor targetProgram.approximation sourceProgram.approximation
    (CoherentRoot.residualScale (Power.Gaussian.rootPolynomial target degree)
      (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree))
      targetTrack.val)
    (CoherentRoot.residualScale (Power.Gaussian.rootPolynomial source degree) sourceAmbient sourceTrack)
    128 (Norm.Basic.normSq (target - source))
    (CoherentRoot.residualScale_nonneg _ _ targetTrack.val)
    (CoherentRoot.residualScale_nonneg _ _ sourceTrack)
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 128) (Nat.zero_le 128))
    (fun targetIndex sourceIndex => cached_samples_displacement_le sourceUnit targetUnit degree atLeastTwo small
      ownerIndex sourceTrack source_eq sourceProgram targetTrack targetProgram sourceIndex targetIndex)
    start positive

/-- Compare the original moved and source root samples at independent requested clocks.

The same retained tracks and certified names supply both approximation
owners. One finite floor pays both starts and the residual allowance;
the displayed tolerance also retains the original radicand displacement.
-/
def cached_samples_displacement_comparison
    {source target : Basic.Canonical}
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (ownerIndex : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo ownerIndex)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (targetTrack : {value : Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small ownerIndex})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val) (targetStart sourceStart : Nat)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    Equivalence.Comparison targetProgram.approximation sourceProgram.approximation
      targetStart sourceStart (128 * Norm.Basic.normSq (target - source) + epsilon) := by
  let floor := cached_samples_displacement_tail sourceUnit targetUnit degree atLeastTwo small ownerIndex
    sourceTrack source_eq sourceProgram targetTrack targetProgram (max targetStart sourceStart) positive
  refine ⟨floor.val, floor.val,
    ((Nat.Order.le_max_left targetStart sourceStart).trans_eq
      (Nat.Order.max_eq_natMax targetStart sourceStart).symm).trans floor.property.1,
    ((Nat.Order.le_max_right targetStart sourceStart).trans_eq
      (Nat.Order.max_eq_natMax targetStart sourceStart).symm).trans floor.property.1, ?_⟩
  intro targetLater sourceLater targetOrder sourceOrder
  exact floor.property.2 targetLater sourceLater targetOrder sourceOrder

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Track
