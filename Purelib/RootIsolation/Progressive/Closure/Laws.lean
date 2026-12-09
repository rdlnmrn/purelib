module

public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.RootIsolation.Progressive.Chamber.State.Reading
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.State
import Purelib.Approximation.Gaussian.Process.Coherence.Basic
import Purelib.Approximation.Rational.Budget.Product
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Refinement
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Relation
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Transport.Coarse
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.Owner.Family.Basic
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Progressive.Chamber.Basic
import Purelib.RootIsolation.Progressive.Chamber.Continuation
import Purelib.RootIsolation.Progressive.Chamber.State
import Purelib.RootIsolation.Progressive.Extraction.Majorants
public import Purelib.RootIsolation.Progressive.Closure.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.Tactic.Ring
public import Purelib.RootIsolation.Progressive.Continuation.CCL.Output
import Purelib.Data.CCL.Progressive.Cursor.Image
import Purelib.Data.CCL.Transducer.Mode.Semantics
import Purelib.Geometry.Projective.Line.Basic
import Purelib.RootIsolation.Progressive.Continuation.Residual
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.RootIsolation.Progressive.Continuation.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Algebraic and coherence laws for progressive chamber closure outputs. -/

public section

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.RootIsolation.Progressive.Chamber.Basic (SimpleRootChamber)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Progressive.Closure.Basic
namespace EffectiveAlgebraicClosure

open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)

/-- A pairwise-separated reference-polynomial family cannot contain one more track than the reference degree. -/
theorem no_degree_succ_reference_family
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber)
    (family : Fin (reference.degree + 1) →
      Track.Basic.WindingOneTrack reference.polynomial
        (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox reference.polynomial))
    (pairwise : ∀ left right, left ≠ right →
      (family left).initial.box.Separated (family right).initial.box) : False := by
  have impossible := closure.referenceMaximality family pairwise
  omega

/-- The refined owner's anchor residual is bounded by its original-box Lipschitz coefficient times the requested
tolerance squared. -/
theorem refined_anchor_residual_le
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber)
    (history : closure.continuation.State) (index : Fin reference.degree)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :
    let next := closure.continuation.refine history epsilon positive
    normSq
        ((closure.continuation.table next).polynomial.eval
          (closure.continuation.box next index).anchor) ≤
      denseLipschitzBound
          (closure.continuation.table next).polynomial
          (closure.continuation.box closure.continuation.initial index) *
        epsilon ^ 2 :=
  closure.continuation.refinedAnchorResidual_le_requested history index epsilon
    positive

/-- After refining one closure history, every candidate encoded by its owner's running cursor
has residual bounded by the requested square radius and the retained polynomial's Lipschitz bound. -/
theorem refined_cursor_residual_le_requested {reference : CoefficientTable} {chamber : SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber) (history : closure.continuation.State) (index : Fin reference.degree)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) (count : Nat)
    {tail : Gaussian.Basic.Canonical} :
    let cont := closure.continuation
    let next := cont.refine history epsilon positive
    let cursor := (cont.rootCursorAt index next).request (epsilon ^ 2)
      (Fraction.Order.Arithmetic.pow_pos_direct positive 2) count
    CCL.Transducer.Mode.Semantics.SemanticMode.possible cursor.machine.mode tail →
      ∃ z, (cont.box next index).Contains z ∧
        (CCL.Progressive.Cursor.Image.Machine.image cursor.machine tail).Equivalent
          (Purelib.Geometry.Projective.Line.Proj.affine z) ∧
        normSq ((cont.table next).polynomial.eval z) ≤
          4 * (denseLipschitzBound (cont.table next).polynomial
            (cont.box cont.initial index) * epsilon ^ 2) := by
  intro cont next cursor possible
  obtain ⟨z, inside, represents, residual⟩ := cont.cursor_candidate_residual next index cursor possible
  refine ⟨z, inside, represents, residual.trans ?_⟩
  apply Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide +kernel)
  exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (cont.accurate history epsilon positive index)
    (denseLipschitzBound_pos _ _).le

/-- Every refined owner box has squared diagonal at most the requested tolerance squared. -/
theorem refined_boxes_accurate
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber)
    (history : closure.continuation.State) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) (index : Fin reference.degree) :
    (closure.continuation.box
      (closure.continuation.refine history epsilon positive) index).diagonalSq ≤
        epsilon ^ 2 :=
  closure.continuation.accurate history epsilon positive index

/-- Distinct original owner indices retain pairwise-separated boxes after refinement. -/
theorem refined_boxes_pairwiseSeparated
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber)
    (history : closure.continuation.State) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) (left right : Fin reference.degree)
    (different : left ≠ right) :
    (closure.continuation.box
        (closure.continuation.refine history epsilon positive) left).Separated
      (closure.continuation.box
        (closure.continuation.refine history epsilon positive) right) :=
  closure.continuation.pairwiseSeparated
    (closure.continuation.refine history epsilon positive) left right different

/-- Each refined owner box lies strictly inside its own preceding box. -/
theorem refined_boxes_strict
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber)
    (history : closure.continuation.State) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) (index : Fin reference.degree) :
    (closure.continuation.box
        (closure.continuation.refine history epsilon positive) index).StrictInterior
      (closure.continuation.box history index) :=
  closure.continuation.strict history epsilon positive index

section OperationalRootVanishing

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.State
open Purelib.Approximation.Gaussian.Process.Coherence.Basic
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable
  (AllowancesLt SameChannels)

/-- Horner evaluation of a finite list of coherent coefficient channels at a coherent Gaussian name. -/
@[expose] def evalCoeffStates : List CoefficientState → CoherentNamed → CoherentNamed → CoherentNamed
  | [], _, acc => acc
  | entry :: rest, z, acc =>
      evalCoeffStates rest z (CoherentNamed.add (CoherentNamed.mul acc z) entry.channel)

/-- Progressive operational evaluation of a monic coherent coefficient table at a coherent Gaussian name. -/
@[expose] def evalTable (table : CoefficientTable) (z : CoherentNamed) : CoherentNamed :=
  evalCoeffStates table.entries z (CoherentNamed.Coherence.exact 1)

private def mulStepThreshold (acc z : CoherentNamed) (target : Fraction.Rational) :
    Fraction.Rational :=
  min 1 (target / (4 * (3 + acc.name.process.centerBound + z.name.process.centerBound)))

private theorem mulStepThreshold_pos (acc z : CoherentNamed) {target : Fraction.Rational}
    (hPos : 0 < target) :
    0 < mulStepThreshold acc z target := by
  unfold mulStepThreshold
  apply Basic.lt_min (by decide)
  apply Field.div_pos_direct hPos
  have hDen : (0 : Fraction.Rational) <
      3 + acc.name.process.centerBound + z.name.process.centerBound := by
    have hSumNonneg : (0 : Fraction.Rational) ≤
        acc.name.process.centerBound + z.name.process.centerBound :=
      add_nonneg acc.name.process.centerBound_nonneg z.name.process.centerBound_nonneg
    have h3 : (0 : Fraction.Rational) < 3 := by decide
    have hAlg : (3 : Fraction.Rational) + acc.name.process.centerBound + z.name.process.centerBound =
        3 + (acc.name.process.centerBound + z.name.process.centerBound) := by ring1
    rw [hAlg]
    exact h3.trans_le (by
      have h := add_le_add (Basic.le_refl (3 : Fraction.Rational)) hSumNonneg
      rw [add_zero] at h; exact h)
  exact Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 4) hDen

private theorem productAllowance_lt_of_lt {lB rB lA rA target : Fraction.Rational}
    (hlB : 0 ≤ lB) (hrB : 0 ≤ rB) (hlA : 0 ≤ lA) (hrA : 0 ≤ rA) (_hTarget : 0 < target)
    (hlSmall : lA < min 1 (target / (4 * (3 + lB + rB))))
    (hrSmall : rA < min 1 (target / (4 * (3 + lB + rB)))) :
    Coherent.productAllowance lB rB lA rA < target := by
  let eps := min 1 (target / (4 * (3 + lB + rB)))
  have hEpsLeOne : eps ≤ 1 := Basic.min_le_left _ _
  have hEpsLeFrac : eps ≤ target / (4 * (3 + lB + rB)) := Basic.min_le_right _ _
  have hlLtOne : lA ≤ 1 := hlSmall.le.trans hEpsLeOne
  have hrLtOne : rA ≤ 1 := hrSmall.le.trans hEpsLeOne
  have h1 : lA * rA ≤ rA := by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hlLtOne hrA
    rw [one_mul] at h; exact h
  have h2 : lA * lA ≤ lA := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hlLtOne hlA
    rw [mul_one] at h; exact h
  have h3 : rA * rA ≤ rA := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hrLtOne hrA
    rw [mul_one] at h; exact h
  have h4 : lA * rB ≤ eps * rB := Arithmetic.mul_le_mul_of_nonneg_right_direct hlSmall.le hrB
  have h5 : lB * rA ≤ lB * eps := Arithmetic.mul_le_mul_of_nonneg_left_direct hrSmall.le hlB
  have hBaseLt : Coherent.productBase lB rB lA rA < eps * (3 + lB + rB) := by
    unfold Coherent.productBase
    have hFirst3 : lA * rA + lA * lA + rA * rA < eps + eps + eps :=
      Arithmetic.add_lt_add_direct
        (Arithmetic.add_lt_add_direct (h1.trans_lt hrSmall) (h2.trans_lt hlSmall))
        (h3.trans_lt hrSmall)
    have hLast2 : lA * rB + lB * rA ≤ eps * rB + lB * eps := add_le_add h4 h5
    have hSum : (lA * rA + lA * lA + rA * rA) + lA * rB + lB * rA <
        (eps + eps + eps) + (eps * rB + lB * eps) := by
      have hAssoc : (lA * rA + lA * lA + rA * rA) + lA * rB + lB * rA =
          (lA * rA + lA * lA + rA * rA) + (lA * rB + lB * rA) := by ring1
      rw [hAssoc]
      exact (Arithmetic.add_lt_add_right_direct hFirst3 _).trans_le (add_le_add (Basic.le_refl _) hLast2)
    have hR : (eps + eps + eps) + (eps * rB + lB * eps) = eps * (3 + lB + rB) := by ring1
    rw [hR] at hSum
    exact hSum
  have hDenPos : (0 : Fraction.Rational) < 4 * (3 + lB + rB) := by
    have h3 : (0 : Fraction.Rational) < 3 := by decide
    have hSum : (0 : Fraction.Rational) ≤ lB + rB := add_nonneg hlB hrB
    have h3Pos : (0 : Fraction.Rational) < 3 + lB + rB := by
      have hA : (3 : Fraction.Rational) + lB + rB = 3 + (lB + rB) := by ring1
      rw [hA]
      exact h3.trans_le (by
        have h := add_le_add (Basic.le_refl (3 : Fraction.Rational)) hSum
        rw [add_zero] at h; exact h)
    exact Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 4) h3Pos
  have hFour : Coherent.productAllowance lB rB lA rA < eps * (4 * (3 + lB + rB)) := by
    unfold Coherent.productAllowance
    have hM := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 4) hBaseLt
    have hR : (4 : Fraction.Rational) * (eps * (3 + lB + rB)) = eps * (4 * (3 + lB + rB)) := by ring1
    rw [hR] at hM; exact hM
  have hEnd : eps * (4 * (3 + lB + rB)) ≤ target := by
    have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hEpsLeFrac hDenPos.le
    have hCancel : target / (4 * (3 + lB + rB)) * (4 * (3 + lB + rB)) = target :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (fun h0 => by
        rw [h0] at hDenPos; exact hDenPos.2 (Basic.le_refl 0))
    rw [hCancel] at hM; exact hM
  exact hFour.trans_le hEnd

private def evalThreshold :
    List CoefficientState → CoherentNamed → CoherentNamed → Fraction.Rational → Fraction.Rational
  | [], _, _, target => target
  | entry :: rest, z, acc, target =>
      let nextTarget := evalThreshold rest z
        (CoherentNamed.add (CoherentNamed.mul acc z) entry.channel) target
      let step := nextTarget / 4
      min step (mulStepThreshold acc z step)

private theorem evalThreshold_pos :
    ∀ (entries : List CoefficientState) (z acc : CoherentNamed) {target : Fraction.Rational},
      0 < target → 0 < evalThreshold entries z acc target
  | [], _, _, _, hPos => hPos
  | entry :: rest, z, acc, target, hPos => by
      unfold evalThreshold
      have hNext := evalThreshold_pos rest z
        (CoherentNamed.add (CoherentNamed.mul acc z) entry.channel) hPos
      have hStep := Data.Rat.Bounds.Quarter.quarter_pos hNext
      exact Basic.lt_min hStep (mulStepThreshold_pos acc z hStep)

private theorem evalCoeffStates_witness :
    ∀ (entries states : List CoefficientState) (z acc : CoherentNamed)
      (target : Fraction.Rational), 0 < target →
      SameChannels entries states →
      AllowancesLt states (evalThreshold entries z acc target) →
      ∀ (sAcc : acc.name.process.State) (vAcc : Data.Gaussian.Basic.Canonical),
        acc.name.process.Possible sAcc vAcc →
        acc.coherent.allowance sAcc < evalThreshold entries z acc target →
      ∀ (sZ : z.name.process.State) (vZ : Data.Gaussian.Basic.Canonical),
        z.name.process.Possible sZ vZ →
        z.coherent.allowance sZ < evalThreshold entries z acc target →
      ∃ (sOut : (evalCoeffStates entries z acc).name.process.State),
        (evalCoeffStates entries z acc).name.process.Possible sOut
          (List.foldl (fun a c => a * vZ + c) vAcc (states.map CoefficientState.value)) ∧
        (evalCoeffStates entries z acc).coherent.allowance sOut < target
  | [], [], _, acc, _, _, _, _, sAcc, vAcc, hAccPoss, hAccAllow, _, _, _, _ =>
      ⟨sAcc, hAccPoss, hAccAllow⟩
  | [], _ :: _, _, _, _, _, hSame, _, _, _, _, _, _, _, _, _ => False.elim hSame
  | _ :: _, [], _, _, _, _, hSame, _, _, _, _, _, _, _, _, _ => False.elim hSame
  | entry :: rest, st :: restSt, z, acc, target, hTarget, ⟨hChanEq, hRestSame⟩,
      ⟨hStSmall, hRestSmall⟩, sAcc, vAcc, hAccPoss, hAccAllow, sZ, vZ, hZPoss, hZAllow => by
      let nextAcc := CoherentNamed.add (CoherentNamed.mul acc z) entry.channel
      let nextTarget := evalThreshold rest z nextAcc target
      have hNextPos : 0 < nextTarget := evalThreshold_pos rest z nextAcc hTarget
      let step := nextTarget / 4
      have hStepPos : 0 < step := Data.Rat.Bounds.Quarter.quarter_pos hNextPos
      have hStepLtNext : step < nextTarget := by
        have hM := Arithmetic.mul_lt_mul_of_pos_left_direct hStepPos
          (by decide : (1 : Fraction.Rational) < 4)
        have hL : step * 1 = step := by ring1
        have hR : step * 4 = nextTarget :=
          Fraction.Field.div_mul_cancel_of_ne nextTarget 4 (by decide)
        rw [hL, hR] at hM; exact hM
      have hLeStep : evalThreshold (entry :: rest) z acc target ≤ step :=
        Basic.min_le_left _ _
      have hLeMul : evalThreshold (entry :: rest) z acc target ≤ mulStepThreshold acc z step :=
        Basic.min_le_right _ _
      have hMulAllow : (CoherentNamed.mul acc z).coherent.allowance (sAcc, sZ) < step :=
        productAllowance_lt_of_lt acc.name.process.centerBound_nonneg z.name.process.centerBound_nonneg
          (acc.coherent.allowance_nonneg sAcc) (z.coherent.allowance_nonneg sZ) hStepPos
          (hAccAllow.trans_le hLeMul) (hZAllow.trans_le hLeMul)
      have hMulPoss : (CoherentNamed.mul acc z).name.process.Possible (sAcc, sZ) (vAcc * vZ) :=
        ⟨vAcc, vZ, hAccPoss, hZPoss, rfl⟩
      rcases entry with ⟨eChan, eState⟩
      rcases st with ⟨sChan, sState⟩
      change eChan = sChan at hChanEq
      subst hChanEq
      have hCoeffPoss : eChan.name.process.Possible sState
          (CoefficientState.mk eChan sState).value :=
        (eChan.name.process.witness sState).property
      have hCoeffAllow : eChan.coherent.allowance sState < step :=
        hStSmall.trans_le hLeStep
      have hNextAccPoss : nextAcc.name.process.Possible ((sAcc, sZ), sState)
          (vAcc * vZ + (CoefficientState.mk eChan sState).value) :=
        ⟨vAcc * vZ, (CoefficientState.mk eChan sState).value, hMulPoss, hCoeffPoss, rfl⟩
      have hNextAccAllow : nextAcc.coherent.allowance ((sAcc, sZ), sState) < nextTarget := by
        change 2 * ((CoherentNamed.mul acc z).coherent.allowance (sAcc, sZ) +
          eChan.coherent.allowance sState) < nextTarget
        have hSum := Arithmetic.add_lt_add_direct hMulAllow hCoeffAllow
        have hMul2 := Arithmetic.mul_lt_mul_of_pos_left_direct
          (by decide : (0 : Fraction.Rational) < 2) hSum
        have hR : (2 : Fraction.Rational) * (step + step) = nextTarget := by
          have hA : (2 : Fraction.Rational) * (step + step) = step * 4 := by ring1
          rw [hA]
          exact Fraction.Field.div_mul_cancel_of_ne nextTarget 4 (by decide)
        rw [hR] at hMul2
        exact hMul2
      have hRestSmallNext : AllowancesLt restSt nextTarget :=
        hRestSmall.mono (hLeStep.trans hStepLtNext.le)
      have hZAllowNext : z.coherent.allowance sZ < nextTarget :=
        hZAllow.trans (hLeStep.trans_lt hStepLtNext)
      exact evalCoeffStates_witness rest restSt z nextAcc target hTarget hRestSame
        hRestSmallNext ((sAcc, sZ), sState) (vAcc * vZ + (CoefficientState.mk eChan sState).value)
        hNextAccPoss hNextAccAllow sZ vZ hZPoss hZAllowNext

/-- Progressive operational root vanishing: evaluating the progressive monic polynomial at each coherent root channel
of an effective algebraic closure is operationally equivalent to exact zero. -/
def eval_coherentRoot_equivalent_zero
    {reference : CoefficientTable} {chamber : SimpleRootChamber reference}
    (closure : EffectiveAlgebraicClosure chamber)
    (index : Fin reference.degree) :
    NamedEquivalent (evalTable reference (closure.coherentRoots index)).name
      (CoherentNamed.Coherence.exact 0).name := by
  rcases closure with ⟨cont, roots, rEq, cEq, own, max⟩
  subst cEq
  let root := chamber.continuation.coherentRootAt index
  apply Observation.PaidPair.equivalent
  intro delta hDeltaPos
  let seedBox := (chamber.owners.owner index).box
  let L := reference.admittedExtractionLipschitz chamber.target seedBox
  have hLPos : 0 < L := reference.admittedExtractionLipschitz_pos chamber.target seedBox
  let eta := evalThreshold reference.entries root (CoherentNamed.Coherence.exact 1) delta
  have hEtaPos : 0 < eta :=
    evalThreshold_pos reference.entries root (CoherentNamed.Coherence.exact 1) hDeltaPos
  let req := min eta (delta / L)
  have hReqPos : 0 < req := Basic.lt_min hEtaPos (Field.div_pos_direct hDeltaPos hLPos)
  let source := chamber.continuation.rootApproximationAt index
  let n := source.refineIndex 0 req hReqPos
  have hNDiagLt : (chamber.continuation.box (chamber.continuation.stateAt n) index).diagonalSq < req :=
    source.refineIndex_accurate 0 req hReqPos
  let sN := chamber.run (chamber.continuation.stateAt n)
  let boxN := (sN.family.owner index).box
  have hBoxNDiagLt : boxN.diagonalSq < req := hNDiagLt
  let mu := min (min eta sN.guardTarget) chamber.target
  have hMuPos : 0 < mu :=
    Basic.lt_min (Basic.lt_min hEtaPos sN.guardPositive) chamber.target_pos
  let tPrime := sN.table.refine mu hMuPos
  have hSameSN : SameChannels sN.table.entries tPrime.entries :=
    sN.table.sameChannels_refine mu hMuPos
  have hSameRef : SameChannels reference.entries tPrime.entries :=
    Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable.sameChannels_trans
      sN.same hSameSN
  have hMuAllow : AllowancesLt tPrime.entries mu := sN.table.refine_allowances_lt mu hMuPos
  have hAllowEta : AllowancesLt tPrime.entries eta :=
    hMuAllow.mono ((Basic.min_le_left _ _).trans (Basic.min_le_left _ _))
  have hAllowGuard : AllowancesLt tPrime.entries sN.guardTarget :=
    hMuAllow.mono ((Basic.min_le_left _ _).trans (Basic.min_le_right _ _))
  have hAllowChamber : AllowancesLt tPrime.entries chamber.target :=
    hMuAllow.mono (Basic.min_le_right _ _)
  let transfer := sN.transferReading tPrime hSameSN hAllowGuard index
  have hWindFour : Winding.Box.Basic.quadrupledBoxWinding tPrime.polynomial boxN = 4 := by
    rw [transfer.rightWinding_eq]
    exact (sN.family.owner index).rawWindingFour
  have hDegPos : 0 < tPrime.polynomial.natDegree := by
    rw [tPrime.polynomial_natDegree,
      ← Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable.degree_eq_of_sameChannels
        hSameRef]
    exact (show (0 : Nat) < 2 by decide).trans_le chamber.degreeAtLeastTwo
  have hResLe : normSq (tPrime.polynomial.eval boxN.anchor) ≤
      Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound tPrime.polynomial seedBox boxN := by
    apply Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero
      tPrime.polynomial hDegPos (sN.refinesSeed index) (sN.family.owner index).proper
    intro hZero
    rw [hWindFour] at hZero
    exact (by decide : (4 : Int) ≠ 0) hZero
  have hLipLe : denseLipschitzBound tPrime.polynomial seedBox ≤ L :=
    (reference.admittedExtractionMajorants tPrime chamber.target chamber.target_pos
      hSameRef chamber.referenceSmall hAllowChamber seedBox).lipschitz_upper
  have hResLtDelta : normSq (tPrime.polynomial.eval boxN.anchor) < delta := by
    have h1 : Dense.Gaussian.Bounds.Box.Residual.anchorResidualBound tPrime.polynomial seedBox boxN ≤
        L * boxN.diagonalSq :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct hLipLe boxN.diagonalSq_nonneg
    have h2 : L * boxN.diagonalSq < L * (delta / L) :=
      Arithmetic.mul_lt_mul_of_pos_left_direct hLPos (hBoxNDiagLt.trans_le (Basic.min_le_right _ _))
    have hCancel : L * (delta / L) = delta := by
      have hComm : L * (delta / L) = delta / L * L := by ring1
      rw [hComm]
      exact Fraction.Field.div_mul_cancel_of_ne delta L (fun h0 => by
        rw [h0] at hLPos; exact hLPos.2 (Basic.le_refl 0))
    rw [hCancel] at h2
    exact (hResLe.trans h1).trans_lt h2
  have hZPoss : root.name.process.Possible n boxN.anchor :=
    ⟨n, Nat.le_refl n, rfl⟩
  have hZAllow : root.coherent.allowance n < eta :=
    hNDiagLt.trans_le (Basic.min_le_left _ _)
  obtain ⟨sOut, hOutPoss, hOutAllow⟩ := evalCoeffStates_witness reference.entries tPrime.entries
    root (CoherentNamed.Coherence.exact 1) delta hDeltaPos hSameRef hAllowEta
    PUnit.unit 1 rfl hEtaPos n boxN.anchor hZPoss hZAllow
  have hEvalEq : List.foldl (fun a c => a * boxN.anchor + c) 1
      (tPrime.entries.map CoefficientState.value) = tPrime.polynomial.eval boxN.anchor := by
    change List.foldl (fun a c => a * boxN.anchor + c) 1 tPrime.values =
      List.foldl (fun a c => a * boxN.anchor + c) (0 * boxN.anchor + 1) tPrime.values
    have hZ : (0 : Data.Gaussian.Basic.Canonical) * boxN.anchor + 1 = 1 := by ring1
    rw [hZ]
  rw [hEvalEq] at hOutPoss
  let left := Observation.Reading.retain _ sOut _ hOutPoss
  let right := Observation.Reading.retain (CoherentNamed.Coherence.exact 0) PUnit.unit 0 rfl
  refine ⟨⟨left, right, hOutAllow, hDeltaPos, normSq (tPrime.polynomial.eval boxN.anchor), ?_, hResLtDelta⟩⟩
  change _ = normSq (tPrime.polynomial.eval boxN.anchor - 0)
  rw [Data.Gaussian.Basic.sub_zero]

end OperationalRootVanishing

end EffectiveAlgebraicClosure
end Purelib.RootIsolation.Progressive.Closure.Basic

end
