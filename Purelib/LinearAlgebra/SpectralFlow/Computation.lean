module

public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Inventory
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Prepare
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Executable finite spectral flow computation, global telescoping and reversal laws. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical)
open Purelib.Data.Fin (Bijection)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-- Extract the strict ordering proof of the head piece of a checked chain. -/
theorem chainHeadOrdered {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)} :
    Chain (piece :: tail) → piece.start < piece.stop
  | .single ordered _ => ordered
  | .cons ordered _ _ _ _ => ordered

/-- Decide structural equality of two Gaussian square matrices by scanning all bounded entries. -/
private def decideSquareMatrixEq {k : Nat} (left right : SquareMatrix Canonical k) :
    Decidable (left = right) :=
  match Matrix.Pivot.scan (fun row col : Fin k => if left row col = right row col then (0 : Nat) else 1) with
  | .found row col nonzero =>
      isFalse (fun eq => by
        apply nonzero
        rw [eq, ite_eq_left rfl])
  | .zero allZero =>
      isTrue (SquareMatrix.matrix_ext fun row col => by
        by_cases h : left row col = right row col
        · exact h
        · have z := allZero row col
          change (if left row col = right row col then (0 : Nat) else 1) = 0 at z
          rw [ite_eq_right h] at z
          exact Nat.noConfusion z)

set_option genInjectivity false in
/-- Proved nontransverse obstruction at a singular piece join `t_join = leftPiece.stop = rightPiece.start`. -/
inductive JoinObstruction {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c) where
  /-- The left reduced crossing matrix is singular at the join (`X - t_join` divides `det R_L`). -/
  | leftDegenerate (multiplicity complement : Nat) (multiplicity_pos : 0 < multiplicity)
      (dim_eq : multiplicity + complement = n) (bijection : Bijection (multiplicity + complement) n)
      (invData : Basic.ScaledInverseData Canonical complement)
      (invProducts : Coefficients.Products (blockBB (polyPermute bijection leftPiece.entries)) invData)
      (reduced : PolyMatrix multiplicity)
      (exactDiv : ExactPolyMatrixDiv (polySchurNumerator (polyPermute bijection leftPiece.entries) invData)
        (linearRealFactor leftPiece.stop) reduced)
      (detQuot : Poly)
      (detDiv : (Determinant.determinant multiplicity reduced -
        linearRealFactor leftPiece.stop * detQuot).isZero = true)
  /-- The right reduced crossing matrix is singular at the join (`X - t_join` divides `det R_R`). -/
  | rightDegenerate (multiplicity complement : Nat) (multiplicity_pos : 0 < multiplicity)
      (dim_eq : multiplicity + complement = n) (bijection : Bijection (multiplicity + complement) n)
      (invData : Basic.ScaledInverseData Canonical complement)
      (invProducts : Coefficients.Products (blockBB (polyPermute bijection rightPiece.entries)) invData)
      (reduced : PolyMatrix multiplicity)
      (exactDiv : ExactPolyMatrixDiv (polySchurNumerator (polyPermute bijection rightPiece.entries) invData)
        (linearRealFactor rightPiece.start) reduced)
      (detQuot : Poly)
      (detDiv : (Determinant.determinant multiplicity reduced -
        linearRealFactor rightPiece.start * detQuot).isZero = true)
  /-- Both one-sided crossing matrices are invertible, but their normalized kernel-derivative forms disagree. -/
  | kernelDerivativeMismatch (multiplicity complement : Nat) (multiplicity_pos : 0 < multiplicity)
      (dim_eq : multiplicity + complement = n) (bijection : Bijection (multiplicity + complement) n)
      (leftInvData rightInvData : Basic.ScaledInverseData Canonical complement)
      (leftReduced rightReduced : PolyMatrix multiplicity)
      (mismatch :
        SquareMatrix.Arithmetic.scale (rightInvData.scalar.eval ⟨rightPiece.start, 0⟩)
          (Evaluation.evalMatrix ⟨leftPiece.stop, 0⟩ leftReduced) ≠
        SquareMatrix.Arithmetic.scale (leftInvData.scalar.eval ⟨leftPiece.stop, 0⟩)
          (Evaluation.evalMatrix ⟨rightPiece.start, 0⟩ rightReduced))

constructive_injectivity JoinObstruction

set_option genInjectivity false in
/-- Outcome of resolving a singular join between two adjacent pieces. -/
inductive JoinResolution {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c) where
  /-- Deduplicated transverse join crossing model with proved kernel-derivative agreement. -/
  | transverse (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
  /-- Proved nontransverse or derivative-mismatch obstruction at the join. -/
  | obstructed (obstruction : JoinObstruction leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
  /-- Finite budget exhausted without resolving the join. -/
  | inconclusive (unresolved : List (Rational × Rational)) (budget : Nat) (reason : SearchStopReason)

constructive_injectivity JoinResolution

/-- Attempt to build a `JoinCrossingModel` on `[leftCut, t_join] ∪ [t_join, rightCut]` for one principal mask. -/
def tryJoinMask {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (leftCut rightCut : Rational) (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (clearanceBudget : Nat) (mask : Fin n → Bool) :
    JoinResolution leftPiece rightPiece leftHerm rightHerm joinTime joinEntries :=
  match subsetSplit mask with
  | ⟨k, d, dimEq, bijection⟩ =>
    if hk : 0 < k then
      match preparePositiveScaledInverse (blockBB (polyPermute bijection leftPiece.entries)) leftCut leftPiece.stop,
          preparePositiveScaledInverse (blockBB (polyPermute bijection rightPiece.entries))
            rightPiece.start rightCut with
      | some ⟨lInv, lProds, lReal, _, _⟩, some ⟨rInv, rProds, rReal, _, _⟩ =>
          match dividePolyMatrixCertified (polySchurNumerator (polyPermute bijection leftPiece.entries) lInv)
                (linearRealFactor leftPiece.stop),
              dividePolyMatrixCertified (polySchurNumerator (polyPermute bijection rightPiece.entries) rInv)
                (linearRealFactor rightPiece.start) with
          | some ⟨lRed, lExact⟩, some ⟨rRed, rExact⟩ =>
              let lRDet := Determinant.determinant k lRed
              let lDetQ := (lRDet.divMod (linearRealFactor leftPiece.stop)).quotient
              if hLDeg : (lRDet - linearRealFactor leftPiece.stop * lDetQ).isZero = true then
                .obstructed (.leftDegenerate k d hk dimEq bijection lInv lProds lRed lExact lDetQ hLDeg)
              else
                let rRDet := Determinant.determinant k rRed
                let rDetQ := (rRDet.divMod (linearRealFactor rightPiece.start)).quotient
                if hRDeg : (rRDet - linearRealFactor rightPiece.start * rDetQ).isZero = true then
                  .obstructed (.rightDegenerate k d hk dimEq bijection rInv rProds rRed rExact rDetQ hRDeg)
                else
                  match decideSquareMatrixEq
                      (SquareMatrix.Arithmetic.scale (rInv.scalar.eval ⟨rightPiece.start, 0⟩)
                        (Evaluation.evalMatrix ⟨leftPiece.stop, 0⟩ lRed))
                      (SquareMatrix.Arithmetic.scale (lInv.scalar.eval ⟨leftPiece.stop, 0⟩)
                        (Evaluation.evalMatrix ⟨rightPiece.start, 0⟩ rRed)) with
                  | isFalse hMismatch =>
                      .obstructed (.kernelDerivativeMismatch k d hk dimEq bijection lInv rInv lRed rRed hMismatch)
                  | isTrue hAgree =>
                    match checkPolyMatrixHermitian lRed, checkPolyMatrixHermitian rRed with
                    | some ⟨lRHerm⟩, some ⟨rRHerm⟩ =>
                      match certifyRealPolyPos lInv.scalar clearanceBudget leftCut leftPiece.stop leftLt.le,
                          certifyRealPolyPos rInv.scalar clearanceBudget rightPiece.start rightCut rightGt.le with
                      | some lSPos, some rSPos =>
                          match certifyIntervalClearance
                              ⟨leftPiece.start, leftPiece.stop, blockBB (polyPermute bijection leftPiece.entries)⟩
                              (blockBB_hermitian (polyPermute_hermitian bijection leftHerm))
                              clearanceBudget leftCut leftPiece.stop leftLt.le,
                            certifyIntervalClearance
                              ⟨rightPiece.start, rightPiece.stop, blockBB (polyPermute bijection rightPiece.entries)⟩
                              (blockBB_hermitian (polyPermute_hermitian bijection rightHerm))
                              clearanceBudget rightPiece.start rightCut rightGt.le,
                            certifyIntervalClearance ⟨leftPiece.start, leftPiece.stop, lRed⟩ lRHerm
                              clearanceBudget leftCut leftPiece.stop leftLt.le,
                            certifyIntervalClearance ⟨rightPiece.start, rightPiece.stop, rRed⟩ rRHerm
                              clearanceBudget rightPiece.start rightCut rightGt.le with
                          | .certified lDClear, .certified rDClear, .certified lRClear, .certified rRClear =>
                              .transverse
                                { cuts :=
                                    { leftCut := leftCut
                                      rightCut := rightCut
                                      leftCut_ge := leftGe
                                      leftCut_lt := leftLt
                                      rightCut_gt := rightGt
                                      rightCut_le := rightLe }
                                  split :=
                                    { multiplicity := k
                                      multiplicity_pos := hk
                                      complement := d
                                      dim_eq := dimEq
                                      bijection := bijection }
                                  left :=
                                    { invData := lInv
                                      invProducts := lProds
                                      scalarReal := lReal
                                      scalarPos := lSPos
                                      reduced := lRed
                                      exactDiv := lExact
                                      reducedHermitian := lRHerm
                                      complementClear := lDClear
                                      reducedClear := lRClear }
                                  right :=
                                    { invData := rInv
                                      invProducts := rProds
                                      scalarReal := rReal
                                      scalarPos := rSPos
                                      reduced := rRed
                                      exactDiv := rExact
                                      reducedHermitian := rRHerm
                                      complementClear := rDClear
                                      reducedClear := rRClear }
                                  kernelDerivativeAgrees := hAgree }
                          | _, _, _, _ =>
                              .inconclusive [(leftCut, rightCut)] clearanceBudget .clearanceBudgetExhausted
                      | _, _ => .inconclusive [(leftCut, rightCut)] clearanceBudget .clearanceBudgetExhausted
                    | _, _ => .inconclusive [(leftCut, rightCut)] clearanceBudget .noPrincipalBlockResolved
          | _, _ => .inconclusive [(leftCut, rightCut)] clearanceBudget .noPrincipalBlockResolved
      | _, _ => .inconclusive [(leftCut, rightCut)] clearanceBudget .noPrincipalBlockResolved
    else
      .inconclusive [(leftCut, rightCut)] clearanceBudget .noPrincipalBlockResolved

/-- Scan a list of principal masks for a transverse join crossing model or a proved join obstruction. -/
private def scanJoinMasks {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (leftCut rightCut : Rational) (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (clearanceBudget : Nat) :
    List (Fin n → Bool) → JoinResolution leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
  | [] => .inconclusive [(leftCut, rightCut)] clearanceBudget .noPrincipalBlockResolved
  | mask :: rest =>
      match tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask with
      | .transverse model => .transverse model
      | .obstructed obs => .obstructed obs
      | .inconclusive _ _ _ =>
          scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
            leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget rest

/-- Any transverse model returned by `tryJoinMask` keeps the exact supplied `leftCut` and `rightCut`. -/
private theorem tryJoinMask_cuts {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (leftCut rightCut : Rational) (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (clearanceBudget : Nat) (mask : Fin n → Bool)
    (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
    (hEq : tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
      leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask = .transverse model) :
    model.cuts.leftCut = leftCut ∧ model.cuts.rightCut = rightCut := by
  unfold tryJoinMask at hEq
  rcases hSplit : subsetSplit mask with ⟨k, d, dimEq, bijection⟩
  rw [hSplit] at hEq
  dsimp only at hEq
  split at hEq
  · split at hEq
    · split at hEq
      · split at hEq
        · cases hEq
        · split at hEq
          · cases hEq
          · split at hEq
            · cases hEq
            · split at hEq
              · split at hEq
                · split at hEq
                  · cases hEq; exact ⟨rfl, rfl⟩
                  · cases hEq
                · cases hEq
              · cases hEq
      · cases hEq
    · cases hEq
  · cases hEq

/-- Any transverse model returned by `scanJoinMasks` keeps the exact supplied `leftCut` and `rightCut`. -/
private theorem scanJoinMasks_cuts {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (leftCut rightCut : Rational) (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (clearanceBudget : Nat) :
    ∀ (masks : List (Fin n → Bool))
      (model : JoinCrossingModel leftPiece rightPiece leftHerm rightHerm joinTime joinEntries),
      scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget masks = .transverse model →
      model.cuts.leftCut = leftCut ∧ model.cuts.rightCut = rightCut
  | [], _, hEq => by cases hEq
  | mask :: rest, model, hEq => by
      unfold scanJoinMasks at hEq
      cases hTry : tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask with
      | transverse m =>
          rw [hTry] at hEq
          cases hEq
          exact tryJoinMask_cuts leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
            leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask model hTry
      | obstructed _ => rw [hTry] at hEq; cases hEq
      | inconclusive _ _ _ =>
          rw [hTry] at hEq
          exact scanJoinMasks_cuts leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
            leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget rest model hEq

/-- If no mask in `masks` returns `.obstructed` and at least one mask returns `.transverse`,
then `scanJoinMasks` returns `.transverse` with the exact supplied cuts. -/
private theorem scanJoinMasks_transverse_of_mem {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (leftCut rightCut : Rational) (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (clearanceBudget : Nat) :
    ∀ (masks : List (Fin n → Bool)),
      (∀ m ∈ masks, ∀ obs,
        tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget m ≠ .obstructed obs) →
      (∃ m ∈ masks, ∃ model,
        tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget m = .transverse model) →
      ∃ model,
        scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget masks = .transverse model ∧
        model.cuts.leftCut = leftCut ∧ model.cuts.rightCut = rightCut
  | [], _, ⟨_, hMem, _⟩ => by cases hMem
  | mask :: rest, hNoObs, ⟨target, hMem, targetModel, hTarget⟩ =>
      match hTry : tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask with
      | .transverse m =>
          ⟨m, by unfold scanJoinMasks; rw [hTry],
            tryJoinMask_cuts leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
              leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask m hTry⟩
      | .obstructed obs =>
          (hNoObs mask (List.Mem.head _) obs hTry).elim
      | .inconclusive _ _ _ =>
          match hMem with
          | .head _ =>
              False.elim (by rw [hTry] at hTarget; cases hTarget)
          | .tail _ hTail =>
              match scanJoinMasks_transverse_of_mem leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
                  leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget rest
                  (fun m hm obs => hNoObs m (List.Mem.tail _ hm) obs)
                  ⟨target, hTail, targetModel, hTarget⟩ with
              | ⟨model, hRest, hCuts⟩ =>
                  ⟨model, by unfold scanJoinMasks; rw [hTry]; exact hRest, hCuts⟩

/-- If no mask in `masks` returns `.obstructed`, then `scanJoinMasks` does not return `.obstructed`. -/
private theorem scanJoinMasks_ne_obstructed {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (leftCut rightCut : Rational) (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (clearanceBudget : Nat) :
    ∀ (masks : List (Fin n → Bool)),
      (∀ m ∈ masks, ∀ obs,
        tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget m ≠ .obstructed obs) →
      ∀ obs,
        scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget masks ≠ .obstructed obs
  | [], _, _ => fun h => by cases h
  | mask :: rest, hNoObs, obs => by
      unfold scanJoinMasks
      cases hTry : tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget mask with
      | transverse _ => intro h; cases h
      | obstructed obs' => exact (hNoObs mask (List.Mem.head _) obs' hTry).elim
      | inconclusive _ _ _ =>
          exact scanJoinMasks_ne_obstructed leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
            leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget rest
            (fun m hm o => hNoObs m (List.Mem.tail _ hm) o) obs

/-- Shrink symmetric neighborhoods around a singular join and search principal masks up to `refineBudget`. -/
def resolveJoinCrossing {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (clearanceBudget : Nat) :
    (refineBudget : Nat) → (leftCut rightCut : Rational) →
    leftPiece.start ≤ leftCut → leftCut < leftPiece.stop →
    rightPiece.start < rightCut → rightCut ≤ rightPiece.stop →
    JoinResolution leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
  | 0, leftCut, rightCut, leftGe, leftLt, rightGt, rightLe =>
      match scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget (orderedNonemptyMasks n) with
      | .transverse model => .transverse model
      | .obstructed obs => .obstructed obs
      | .inconclusive unres _ reason => .inconclusive unres clearanceBudget reason
  | nextBudget + 1, leftCut, rightCut, leftGe, leftLt, rightGt, rightLe =>
      match scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget (orderedNonemptyMasks n) with
      | .transverse model => .transverse model
      | .obstructed obs => .obstructed obs
      | .inconclusive _ _ _ =>
          let nextLeft := (leftCut + leftPiece.stop) / 2
          let nextRight := (rightPiece.start + rightCut) / 2
          have twoPos : (0 : Rational) < 2 := by decide
          have twoNe : (2 : Rational) ≠ 0 := by decide
          have nextLeftGt : leftCut < nextLeft := by
            have h1 : leftCut * 2 < leftCut + leftPiece.stop :=
              (show leftCut * 2 = leftCut + leftCut by ring1).trans_lt
                (add_lt_add_left_direct leftLt leftCut)
            have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
            rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
              ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
            exact h2
          have nextLeftLt : nextLeft < leftPiece.stop := by
            have h1 : leftCut + leftPiece.stop < leftPiece.stop * 2 :=
              (add_lt_add_right_direct leftLt leftPiece.stop).trans_eq (by ring1)
            have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
            rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
              ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
            exact h2
          have nextRightGt : rightPiece.start < nextRight := by
            have h1 : rightPiece.start * 2 < rightPiece.start + rightCut :=
              (show rightPiece.start * 2 = rightPiece.start + rightPiece.start by ring1).trans_lt
                (add_lt_add_left_direct rightGt rightPiece.start)
            have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
            rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
              ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
            exact h2
          have nextRightLt : nextRight < rightCut := by
            have h1 : rightPiece.start + rightCut < rightCut * 2 :=
              (add_lt_add_right_direct rightGt rightCut).trans_eq (by ring1)
            have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
            rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
              ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
            exact h2
          resolveJoinCrossing leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
            clearanceBudget nextBudget nextLeft nextRight
            (leftGe.trans nextLeftGt.le) nextLeftLt nextRightGt (nextRightLt.le.trans rightLe)
termination_by structural refineBudget _ _ _ _ _ _ => refineBudget

/-- Base resolution lemma for `resolveJoinCrossing`: if no mask obstructs and some mask succeeds at
`(leftCut, rightCut)`, `resolveJoinCrossing` returns `.transverse` at any `refineBudget` with cuts inside
`[leftCut, rightCut]`. -/
theorem resolveJoinCrossing_of_mask {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (clearanceBudget refineBudget : Nat) (leftCut rightCut : Rational)
    (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (hNoObs : ∀ m ∈ orderedNonemptyMasks n, ∀ obs,
      tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget m ≠ .obstructed obs)
    (hSome : ∃ m ∈ orderedNonemptyMasks n, ∃ model,
      tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget m = .transverse model) :
    ∃ model,
      resolveJoinCrossing leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        clearanceBudget refineBudget leftCut rightCut leftGe leftLt rightGt rightLe = .transverse model ∧
      leftCut ≤ model.cuts.leftCut ∧ model.cuts.rightCut ≤ rightCut :=
  match scanJoinMasks_transverse_of_mem leftPiece rightPiece leftHerm rightHerm
      joinTime joinEntries leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget
      (orderedNonemptyMasks n) hNoObs hSome with
  | ⟨model, hScan, hL, hR⟩ =>
      ⟨model,
        by
          cases refineBudget with
          | zero => rw [resolveJoinCrossing.eq_1, hScan]
          | succ _ => rw [resolveJoinCrossing.eq_2, hScan],
        hL ▸ Basic.le_refl _, hR ▸ Basic.le_refl _⟩

/-- Inductive halving step for `resolveJoinCrossing`: if no mask obstructs at `(leftCut, rightCut)` and the
halved neighborhood succeeds at `nextBudget`, then `(leftCut, rightCut)` succeeds at `nextBudget + 1`. -/
theorem resolveJoinCrossing_step {n : Nat} (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
    (clearanceBudget nextBudget : Nat) (leftCut rightCut : Rational)
    (leftGe : leftPiece.start ≤ leftCut) (leftLt : leftCut < leftPiece.stop)
    (rightGt : rightPiece.start < rightCut) (rightLe : rightCut ≤ rightPiece.stop)
    (hNoObs : ∀ m ∈ orderedNonemptyMasks n, ∀ obs,
      tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget m ≠ .obstructed obs)
    (hNext : ∀ (nextLeftGe : leftPiece.start ≤ (leftCut + leftPiece.stop) / 2)
        (nextLeftLt : (leftCut + leftPiece.stop) / 2 < leftPiece.stop)
        (nextRightGt : rightPiece.start < (rightPiece.start + rightCut) / 2)
        (nextRightLe : (rightPiece.start + rightCut) / 2 ≤ rightPiece.stop),
      ∃ model,
        resolveJoinCrossing leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          clearanceBudget nextBudget ((leftCut + leftPiece.stop) / 2) ((rightPiece.start + rightCut) / 2)
          nextLeftGe nextLeftLt nextRightGt nextRightLe = .transverse model ∧
        (leftCut + leftPiece.stop) / 2 ≤ model.cuts.leftCut ∧
        model.cuts.rightCut ≤ (rightPiece.start + rightCut) / 2) :
    ∃ model,
      resolveJoinCrossing leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        clearanceBudget (nextBudget + 1) leftCut rightCut leftGe leftLt rightGt rightLe = .transverse model ∧
      leftCut ≤ model.cuts.leftCut ∧ model.cuts.rightCut ≤ rightCut :=
  match hScan : scanJoinMasks leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
      leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget (orderedNonemptyMasks n) with
  | .transverse model =>
      let cuts := scanJoinMasks_cuts leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget (orderedNonemptyMasks n) model hScan
      ⟨model, by rw [resolveJoinCrossing.eq_2, hScan], cuts.1 ▸ Basic.le_refl _, cuts.2 ▸ Basic.le_refl _⟩
  | .obstructed obs =>
      (scanJoinMasks_ne_obstructed leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        leftCut rightCut leftGe leftLt rightGt rightLe clearanceBudget (orderedNonemptyMasks n) hNoObs obs hScan).elim
  | .inconclusive _ _ _ =>
      have twoPos : (0 : Rational) < 2 := by decide
      have twoNe : (2 : Rational) ≠ 0 := by decide
      have nextLeftGt : leftCut < (leftCut + leftPiece.stop) / 2 := by
        have h1 : leftCut * 2 < leftCut + leftPiece.stop :=
          (show leftCut * 2 = leftCut + leftCut by ring1).trans_lt (add_lt_add_left_direct leftLt leftCut)
        have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
        rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
          ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
        exact h2
      have nextLeftLt : (leftCut + leftPiece.stop) / 2 < leftPiece.stop := by
        have h1 : leftCut + leftPiece.stop < leftPiece.stop * 2 :=
          (add_lt_add_right_direct leftLt leftPiece.stop).trans_eq (by ring1)
        have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
        rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
          ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
        exact h2
      have nextRightGt : rightPiece.start < (rightPiece.start + rightCut) / 2 := by
        have h1 : rightPiece.start * 2 < rightPiece.start + rightCut :=
          (show rightPiece.start * 2 = rightPiece.start + rightPiece.start by ring1).trans_lt
            (add_lt_add_left_direct rightGt rightPiece.start)
        have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
        rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
          ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
        exact h2
      have nextRightLt : (rightPiece.start + rightCut) / 2 < rightCut := by
        have h1 : rightPiece.start + rightCut < rightCut * 2 :=
          (add_lt_add_right_direct rightGt rightCut).trans_eq (by ring1)
        have h2 := mul_lt_mul_of_pos_right_direct h1 (inv_pos_direct twoPos)
        rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel 2 twoNe, mul_one,
          ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h2
        exact h2
      match hNext (leftGe.trans nextLeftGt.le) nextLeftLt nextRightGt (nextRightLt.le.trans rightLe) with
      | ⟨model, hEq, hL, hR⟩ =>
          ⟨model, by rw [resolveJoinCrossing.eq_2, hScan]; exact hEq,
            nextLeftGt.le.trans hL, hR.trans nextRightLt.le⟩

set_option genInjectivity false in
/-- Ordering bounds placing a singular join's left and right cuts inside `[startPoint, next.stop)`. -/
structure JoinCutBounds {n : Nat} {piece next : RawPiece n}
    {hermitian : CoefficientHermitian piece} {nextHermitian : CoefficientHermitian next}
    {bounds : piece.stop = next.start}
    {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
    (startPoint : Rational)
    (joinModel : JoinCrossingModel piece next hermitian nextHermitian bounds entries) : Prop where
  /-- Starting point precedes the left cut of the join crossing model. -/
  startLeCut : startPoint ≤ joinModel.cuts.leftCut
  /-- Right cut of the join crossing model precedes `next.stop`. -/
  rightCutLtStop : joinModel.cuts.rightCut < next.stop

set_option genInjectivity false in
/-- Complete certified crossing inventory for a checked chain starting at `startPoint` in its head piece. -/
inductive PathInventoryFrom {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → Chain (piece :: tail) →
    (startPoint : Rational) → piece.start ≤ startPoint → startPoint < piece.stop → Type where
  /-- Single final piece resolved from `startPoint` to `piece.stop`. -/
  | single {piece : RawPiece n} {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (segment : PieceSegment piece hermitian startPoint piece.stop startLt.le) :
      PathInventoryFrom (Chain.single ordered hermitian) startPoint startGe startLt
  /-- Smooth clear join: head piece resolved to `piece.stop`, followed by tail from `next.start`. -/
  | clearJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (headSegment : PieceSegment piece hermitian startPoint piece.stop startLt.le)
      (tailInventory : PathInventoryFrom rest next.start (Basic.le_refl _) (chainHeadOrdered rest)) :
      PathInventoryFrom (Chain.cons ordered hermitian bounds entries rest) startPoint startGe startLt
  /-- Singular transverse join: head resolved to `leftCut`, one deduplicated `JoinCrossingModel`,
  then tail from `rightCut`. -/
  | singularJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (joinModel : JoinCrossingModel piece next hermitian rest.headHermitian bounds entries)
      (cutBounds : JoinCutBounds startPoint joinModel)
      (headSegment : PieceSegment piece hermitian startPoint joinModel.cuts.leftCut cutBounds.startLeCut)
      (tailInventory : PathInventoryFrom rest joinModel.cuts.rightCut
        joinModel.cuts.rightCut_gt.le cutBounds.rightCutLtStop) :
      PathInventoryFrom (Chain.cons ordered hermitian bounds entries rest) startPoint startGe startLt

constructive_injectivity PathInventoryFrom

/-- Complete certified crossing inventory of a checked Hermitian matrix path chain. -/
abbrev PathInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) : Type :=
  PathInventoryFrom chain piece.start (Basic.le_refl _) (chainHeadOrdered chain)

namespace PathInventoryFrom

/-- Total signed spectral flow computed by summing every certified interior and deduplicated join event. -/
@[expose] def signedFlow {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    PathInventoryFrom chain startPoint startGe startLt → Int
  | _, _, _, _, _, _, .single _ _ seg => seg.signedFlow
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv => headSeg.signedFlow + tailInv.signedFlow
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      headSeg.signedFlow + joinModel.signedJump + tailInv.signedFlow

/-- Total count of certified transverse crossing events (each singular join counted once). -/
@[expose] def eventCount {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    PathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg => seg.events.length
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv => headSeg.events.length + tailInv.eventCount
  | _, _, _, _, _, _, .singularJoin _ _ _ _ headSeg tailInv =>
      headSeg.events.length + 1 + tailInv.eventCount

/-- Total upward crossing multiplicity summed over all certified events. -/
@[expose] def totalUpward {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    PathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg => (seg.events.map fun e => e.model.upward).foldl (· + ·) 0
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv =>
      (headSeg.events.map fun e => e.model.upward).foldl (· + ·) 0 + tailInv.totalUpward
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      (headSeg.events.map fun e => e.model.upward).foldl (· + ·) 0 + joinModel.upward + tailInv.totalUpward

/-- Total downward crossing multiplicity summed over all certified events. -/
@[expose] def totalDownward {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    PathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg => (seg.events.map fun e => e.model.downward).foldl (· + ·) 0
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv =>
      (headSeg.events.map fun e => e.model.downward).foldl (· + ·) 0 + tailInv.totalDownward
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      (headSeg.events.map fun e => e.model.downward).foldl (· + ·) 0 + joinModel.downward + tailInv.totalDownward

/-- Total signed flow equals `negInertia(H(startPoint)) - negInertia(H(lastPiece.stop))`. -/
theorem signedFlow_eq_inertia_diff {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} {startPoint : Rational}
    {startGe : piece.start ≤ startPoint} {startLt : startPoint < piece.stop}
    (inv : PathInventoryFrom chain startPoint startGe startLt) :
    inv.signedFlow =
      ((Diagonalization.build (piece.eval startPoint)
          (piece.eval_hermitian chain.headHermitian startPoint)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) := by
  induction inv with
  | single _ _ seg =>
      exact seg.signedFlow_eq_inertia_diff
  | @clearJoin p nxt tl ord herm bounds entries rest sP sGe sLt headSeg tailInv ihTail =>
      have headEq := headSeg.signedFlow_eq_inertia_diff
      have joinMatEq : p.eval p.stop = nxt.eval nxt.start :=
        SquareMatrix.matrix_ext (fun r c => entries r c)
      have joinCounts :
          (Diagonalization.build (p.eval p.stop) (p.eval_hermitian herm p.stop)).signCounts =
          (Diagonalization.build (nxt.eval nxt.start)
            (nxt.eval_hermitian rest.headHermitian nxt.start)).signCounts :=
        signCounts_eq_of_matrix_eq joinMatEq _ _
      change headSeg.signedFlow + tailInv.signedFlow =
        ((Diagonalization.build (p.eval sP) (p.eval_hermitian herm sP)).signCounts.negative : Int) -
          ((Diagonalization.build (rest.lastPiece.eval rest.lastPiece.stop)
            (rest.lastPiece.eval_hermitian rest.lastHermitian rest.lastPiece.stop)).signCounts.negative : Int)
      rw [headEq, ihTail, joinCounts]
      omega0
  | @singularJoin p nxt tl ord herm bounds entries rest sP sGe sLt joinModel _ headSeg tailInv ihTail =>
      have headEq := headSeg.signedFlow_eq_inertia_diff
      have joinEq := joinModel.local_jump
      change headSeg.signedFlow + joinModel.signedJump + tailInv.signedFlow =
        ((Diagonalization.build (p.eval sP) (p.eval_hermitian herm sP)).signCounts.negative : Int) -
          ((Diagonalization.build (rest.lastPiece.eval rest.lastPiece.stop)
            (rest.lastPiece.eval_hermitian rest.lastHermitian rest.lastPiece.stop)).signCounts.negative : Int)
      rw [headEq, ← joinEq, ihTail]
      omega0

/-- Every `PathInventoryFrom` has zero Hermitian nullity at its starting parameter. -/
theorem start_zero_eq_zero {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    PathInventoryFrom chain startPoint startGe startLt →
    (Diagonalization.build (piece.eval startPoint)
      (piece.eval_hermitian chain.headHermitian startPoint)).signCounts.zero = 0
  | _, _, .single _ _, _, _, _, .single _ _ seg => seg.start_zero_eq_zero
  | _, _, .cons _ _ _ _ _, _, _, _, .clearJoin _ _ headSeg _ => headSeg.start_zero_eq_zero
  | _, _, .cons _ _ _ _ _, _, _, _, .singularJoin _ _ _ _ headSeg _ => headSeg.start_zero_eq_zero

/-- Every `PathInventoryFrom` has zero Hermitian nullity at its final endpoint. -/
theorem stop_zero_eq_zero {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    PathInventoryFrom chain startPoint startGe startLt →
    (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.zero = 0
  | _, _, .single _ _, _, _, _, .single _ _ seg => seg.stop_zero_eq_zero
  | _, _, .cons _ _ _ _ _, _, _, _, .clearJoin _ _ _ tailInv => tailInv.stop_zero_eq_zero
  | _, _, .cons _ _ _ _ _, _, _, _, .singularJoin _ _ _ _ _ tailInv => tailInv.stop_zero_eq_zero

end PathInventoryFrom

/-- Derive an `EndpointClear` certificate at the start endpoint directly from a `PathInventory`. -/
def PathInventory.startClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    Diagonalization.EndpointClear (Diagonalization.build (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start)) :=
  endpointClearOfZeroNullity _ inv.start_zero_eq_zero

/-- Derive an `EndpointClear` certificate at the final endpoint directly from a `PathInventory`. -/
def PathInventory.endClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    Diagonalization.EndpointClear (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)) :=
  endpointClearOfZeroNullity _ inv.stop_zero_eq_zero

/-- Global telescoping theorem for any certified `PathInventory`:
`inventory.signedFlow = negInertia(H(start)) - negInertia(H(stop))`. -/
theorem PathInventory.signedFlow_eq_inertia_diff {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    inv.signedFlow =
      ((Diagonalization.build (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) :=
  PathInventoryFrom.signedFlow_eq_inertia_diff inv

set_option genInjectivity false in
/-- Bounded request parameters for executable spectral flow preparation. -/
structure FlowRequest where
  /-- Bisection budget for certifying constant-inertia clearances of `H`, `D`, `R`, and positive polynomials. -/
  clearanceBudget : Nat
  /-- Maximum clear-cut subdivision depth per piece interval. -/
  searchDepth : Nat
  /-- Maximum neighborhood refinement depth around a singular piece join. -/
  joinRefineBudget : Nat

constructive_injectivity FlowRequest

/-- Default moderate finite budgets for spectral flow preparation. -/
@[expose] def FlowRequest.default : FlowRequest := ⟨12, 12, 10⟩

set_option genInjectivity false in
/-- Complete typed outcome of preparing spectral flow on a raw piecewise-polynomial matrix path. -/
inductive FlowOutcome {n : Nat} (pieces : List (RawPiece n)) (request : FlowRequest) where
  /-- The raw path failed piece ordering, Hermitian symmetry or join validation. -/
  | invalidPath (failure : ChainFailure pieces) (checked : checkChain pieces = .error failure)
  /-- The initial endpoint matrix `H(a)` is singular. -/
  | singularStart {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (endpoint : Diagonalization.EndpointPreparation (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start))
      (index : Fin n) (zero : endpoint.diagonalization.diagonal index index = 0)
      (outcome_eq : endpoint.outcome = .singular index zero)
  /-- The final endpoint matrix `H(b)` is singular. -/
  | singularEnd {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (endpoint : Diagonalization.EndpointPreparation (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))
      (index : Fin n) (zero : endpoint.diagonalization.diagonal index index = 0)
      (outcome_eq : endpoint.outcome = .singular index zero)
  /-- A piece has an identically zero determinant polynomial. -/
  | identicallySingular {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (badPiece : RawPiece n) (member : badPiece ∈ piece :: tail)
      (detZero : badPiece.determinant.isZero = true)
      (allZero : ∀ t : Rational, Laplace.scalarDeterminant n (badPiece.eval t) = 0)
  /-- A proved nontransverse interior crossing obstruction was found on a piece. -/
  | obstructedInterior {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (badPiece : RawPiece n) (member : badPiece ∈ piece :: tail)
      (badHerm : CoefficientHermitian badPiece)
      (subLower subUpper : Rational) (subOrdered : subLower ≤ subUpper) (factor : Poly)
      (obstruction : NontransverseObstruction badPiece badHerm subLower subUpper subOrdered factor)
  /-- A proved nontransverse or derivative-mismatch obstruction was found at a singular join. -/
  | obstructedJoin {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (leftPiece rightPiece : RawPiece n)
      (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
      (joinTime : leftPiece.stop = rightPiece.start)
      (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
      (obstruction : JoinObstruction leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
  /-- Finite budget exhausted without certifying or refuting the path; retains unresolved cells and stopping reason. -/
  | inconclusive {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (unresolved : List (Rational × Rational)) (reason : SearchStopReason)
  /-- Complete certified crossing inventory with clear endpoints and proved telescoping spectral flow. -/
  | success {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (startEndpoint : Diagonalization.EndpointPreparation (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start))
      (startClear : Diagonalization.EndpointClear startEndpoint.diagonalization)
      (startClear_eq : startEndpoint.outcome = .clear startClear)
      (endEndpoint : Diagonalization.EndpointPreparation (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))
      (endClear : Diagonalization.EndpointClear endEndpoint.diagonalization)
      (endClear_eq : endEndpoint.outcome = .clear endClear)
      (inventory : PathInventory chain)

constructive_injectivity FlowOutcome

set_option genInjectivity false in
/-- Helper outcome for resolving a chain tail starting from `startPoint` in its head piece. -/
private inductive TailOutcome {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) (startPoint : Rational)
    (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop) where
  | identicallySingular (badPiece : RawPiece n) (member : badPiece ∈ piece :: tail)
      (detZero : badPiece.determinant.isZero = true)
      (allZero : ∀ t : Rational, Laplace.scalarDeterminant n (badPiece.eval t) = 0)
  | obstructedInterior (badPiece : RawPiece n) (member : badPiece ∈ piece :: tail)
      (badHerm : CoefficientHermitian badPiece)
      (subLower subUpper : Rational) (subOrdered : subLower ≤ subUpper) (factor : Poly)
      (obstruction : NontransverseObstruction badPiece badHerm subLower subUpper subOrdered factor)
  | obstructedJoin (leftPiece rightPiece : RawPiece n)
      (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
      (joinTime : leftPiece.stop = rightPiece.start)
      (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
      (obstruction : JoinObstruction leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
  | inconclusive (unresolved : List (Rational × Rational)) (reason : SearchStopReason)
  | ok (inv : PathInventoryFrom chain startPoint startGe startLt)

/-- Resolve a checked chain from `startPoint` in its head piece to `chain.lastPiece.stop`. -/
private def prepareChainFrom {n : Nat} (request : FlowRequest) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (startPoint : Rational) → (startGe : piece.start ≤ startPoint) → (startLt : startPoint < piece.stop) →
    TailOutcome chain startPoint startGe startLt
  | _, _, .single (piece := piece) _ hermitian, startPoint, startGe, startLt =>
      let detPoly := piece.determinant
      if hZero : detPoly.isZero = true then
        .identicallySingular piece (List.Mem.head _) hZero (fun t => by
          rw [← piece.eval_determinant t]
          exact DensePolynomial.eval_eq_zero_of_isZero hZero _)
      else
        let factors := extractRealSquarefreeFactors detPoly
        match resolvePieceSegment piece hermitian detPoly factors request.clearanceBudget
            request.searchDepth startPoint piece.stop startLt.le with
        | .certified seg => .ok (.single startGe startLt seg)
        | .obstructed sL sU sOrd _ fac obs =>
            .obstructedInterior piece (List.Mem.head _) hermitian sL sU sOrd fac obs
        | .inconclusive unres _ reason => .inconclusive unres reason
  | _, _, .cons (piece := piece) (next := next) _ hermitian bounds entries rest, startPoint, startGe, startLt =>
      let detPoly := piece.determinant
      if hZero : detPoly.isZero = true then
        .identicallySingular piece (List.Mem.head _) hZero (fun t => by
          rw [← piece.eval_determinant t]
          exact DensePolynomial.eval_eq_zero_of_isZero hZero _)
      else
        let factors := extractRealSquarefreeFactors detPoly
        let joinEp := piece.prepareAt hermitian piece.stop
        match joinEp.outcome with
        | .clear _ =>
            match resolvePieceSegment piece hermitian detPoly factors request.clearanceBudget
                request.searchDepth startPoint piece.stop startLt.le with
            | .obstructed sL sU sOrd _ fac obs =>
                .obstructedInterior piece (List.Mem.head _) hermitian sL sU sOrd fac obs
            | .inconclusive unres _ reason => .inconclusive unres reason
            | .certified headSeg =>
                match prepareChainFrom request rest next.start (Basic.le_refl _) (chainHeadOrdered rest) with
                | .identicallySingular bp mem dz az => .identicallySingular bp (List.Mem.tail _ mem) dz az
                | .obstructedInterior bp mem bh sL sU sOrd fac obs =>
                    .obstructedInterior bp (List.Mem.tail _ mem) bh sL sU sOrd fac obs
                | .obstructedJoin lp rp lh rh jt je obs => .obstructedJoin lp rp lh rh jt je obs
                | .inconclusive unres reason => .inconclusive unres reason
                | .ok tailInv => .ok (.clearJoin startGe startLt headSeg tailInv)
        | .singular _ _ =>
            -- Singular join: choose initial interior leftCut and rightCut strictly inside each piece
            let nextDet := next.determinant
            if hNextZero : nextDet.isZero = true then
              .identicallySingular next (List.Mem.tail _ (List.Mem.head _)) hNextZero (fun t => by
                rw [← next.eval_determinant t]
                exact DensePolynomial.eval_eq_zero_of_isZero hNextZero _)
            else
              match findClearCut detPoly startPoint piece.stop startLt with
              | none => .inconclusive [(startPoint, next.stop)] .refinementBudgetExhausted
              | some lRes =>
                  match findClearCut nextDet next.start next.stop (chainHeadOrdered rest) with
                  | none => .inconclusive [(startPoint, next.stop)] .refinementBudgetExhausted
                  | some rRes =>
                      match resolveJoinCrossing piece next hermitian rest.headHermitian bounds entries
                          request.clearanceBudget request.joinRefineBudget lRes.1 rRes.1
                          (startGe.trans lRes.2.1.le) lRes.2.2.1 rRes.2.1 rRes.2.2.1.le with
                      | .obstructed obs => .obstructedJoin piece next hermitian rest.headHermitian bounds entries obs
                      | .inconclusive unres _ reason => .inconclusive unres reason
                      | .transverse joinModel =>
                          if hStartLe : startPoint ≤ joinModel.cuts.leftCut then
                            if hRightLt : joinModel.cuts.rightCut < next.stop then
                              match resolvePieceSegment piece hermitian detPoly factors request.clearanceBudget
                                  request.searchDepth startPoint joinModel.cuts.leftCut hStartLe with
                              | .obstructed sL sU sOrd _ fac obs =>
                                  .obstructedInterior piece (List.Mem.head _) hermitian sL sU sOrd fac obs
                              | .inconclusive unres _ reason => .inconclusive unres reason
                              | .certified headSeg =>
                                  match prepareChainFrom request rest joinModel.cuts.rightCut
                                      joinModel.cuts.rightCut_gt.le hRightLt with
                                  | .identicallySingular bp mem dz az =>
                                      .identicallySingular bp (List.Mem.tail _ mem) dz az
                                  | .obstructedInterior bp mem bh sL sU sOrd fac obs =>
                                      .obstructedInterior bp (List.Mem.tail _ mem) bh sL sU sOrd fac obs
                                  | .obstructedJoin lp rp lh rh jt je obs => .obstructedJoin lp rp lh rh jt je obs
                                  | .inconclusive unres reason => .inconclusive unres reason
                                  | .ok tailInv =>
                                      .ok (.singularJoin startGe startLt joinModel ⟨hStartLe, hRightLt⟩
                                        headSeg tailInv)
                            else
                              .inconclusive [(next.start, next.stop)] .refinementBudgetExhausted
                          else
                            .inconclusive [(startPoint, piece.stop)] .refinementBudgetExhausted

/-- Locate the first piece in a list whose determinant polynomial is identically zero. -/
private def findIdenticallySingular {n : Nat} : (pieces : List (RawPiece n)) →
    Option { badPiece : RawPiece n // badPiece ∈ pieces ∧ badPiece.determinant.isZero = true }
  | [] => none
  | p :: rest =>
      if hZero : p.determinant.isZero = true then
        some ⟨p, List.Mem.head _, hZero⟩
      else
        match findIdenticallySingular rest with
        | none => none
        | some ⟨bp, mem, hz⟩ => some ⟨bp, List.Mem.tail _ mem, hz⟩

/-- Executable finite spectral flow preparation on a raw piecewise-polynomial Hermitian matrix path.

Validates every piece and join, checks for identically singular pieces, prepares both endpoint gap
certificates, isolates all transverse interior and deduplicated join zero crossings within the supplied
budgets, and returns either a proved failure/obstruction, a retained inconclusive attempt, or a certified
`PathInventory` whose signed flow is proved equal to `negInertia(H(a)) - negInertia(H(b))`. -/
def prepare {n : Nat} (pieces : List (RawPiece n)) (request : FlowRequest := FlowRequest.default) :
    FlowOutcome pieces request :=
  match hCheck : checkChain pieces with
  | .error failure => .invalidPath failure hCheck
  | .ok chain =>
      match pieces, chain, hCheck with
      | piece :: tail, chain, _ =>
          match findIdenticallySingular (piece :: tail) with
          | some ⟨bp, mem, hZero⟩ =>
              .identicallySingular chain rfl bp mem hZero (fun t => by
                rw [← bp.eval_determinant t]
                exact DensePolynomial.eval_eq_zero_of_isZero hZero _)
          | none =>
              let startEp := chain.prepareStart
              match hStart : startEp.outcome with
              | .singular idx zero => .singularStart chain rfl startEp idx zero hStart
              | .clear startClear =>
                  let endEp := chain.prepareEnd
                  match hEnd : endEp.outcome with
                  | .singular idx zero => .singularEnd chain rfl endEp idx zero hEnd
                  | .clear endClear =>
                      match prepareChainFrom request chain piece.start (Basic.le_refl _)
                          (chainHeadOrdered chain) with
                      | .identicallySingular bp mem dz az => .identicallySingular chain rfl bp mem dz az
                      | .obstructedInterior bp mem bh sL sU sOrd fac obs =>
                          .obstructedInterior chain rfl bp mem bh sL sU sOrd fac obs
                      | .obstructedJoin lp rp lh rh jt je obs =>
                          .obstructedJoin chain rfl lp rp lh rh jt je obs
                      | .inconclusive unres reason => .inconclusive chain rfl unres reason
                      | .ok inv => .success chain rfl startEp startClear hStart endEp endClear hEnd inv

set_option genInjectivity false in
/-- Certified rational cut returned by `findClearCut` inside an open interval `(lower, upper)`. -/
structure ClearCutWitness (poly : Poly) (lower upper : Rational) (ordered : lower < upper) where
  /-- Clear interior rational cut point. -/
  cut : Rational
  /-- Strict lower bound `lower < cut`. -/
  lower_lt : lower < cut
  /-- Strict upper bound `cut < upper`. -/
  lt_upper : cut < upper
  /-- Nonvanishing proof `poly(cut) ≠ 0`. -/
  ne_zero : poly.eval ⟨cut, 0⟩ ≠ 0
  /-- Proof that `findClearCut` produces this exact cut. -/
  find_eq : findClearCut poly lower upper ordered = some ⟨cut, lower_lt, lt_upper, ne_zero⟩

constructive_injectivity ClearCutWitness

set_option genInjectivity false in
/-- Certified clear-join head resolution step for `ChainResolutionPlan.clearJoin`. -/
structure ClearJoinStep {n : Nat} (request : FlowRequest) (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (startPoint : Rational) (startLt : startPoint < piece.stop) where
  /-- Proof that the piece determinant is not identically zero. -/
  detNeZero : piece.determinant.isZero = false
  /-- Clear-endpoint certificate at the join `piece.stop`. -/
  joinClear : Diagonalization.EndpointClear (piece.prepareAt hermitian piece.stop).diagonalization
  /-- Proof that `prepareAt` produces `.clear joinClear`. -/
  joinClear_eq : (piece.prepareAt hermitian piece.stop).outcome = .clear joinClear
  /-- Certified piece segment from `startPoint` to `piece.stop`. -/
  headSeg : PieceSegment piece hermitian startPoint piece.stop startLt.le
  /-- Proof that `resolvePieceSegment` returns `.certified headSeg`. -/
  headSeg_eq : resolvePieceSegment piece hermitian piece.determinant
    (extractRealSquarefreeFactors piece.determinant) request.clearanceBudget request.searchDepth
    startPoint piece.stop startLt.le = .certified headSeg

constructive_injectivity ClearJoinStep

set_option genInjectivity false in
/-- Certified singular-join cuts and transverse `JoinCrossingModel` resolution between consecutive chain pieces. -/
structure SingularJoinResolution {n : Nat} (request : FlowRequest) {piece next : RawPiece n}
    (hermitian : CoefficientHermitian piece) (nextHermitian : CoefficientHermitian next)
    (bounds : piece.stop = next.start) (entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c)
    (startPoint : Rational) (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
    (nextOrdered : next.start < next.stop) where
  /-- Proof that the head piece determinant is not identically zero. -/
  detNeZero : piece.determinant.isZero = false
  /-- Singular diagonal index at the join `piece.stop`. -/
  joinIdx : Fin n
  /-- Zero diagonal entry proof at `joinIdx`. -/
  joinZero : (piece.prepareAt hermitian piece.stop).diagonalization.diagonal joinIdx joinIdx = 0
  /-- Proof that `prepareAt` produces `.singular joinIdx joinZero`. -/
  joinSing_eq : (piece.prepareAt hermitian piece.stop).outcome = .singular joinIdx joinZero
  /-- Certified left clear cut inside `(startPoint, piece.stop)`. -/
  leftCut : ClearCutWitness piece.determinant startPoint piece.stop startLt
  /-- Certified right clear cut inside `(next.start, next.stop)`. -/
  rightCut : ClearCutWitness next.determinant next.start next.stop nextOrdered
  /-- Certified transverse join crossing model across the join. -/
  joinModel : JoinCrossingModel piece next hermitian nextHermitian bounds entries
  /-- Proof that `resolveJoinCrossing` returns `.transverse joinModel`. -/
  join_eq : resolveJoinCrossing piece next hermitian nextHermitian bounds entries
    request.clearanceBudget request.joinRefineBudget leftCut.cut rightCut.cut
    (startGe.trans leftCut.lower_lt.le) leftCut.lt_upper rightCut.lower_lt rightCut.lt_upper.le =
      .transverse joinModel
  /-- Proof that `startPoint` precedes the refined left cut of `joinModel`. -/
  startLeCut : startPoint ≤ joinModel.cuts.leftCut
  /-- Proof that the refined right cut of `joinModel` precedes `next.stop`. -/
  rightCutLtStop : joinModel.cuts.rightCut < next.stop

constructive_injectivity SingularJoinResolution

set_option genInjectivity false in
/-- Certified singular-join resolution and head segment step for `ChainResolutionPlan.singularJoin`. -/
structure SingularJoinStep {n : Nat} (request : FlowRequest) {piece next : RawPiece n}
    (hermitian : CoefficientHermitian piece) (nextHermitian : CoefficientHermitian next)
    (bounds : piece.stop = next.start) (entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c)
    (startPoint : Rational) (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
    (nextOrdered : next.start < next.stop) where
  /-- Proof that the next piece determinant is not identically zero. -/
  nextDetNeZero : next.determinant.isZero = false
  /-- Certified singular-join cuts and transverse `JoinCrossingModel`. -/
  join : SingularJoinResolution request hermitian nextHermitian bounds entries startPoint startGe startLt nextOrdered
  /-- Certified piece segment from `startPoint` to `join.joinModel.cuts.leftCut`. -/
  headSeg : PieceSegment piece hermitian startPoint join.joinModel.cuts.leftCut join.startLeCut
  /-- Proof that `resolvePieceSegment` returns `.certified headSeg`. -/
  headSeg_eq : resolvePieceSegment piece hermitian piece.determinant
    (extractRealSquarefreeFactors piece.determinant) request.clearanceBudget request.searchDepth
    startPoint join.joinModel.cuts.leftCut join.startLeCut = .certified headSeg

constructive_injectivity SingularJoinStep

set_option genInjectivity false in
/-- Complete piece-by-piece resolution plan certifying that `prepareChainFrom request chain startPoint` succeeds
with a concrete `PathInventoryFrom`. -/
inductive ChainResolutionPlan {n : Nat} (request : FlowRequest) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (startPoint : Rational) → piece.start ≤ startPoint → startPoint < piece.stop → Type where
  /-- Final piece resolved to `.certified seg`. -/
  | single {piece : RawPiece n} {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (detNeZero : piece.determinant.isZero = false)
      (seg : PieceSegment piece hermitian startPoint piece.stop startLt.le)
      (seg_eq : resolvePieceSegment piece hermitian piece.determinant
        (extractRealSquarefreeFactors piece.determinant) request.clearanceBudget request.searchDepth
        startPoint piece.stop startLt.le = .certified seg) :
      ChainResolutionPlan request (Chain.single ordered hermitian) startPoint startGe startLt
  /-- Clear join resolved on head piece and recursively on tail. -/
  | clearJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (step : ClearJoinStep request piece hermitian startPoint startLt)
      (tailPlan : ChainResolutionPlan request rest next.start (Basic.le_refl _) (chainHeadOrdered rest)) :
      ChainResolutionPlan request (Chain.cons ordered hermitian bounds entries rest) startPoint startGe startLt
  /-- Singular join resolved by `findClearCut`, `resolveJoinCrossing`, head piece up to `leftCut`,
  and tail from `rightCut`. -/
  | singularJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (step : SingularJoinStep request hermitian rest.headHermitian bounds entries
        startPoint startGe startLt (chainHeadOrdered rest))
      (tailPlan : ChainResolutionPlan request rest step.join.joinModel.cuts.rightCut
        step.join.joinModel.cuts.rightCut_gt.le step.join.rightCutLtStop) :
      ChainResolutionPlan request (Chain.cons ordered hermitian bounds entries rest) startPoint startGe startLt

constructive_injectivity ChainResolutionPlan

/-- Extract the exact `PathInventoryFrom` assembled by a `ChainResolutionPlan`. -/
@[expose] def ChainResolutionPlan.inventory {n : Nat} {request : FlowRequest} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    ChainResolutionPlan request chain startPoint startGe startLt →
    PathInventoryFrom chain startPoint startGe startLt
  | _, _, _, _, _, _, .single startGe startLt _ seg _ => .single startGe startLt seg
  | _, _, _, _, _, _, .clearJoin startGe startLt step tailPlan =>
      .clearJoin startGe startLt step.headSeg tailPlan.inventory
  | _, _, _, _, _, _, .singularJoin startGe startLt step tailPlan =>
      .singularJoin startGe startLt step.join.joinModel ⟨step.join.startLeCut, step.join.rightCutLtStop⟩
        step.headSeg tailPlan.inventory

private theorem prepareChainFrom_eq_ok_of_plan {n : Nat} {request : FlowRequest} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    (plan : ChainResolutionPlan request chain startPoint startGe startLt) →
    prepareChainFrom request chain startPoint startGe startLt = .ok plan.inventory
  | p, [], .single ord herm, sP, sGe, sLt, .single _ _ detNe seg segEq => by
      rw [prepareChainFrom.eq_1]
      dsimp only [ChainResolutionPlan.inventory]
      rw [dite_eq_right (by rw [detNe]; decide), segEq]
  | p, nxt :: tl, .cons ord herm bounds entries rest, sP, sGe, sLt,
      .clearJoin _ _ step tailPlan => by
      have ihTail := prepareChainFrom_eq_ok_of_plan tailPlan
      rw [prepareChainFrom.eq_2]
      dsimp only [ChainResolutionPlan.inventory]
      rw [dite_eq_right (by rw [step.detNeZero]; decide), step.joinClear_eq]
      dsimp only
      rw [step.headSeg_eq]
      dsimp only
      rw [ihTail]
  | p, nxt :: tl, .cons ord herm bounds entries rest, sP, sGe, sLt,
      .singularJoin _ _ step tailPlan => by
      have ihTail := prepareChainFrom_eq_ok_of_plan tailPlan
      rw [prepareChainFrom.eq_2]
      dsimp only [ChainResolutionPlan.inventory]
      rw [dite_eq_right (by rw [step.join.detNeZero]; decide), step.join.joinSing_eq]
      dsimp only
      rw [dite_eq_right (by rw [step.nextDetNeZero]; decide), step.join.leftCut.find_eq]
      dsimp only
      rw [step.join.rightCut.find_eq]
      dsimp only
      rw [step.join.join_eq]
      dsimp only
      rw [dite_eq_left step.join.startLeCut, dite_eq_left step.join.rightCutLtStop, step.headSeg_eq]
      dsimp only
      rw [ihTail]

private theorem findIdenticallySingular_eq_none {n : Nat} :
    ∀ (pieces : List (RawPiece n)),
      (∀ p ∈ pieces, p.determinant.isZero = false) → findIdenticallySingular pieces = none
  | [], _ => rfl
  | p :: rest, hAll => by
      unfold findIdenticallySingular
      have hp := hAll p (List.Mem.head _)
      rw [dite_eq_right (by rw [hp]; decide),
        findIdenticallySingular_eq_none rest (fun q hq => hAll q (List.Mem.tail _ hq))]

/-- Any valid `Chain` is accepted by `checkChain` with that exact chain. -/
theorem checkChain_eq_ok_of_chain {n : Nat} : {pieces : List (RawPiece n)} →
    (chain : Chain pieces) → checkChain pieces = .ok chain
  | [piece], .single ordered hermitian => by
      unfold checkChain
      cases hP : checkPiece piece with
      | unordered fail => exact (fail ordered).elim
      | nonHermitian r c fail => exact (fail (hermitian r c)).elim
      | valid _ _ => rfl
  | piece :: next :: rest, .cons ordered hermitian bounds entries tail => by
      unfold checkChain
      cases hP : checkPiece piece with
      | unordered fail => exact (fail ordered).elim
      | nonHermitian r c fail => exact (fail (hermitian r c)).elim
      | valid _ _ =>
          dsimp only
          cases hJ : checkJoin piece next with
          | boundsMismatch fail => exact (fail bounds).elim
          | entryMismatch r c fail => exact (fail (entries r c)).elim
          | valid _ _ =>
              dsimp only
              rw [checkChain_eq_ok_of_chain tail]

/-- Any `EndpointClear` certificate on `prep.diagonalization` uniquely determines `prep.outcome`. -/
theorem endpointClear_outcome_eq {n : Nat} {matrix : SquareMatrix Canonical n}
    {hermitian : IsHermitian matrix}
    (prep : Diagonalization.EndpointPreparation matrix hermitian)
    (clear : Diagonalization.EndpointClear prep.diagonalization) :
    prep.outcome = .clear clear := by
  rw [prep.outcome_eq]
  unfold Diagonalization.prepareEndpointOutcome
  cases hInv : prep.diagonalization.prepareInverse with
  | singular idx zero => exact (clear.inverse.nonzero idx zero).elim
  | invertible inv =>
      apply congrArg Diagonalization.EndpointOutcome.clear
      cases clear with
      | mk inv' rSq' rSqEq' =>
          have hInvEq : inv = inv' := by
            cases inv with
            | mk _ r1 r1Eq d1 d1Eq i1 i1Eq =>
                cases inv' with
                | mk _ r2 r2Eq d2 d2Eq i2 i2Eq =>
                    cases r1Eq; cases r2Eq; cases d1Eq; cases d2Eq; cases i1Eq; cases i2Eq
                    rfl
          cases hInvEq
          cases rSqEq'
          rfl

/-- Bridge theorem: any checked chain with nonzero piece determinants, clear endpoints, and a
`ChainResolutionPlan` causes `SpectralFlow.prepare` to return `.success` with `plan.inventory`. -/
theorem prepare_eq_success_of_plan {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) (request : FlowRequest)
    (allDetNeZero : ∀ p ∈ piece :: tail, p.determinant.isZero = false)
    (startClear : Diagonalization.EndpointClear chain.prepareStart.diagonalization)
    (endClear : Diagonalization.EndpointClear chain.prepareEnd.diagonalization)
    (plan : ChainResolutionPlan request chain piece.start (Basic.le_refl _) (chainHeadOrdered chain)) :
    prepare (piece :: tail) request =
      .success chain rfl chain.prepareStart startClear (endpointClear_outcome_eq chain.prepareStart startClear)
        chain.prepareEnd endClear (endpointClear_outcome_eq chain.prepareEnd endClear)
        plan.inventory := by
  have checked := checkChain_eq_ok_of_chain chain
  have startClear_eq := endpointClear_outcome_eq chain.prepareStart startClear
  have endClear_eq := endpointClear_outcome_eq chain.prepareEnd endClear
  unfold prepare
  split
  · next _ hErr => rw [checked] at hErr; cases hErr
  · next chain' hOk =>
      have hChainEq : chain' = chain := Except.ok.inj (hOk.symm.trans checked)
      subst hChainEq
      dsimp only
      rw [findIdenticallySingular_eq_none (piece :: tail) allDetNeZero]
      dsimp only
      split
      · next _ _ hS => rw [startClear_eq] at hS; cases hS
      · next startClear' hStart =>
          have hSEq : startClear' = startClear :=
            Diagonalization.EndpointOutcome.clear.inj (hStart.symm.trans startClear_eq)
          subst hSEq
          split
          · next _ _ hE => rw [endClear_eq] at hE; cases hE
          · next endClear' hEnd =>
              have hEEq : endClear' = endClear :=
                Diagonalization.EndpointOutcome.clear.inj (hEnd.symm.trans endClear_eq)
              subst hEEq
              rw [prepareChainFrom_eq_ok_of_plan plan]

/-- Reversal law: if two certified inventories traverse opposite endpoints (`H₁(a) = H₂(b)` and `H₁(b) = H₂(a)`),
their signed spectral flows are exact negatives of each other. -/
theorem signedFlow_reverse_eq_neg {n : Nat}
    {p1 p2 : RawPiece n} {t1 t2 : List (RawPiece n)}
    {c1 : Chain (p1 :: t1)} {c2 : Chain (p2 :: t2)}
    (inv1 : PathInventory c1) (inv2 : PathInventory c2)
    (startMatchesEnd : p1.eval p1.start = c2.lastPiece.eval c2.lastPiece.stop)
    (endMatchesStart : c1.lastPiece.eval c1.lastPiece.stop = p2.eval p2.start) :
    inv2.signedFlow = -inv1.signedFlow := by
  have h1 := inv1.signedFlow_eq_inertia_diff
  have h2 := inv2.signedFlow_eq_inertia_diff
  have cA := signCounts_eq_of_matrix_eq startMatchesEnd (p1.eval_hermitian c1.headHermitian p1.start)
    (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)
  have cB := signCounts_eq_of_matrix_eq endMatchesStart (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)
    (p2.eval_hermitian c2.headHermitian p2.start)
  rw [h1, h2, cA, cB]
  omega0

/-- Splitting / concatenation law: if the end matrix of `inv1` equals the start matrix of `inv2`,
and `invFull` shares their outer endpoints, then `invFull.signedFlow = inv1.signedFlow + inv2.signedFlow`. -/
theorem signedFlow_concat_eq_add {n : Nat}
    {p1 p2 pF : RawPiece n} {t1 t2 tF : List (RawPiece n)}
    {c1 : Chain (p1 :: t1)} {c2 : Chain (p2 :: t2)} {cF : Chain (pF :: tF)}
    (inv1 : PathInventory c1) (inv2 : PathInventory c2) (invFull : PathInventory cF)
    (sameStart : pF.eval pF.start = p1.eval p1.start)
    (sameMid : c1.lastPiece.eval c1.lastPiece.stop = p2.eval p2.start)
    (sameEnd : cF.lastPiece.eval cF.lastPiece.stop = c2.lastPiece.eval c2.lastPiece.stop) :
    invFull.signedFlow = inv1.signedFlow + inv2.signedFlow := by
  have h1 := inv1.signedFlow_eq_inertia_diff
  have h2 := inv2.signedFlow_eq_inertia_diff
  have hF := invFull.signedFlow_eq_inertia_diff
  have cS := signCounts_eq_of_matrix_eq sameStart (pF.eval_hermitian cF.headHermitian pF.start)
    (p1.eval_hermitian c1.headHermitian p1.start)
  have cM := signCounts_eq_of_matrix_eq sameMid (c1.lastPiece.eval_hermitian c1.lastHermitian c1.lastPiece.stop)
    (p2.eval_hermitian c2.headHermitian p2.start)
  have cE := signCounts_eq_of_matrix_eq sameEnd (cF.lastPiece.eval_hermitian cF.lastHermitian cF.lastPiece.stop)
    (c2.lastPiece.eval_hermitian c2.lastHermitian c2.lastPiece.stop)
  rw [h1, h2, hF, cS, cM, cE]
  omega0

end Purelib.LinearAlgebra.SpectralFlow
