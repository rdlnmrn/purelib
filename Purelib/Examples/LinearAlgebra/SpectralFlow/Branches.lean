module

public import Purelib.LinearAlgebra.SpectralFlow.Branches
public import Purelib.Examples.LinearAlgebra.SpectralFlow
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Worked examples of constructive eigenvalue branches, spectral projections, and Rellich splittings

Demonstrates five end-to-end constructions built on `Purelib.LinearAlgebra.SpectralFlow.Branches`:
1. Separated `2 × 2` Hermitian family with exact `HalfLineProjection` / `ClusterProjection`,
   exact simple eigenpair extraction, and trivial closed-loop monodromy via `hermitianClosedLoop`;
2. Transverse eigenvalue collisions (`diag(t, -t)` and coupled non-diagonal `[[0, t], [t, 0]]`)
   with certified `CollisionCluster`, `HigherOrderModel`, `RellichSplit`, explicit merge/split
   multivalued `Relation.Refinement`, and exact ordered-label swap `0 ↔ 1`;
3. Avoided crossing (`[[4, 3t], [3t, -4]]` and `[[t, 1/2], [1/2, -t]]`) with persistent
   `SeparatingGrid`, exact non-diagonal `HalfLineProjection`, exact simple eigenpair extraction,
   and zero net branch crossings;
4. Order-2 tangency (`diag(t^2, -t^2)`) with certified merge/split collision cluster, preserved
   ordered labels, and zero net crossing;
5. 3-band Hamiltonian (`diag([t], [[2, t/2], [t/2, -2]])`) combining an upward zero crossing and
   an avoided crossing, proving direct agreement between `SpectralFlow.signedFlow` and the sum
   of individual ordered branch zero-crossings (`+1`).
-/

public section

namespace Purelib.Examples.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Relation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul matrixVector matrixVector_apply scaleIdentity)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.Examples.LinearAlgebra.SpectralFlow
  (polyConst polyLinear polyQuad polyMat2 polyDiag2)

/-! ## Compact shared builders -/

/-- Compact `Fin 2` universal quantifier eliminator. -/
private theorem fin2_all {P : Fin 2 → Prop} (h0 : P ⟨0, by decide +kernel⟩) (h1 : P ⟨1, by decide +kernel⟩) :
    ∀ i : Fin 2, P i := fun ⟨iv, hiv⟩ =>
  match iv, hiv with
  | 0, _ => h0
  | 1, _ => h1
  | _ + 2, h => False.elim (by omega0)

/-- Compact `Fin 2 × Fin 2` universal quantifier eliminator. -/
private theorem fin2_pair {P : Fin 2 → Fin 2 → Prop}
    (h00 : P ⟨0, by decide +kernel⟩ ⟨0, by decide +kernel⟩) (h01 : P ⟨0, by decide +kernel⟩ ⟨1, by decide +kernel⟩)
    (h10 : P ⟨1, by decide +kernel⟩ ⟨0, by decide +kernel⟩) (h11 : P ⟨1, by decide +kernel⟩ ⟨1, by decide +kernel⟩) :
    ∀ r c : Fin 2, P r c :=
  fin2_all (fin2_all h00 h01) (fin2_all h10 h11)

/-- Compact `Fin 3` universal quantifier eliminator. -/
private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide +kernel⟩) (h1 : P ⟨1, by decide +kernel⟩) (h2 : P ⟨2, by decide +kernel⟩) :
    ∀ i : Fin 3, P i := fun ⟨iv, hiv⟩ =>
  match iv, hiv with
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | _ + 3, h => False.elim (by omega0)

/-- Compact `Fin 3` eliminator into `Type`. -/
private def fin3_elim {P : Fin 3 → Type}
    (h0 : P ⟨0, by decide +kernel⟩) (h1 : P ⟨1, by decide +kernel⟩) (h2 : P ⟨2, by decide +kernel⟩) :
    ∀ i : Fin 3, P i := fun ⟨iv, hiv⟩ =>
  match iv, hiv with
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | _ + 3, h => False.elim (by omega0)

/-- Read `CollisionCluster.rightBelow` without unfolding clearance proofs. -/
private theorem cluster_rightBelow_eq {n : Nat} {piece : RawPiece n} {h : CoefficientHermitian piece}
    {tL tC tR lo lam : Rational} (cl : CollisionCluster piece h tL tC tR)
    (hLo : cl.lamLo = lo) (hLam : cl.lam = lam) :
    cl.rightBelow = negInertiaAt (piece.eval tR) (piece.eval_hermitian h tR) lam -
      negInertiaAt (piece.eval tL) (piece.eval_hermitian h tL) lo := by
  unfold CollisionCluster.rightBelow CollisionCluster.belowCount
  rw [hLo, hLam]

/-- Read `CollisionCluster.leftBelow` without unfolding clearance proofs. -/
private theorem cluster_leftBelow_eq {n : Nat} {piece : RawPiece n} {h : CoefficientHermitian piece}
    {tL tC tR lo lam : Rational} (cl : CollisionCluster piece h tL tC tR)
    (hLo : cl.lamLo = lo) (hLam : cl.lam = lam) :
    cl.leftBelow = negInertiaAt (piece.eval tL) (piece.eval_hermitian h tL) lam -
      negInertiaAt (piece.eval tL) (piece.eval_hermitian h tL) lo := by
  unfold CollisionCluster.leftBelow CollisionCluster.belowCount
  rw [hLo, hLam]

/-- Any `RellichSplit` with equal left and right below-counts has `crossingModel.signedJump = 0`. -/
private theorem rellichSplit_signedJump_zero_of_eq {n : Nat} {piece : RawPiece n}
    {h : CoefficientHermitian piece} {tL tC tR : Rational}
    (split : RellichSplit piece h tL tC tR)
    (hEq : split.cluster.leftBelow = split.cluster.rightBelow) :
    split.crossingModel.signedJump = 0 := by
  rw [← split.sum_branchJump_eq_signedJump]
  have hAux : ∀ {m : Nat} (f : Fin m → RellichBranchSpec),
      sumFinInt (fun j => (f j).signedJump) =
        (sumFinNat (fun j => (f j).leftBelowCount) : Int) -
          (sumFinNat (fun j => (f j).rightBelowCount) : Int) := by
    intro m f
    rw [← sumFinInt_natSub]
    have hCon : ∀ {k : Nat} (g₁ g₂ : Fin k → Int),
        (∀ j, g₁ j = g₂ j) → sumFinInt g₁ = sumFinInt g₂ := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ r ih =>
          intro g₁ g₂ heq
          change g₁ 0 + sumFinInt (fun j => g₁ j.succ) = g₂ 0 + sumFinInt (fun j => g₂ j.succ)
          rw [heq 0, ih _ _ (fun j => heq j.succ)]
    exact hCon _ _ (fun j => (f j).leftBelow_sub_rightBelow_eq_signedJump.symm)
  rw [hAux, split.leftBelow_eq, split.rightBelow_eq, hEq]
  exact Int.sub_self _

/-- Length of `finRangeSlice m start len hBound` equals `len`. -/
private theorem finRangeSlice_len {m start len : Nat} (hBound : start + len ≤ m) :
    (finRangeSlice m start len hBound).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ k ih =>
      change (⟨start, by omega0⟩ :: finRangeSlice m (start + 1) k (by omega0)).length = k + 1
      rw [List.length_cons, ih]

/-- `2 × 2` concrete Gaussian matrix `[[a, b], [c, d]]`. -/
@[expose] def mat2 (a b c d : Canonical) : SquareMatrix Canonical 2 :=
  matrixOfFn fun r cIdx =>
    match r.val, cIdx.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

/-- `3 × 3` block-diagonal polynomial matrix `diag([a], [[b11, b12], [b21, b22]])`. -/
@[expose] def polyBlock1x2 (a b11 b12 b21 b22 : DensePolynomial Canonical) : PolyMatrix 3 :=
  matrixOfFn fun r cIdx =>
    match r.val, cIdx.val with
    | 0, 0 => a
    | 1, 1 => b11
    | 1, 2 => b12
    | 2, 1 => b21
    | 2, 2 => b22
    | _, _ => 0

/-- Try certifying `IntervalClearance` directly at the midpoint of `[lo, hi]`. -/
private def tryDirectClear {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (lo hi : Rational) (ord : lo ≤ hi) : Option (IntervalClearance piece h lo hi ord) :=
  let mid := (lo + hi) / 2
  let bounds := midpoint_between ord
  let ep := piece.prepareAt h mid
  match hOut : ep.outcome with
  | .clear c =>
      if hB : piece.variationSlope (parameterBox lo hi ord) * (hi - lo) ^ 2 < c.inverse.inertiaRadiusSq then
        some (.direct ord mid bounds ep c hOut hB)
      else none
  | .singular .. => none

/-- Recursive bisection builder for `IntervalClearance` with fully reducible body for compile-time checks. -/
private def buildClear {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece) :
    Nat → (lo hi : Rational) → (ord : lo ≤ hi) → Option (IntervalClearance piece h lo hi ord)
  | 0, lo, hi, ord => tryDirectClear piece h lo hi ord
  | k + 1, lo, hi, ord =>
      match tryDirectClear piece h lo hi ord with
      | some cert => some cert
      | none =>
          let mid := (lo + hi) / 2
          let bounds := midpoint_between ord
          match buildClear piece h k lo mid bounds.1, buildClear piece h k mid hi bounds.2 with
          | some l, some r => some (.split ord bounds.1 bounds.2 l r)
          | _, _ => none

/-- Extract an `IntervalClearance` from a successful `buildClear` call. -/
private def clearanceOfCertified {n : Nat} {piece : RawPiece n} {h : CoefficientHermitian piece}
    {lo hi : Rational} {ord : lo ≤ hi} (budget : Nat)
    (hOk : (buildClear piece h budget lo hi ord).isSome = true) :
    IntervalClearance piece h lo hi ord :=
  match hRes : buildClear piece h budget lo hi ord with
  | some tree => tree
  | none => False.elim (Bool.false_ne_true (by rw [hRes] at hOk; exact hOk))

/-- Identity index bijection on `Fin (2 + 0) ≃ Fin 2`. -/
private def bijectionId2 : Bijection (2 + 0) 2 where
  forward i := i
  backward i := i
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- Trivial `0 × 0` scaled inverse data with unit scalar `1` for full-rank `HigherOrderModel` collisions. -/
private def zeroDimInvData : Inverse.Scaled.Basic.ScaledInverseData Canonical 0 where
  scalar := polyConst 1
  inverse := matrixOfFn fun r _ => Fin.elim0 r

/-- Coefficientwise inverse product witness for the `0 × 0` block. -/
private def zeroDimInvProducts (M : PolyMatrix 0) :
    Inverse.Scaled.Coefficients.Products M zeroDimInvData where
  left := Basic.mul zeroDimInvData.inverse M
  left_eq := rfl
  right := Basic.mul M zeroDimInvData.inverse
  right_eq := rfl
  identity := Basic.scaleIdentity zeroDimInvData.scalar
  identity_eq := rfl
  left_identity r _ := Fin.elim0 r
  right_identity r _ := Fin.elim0 r

/-- Small symmetric collision half-width `1/40`, ensuring zero-bisection `.direct` clearance on
unit-gap reduced matrices. -/
@[expose] def collEps : Rational := (1 : Rational) / 40

/-- Build a full-multiplicity (`complement = 0`) `HigherOrderModel` for a `2 × 2` collision
`piece(t) = t^order * R` on `[-collEps, collEps]` where `R` is a constant Hermitian matrix. -/
private def mkFullCollisionModel {piece : RawPiece 2} {h : CoefficientHermitian piece}
    (order : Nat) (hOrdPos : 0 < order)
    (reduced : PolyMatrix 2) (hRedHerm : CoefficientHermitian ⟨piece.start, piece.stop, reduced⟩)
    (hCompClear : IntervalClearance
      ⟨piece.start, piece.stop, blockBB (polyPermute bijectionId2 piece.entries)⟩
      (blockBB_hermitian (piece := ⟨piece.start, piece.stop, polyPermute bijectionId2 piece.entries⟩)
        (polyPermute_hermitian bijectionId2 h)) (-collEps) collEps (by decide +kernel))
    (hRedClear : IntervalClearance ⟨piece.start, piece.stop, reduced⟩ hRedHerm
      (-collEps) collEps (by decide +kernel))
    (hDiv : ExactPolyMatrixPowDiv
      (polySchurNumerator (polyPermute bijectionId2 piece.entries) zeroDimInvData)
      (polyLinear 1 0) order reduced) :
    HigherOrderModel piece h (-collEps) collEps (by decide +kernel) where
  schur :=
    { multiplicity := 2
      complement := 0
      bijection := bijectionId2
      invData := zeroDimInvData
      invProducts := zeroDimInvProducts _
      complementClear := hCompClear
      laws :=
        { multiplicity_pos := Nat.zero_lt_succ 1
          dim_eq := rfl
          scalarReal := by decide +kernel
          scalarPosLower := by decide +kernel
          scalarPosUpper := by decide +kernel } }
  crossing :=
    { factor := polyLinear 1 0
      factorReal := by decide +kernel
      factorRising := true
      factorSigns := ⟨by decide +kernel, by decide +kernel⟩ }
  order := order
  order_pos := hOrdPos
  reduced := reduced
  exactDiv := hDiv
  reducedHermitian := hRedHerm
  reducedClear := hRedClear

/-- Build a 1-window `SpectralPartition` for a `2 × 2` Hermitian matrix whose two eigenvalues both
lie inside `(lo, hi)`. -/
private def mkSingleClusterPartition {A : SquareMatrix Canonical 2} {hA : IsHermitian A}
    (lo hi : Rational) (hOrd : lo < hi)
    (hNegLo : negInertiaAt A hA lo = 0) (hZeroLo : zeroInertiaAt A hA lo = 0)
    (hNegHi : negInertiaAt A hA hi = 2) (hZeroHi : zeroInertiaAt A hA hi = 0) :
    SpectralPartition A hA where
  outerLower := lo
  outerUpper := hi
  windows := [⟨⟨lo, hi, 2⟩, ⟨hOrd, Nat.zero_lt_succ 1, hZeroLo, hZeroHi, by rw [hNegHi, hNegLo]⟩⟩]
  ordered := ⟨Basic.le_refl _, Basic.le_refl _⟩
  totalMultiplicity := rfl
  gapFree := fun i => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact hNegLo
    | succ iv' =>
        have hBad : iv' + 1 < 1 := hiv
        exact False.elim (by omega0)

/-- Build a 2-window `SpectralPartition` for a `2 × 2` Hermitian matrix with one eigenvalue in
`(lo, mid)` and one eigenvalue in `(mid, hi)`. -/
private def mkTwoBandPartition {A : SquareMatrix Canonical 2} {hA : IsHermitian A}
    (lo mid hi : Rational) (hLoMid : lo < mid) (hMidHi : mid < hi)
    (hNegLo : negInertiaAt A hA lo = 0) (hZeroLo : zeroInertiaAt A hA lo = 0)
    (hNegMid : negInertiaAt A hA mid = 1) (hZeroMid : zeroInertiaAt A hA mid = 0)
    (hNegHi : negInertiaAt A hA hi = 2) (hZeroHi : zeroInertiaAt A hA hi = 0) :
    SpectralPartition A hA where
  outerLower := lo
  outerUpper := hi
  windows :=
    [⟨⟨lo, mid, 1⟩, ⟨hLoMid, Nat.zero_lt_succ 0, hZeroLo, hZeroMid, by rw [hNegMid, hNegLo]⟩⟩,
     ⟨⟨mid, hi, 1⟩, ⟨hMidHi, Nat.zero_lt_succ 0, hZeroMid, hZeroHi, by rw [hNegHi, hNegMid]⟩⟩]
  ordered := ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩
  totalMultiplicity := rfl
  gapFree := fun i => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => exact hNegLo
    | succ iv' =>
        cases iv' with
        | zero => exact hNegMid
        | succ iv'' =>
            have hBad : iv'' + 2 < 2 := hiv
            exact False.elim (by omega0)

/-- Any two equal matrices satisfy `LoewnerLe A B` trivially since `B - A = 0`. -/
private theorem loewnerLe_of_eq {n : Nat} {A B : SquareMatrix Canonical n} (hEq : A = B) :
    LoewnerLe A B := by
  subst hEq
  intro v
  have hDiffZero : SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg A) = zeroMatrix n := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
    unfold zeroMatrix
    rw [matrixOfFn_apply]
    ring1
  rw [hDiffZero]
  have hQuadZero : (quadraticForm (zeroMatrix n) v).re = 0 := by
    have hMV : matrixVector (zeroMatrix n) v =
        Vector.Basic.vectorOfFn (n := n) fun _ => (0 : Canonical) := by
      apply Vector.Basic.vector_ext
      intro i
      rw [matrixVector_apply, Vector.Basic.vectorOfFn_apply]
      have hTerm : ∀ j : Fin n, zeroMatrix n i j * v j = 0 := fun j => by
        unfold zeroMatrix; rw [matrixOfFn_apply, zero_mul]
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_congr hTerm]
      exact Purelib.Algebra.FiniteSum.Fin.sumFin_zero
    unfold quadraticForm Purelib.LinearAlgebra.Vector.Dot.dot
    rw [hMV]
    have hTerm : ∀ i : Fin n,
        conjugateVector v i *
          (Vector.Basic.vectorOfFn (n := n) (fun _ => (0 : Canonical)) i) = 0 :=
      fun i => by rw [Vector.Basic.vectorOfFn_apply, mul_zero]
    rw [Purelib.Algebra.FiniteSum.Fin.sumFin_congr hTerm, Purelib.Algebra.FiniteSum.Fin.sumFin_zero]
    rfl
  rw [hQuadZero]

/-! ## Example 1: Separated 2×2 family, exact eigenprojections, and trivial closed-loop monodromy -/

/-- Forward half of the separated `2 × 2` Hermitian loop: `H₁(t) = diag(t/4 - 40, t/4 + 40)` on `[-1, 1]`. -/
@[expose] def separatedPiece1 : RawPiece 2 :=
  ⟨-1, 1, polyDiag2 (polyLinear ((1 : Rational) / 4) (-40)) (polyLinear ((1 : Rational) / 4) 40)⟩

/-- Return half of the separated `2 × 2` Hermitian loop: `H₂(t) = diag((2 - t)/4 - 40, (2 - t)/4 + 40)`
on `[1, 3]`, satisfying `H₂(1) = H₁(1)` and `H₂(3) = H₁(-1)`. -/
@[expose] def separatedPiece2 : RawPiece 2 :=
  ⟨1, 3, polyDiag2
    (polyLinear (-(1 : Rational) / 4) (-(79 : Rational) / 2))
    (polyLinear (-(1 : Rational) / 4) ((81 : Rational) / 2))⟩

/-- Coefficientwise Hermiticity of `separatedPiece1`. -/
theorem separatedPiece1_hermitian : CoefficientHermitian separatedPiece1 :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Coefficientwise Hermiticity of `separatedPiece2`. -/
theorem separatedPiece2_hermitian : CoefficientHermitian separatedPiece2 :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Separating threshold grid `[-80, 0, 80]` for `separatedPiece1` across `[-1, 1]`. -/
def separatedGrid1 : SeparatingGrid separatedPiece1 separatedPiece1_hermitian (-1) 1 (by decide +kernel) where
  bands := 2
  threshold j :=
    match j.val with
    | 0 => -80
    | 1 => 0
    | _ => 80
  strictMono := fin2_all (by decide +kernel) (by decide +kernel)
  clearance := fin3_elim
    (clearanceOfCertified (piece := shiftScalarPiece separatedPiece1 (-80))
      (h := shiftScalarPiece_hermitian separatedPiece1_hermitian (-80))
      (lo := -1) (hi := 1) (ord := by decide +kernel) 1 (by decide +kernel))
    (clearanceOfCertified (piece := shiftScalarPiece separatedPiece1 0)
      (h := shiftScalarPiece_hermitian separatedPiece1_hermitian 0)
      (lo := -1) (hi := 1) (ord := by decide +kernel) 1 (by decide +kernel))
    (clearanceOfCertified (piece := shiftScalarPiece separatedPiece1 80)
      (h := shiftScalarPiece_hermitian separatedPiece1_hermitian 80)
      (lo := -1) (hi := 1) (ord := by decide +kernel) 1 (by decide +kernel))
  belowAll := by decide +kernel
  aboveAll := by decide +kernel
  nonempty := fin2_all (by decide +kernel) (by decide +kernel)

/-- Separating threshold grid `[-80, 0, 80]` for `separatedPiece2` across `[1, 3]`. -/
def separatedGrid2 : SeparatingGrid separatedPiece2 separatedPiece2_hermitian 1 3 (by decide +kernel) where
  bands := 2
  threshold j :=
    match j.val with
    | 0 => -80
    | 1 => 0
    | _ => 80
  strictMono := fin2_all (by decide +kernel) (by decide +kernel)
  clearance := fin3_elim
    (clearanceOfCertified (piece := shiftScalarPiece separatedPiece2 (-80))
      (h := shiftScalarPiece_hermitian separatedPiece2_hermitian (-80))
      (lo := 1) (hi := 3) (ord := by decide +kernel) 1 (by decide +kernel))
    (clearanceOfCertified (piece := shiftScalarPiece separatedPiece2 0)
      (h := shiftScalarPiece_hermitian separatedPiece2_hermitian 0)
      (lo := 1) (hi := 3) (ord := by decide +kernel) 1 (by decide +kernel))
    (clearanceOfCertified (piece := shiftScalarPiece separatedPiece2 80)
      (h := shiftScalarPiece_hermitian separatedPiece2_hermitian 80)
      (lo := 1) (hi := 3) (ord := by decide +kernel) 1 (by decide +kernel))
  belowAll := by decide +kernel
  aboveAll := by decide +kernel
  nonempty := fin2_all (by decide +kernel) (by decide +kernel)

/-- Endpoint agreement `separatedPiece1.eval 1 = separatedPiece2.eval 1` at the loop join. -/
theorem separatedLoop_join_eq : separatedPiece1.eval 1 = separatedPiece2.eval 1 :=
  SquareMatrix.matrix_ext (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Closed-loop endpoint agreement `separatedPiece2.eval 3 = separatedPiece1.eval (-1)`. -/
theorem separatedLoop_close_eq : separatedPiece2.eval 3 = separatedPiece1.eval (-1) :=
  SquareMatrix.matrix_ext (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Equal window lengths between `separatedGrid1` and `separatedGrid2` partitions at the join `t = 1`. -/
theorem separatedLoop_join_len :
    (separatedGrid1.partitionAt 1 ⟨by decide +kernel, _root_.le_refl 1⟩).windows.length =
      (separatedGrid2.partitionAt 1 ⟨_root_.le_refl 1, by decide +kernel⟩).windows.length :=
  (separatedGrid1.partitionAt_count _ _).trans (separatedGrid2.partitionAt_count _ _).symm

/-- Equal band multiplicities across the join of `separatedGrid1` and `separatedGrid2`. -/
theorem separatedLoop_join_mult
    (i : Fin (separatedGrid1.partitionAt 1 ⟨by decide +kernel, _root_.le_refl 1⟩).windows.length) :
    ((separatedGrid1.partitionAt 1 ⟨by decide +kernel, _root_.le_refl 1⟩).windows[i.val]).candidate.multiplicity =
      ((separatedGrid2.partitionAt 1 ⟨_root_.le_refl 1, by decide +kernel⟩).windows[i.val]'(by
        have h := separatedLoop_join_len; have hi := i.isLt; omega0)).candidate.multiplicity := by
  have hL1 := separatedGrid1.partitionAt_count 1 ⟨by decide +kernel, _root_.le_refl 1⟩
  have hC1 := separatedGrid1.partitionAt_candidate 1 ⟨by decide +kernel, _root_.le_refl 1⟩ i
  have hC2 := separatedGrid2.partitionAt_candidate 1 ⟨_root_.le_refl 1, by decide +kernel⟩
    ⟨i.val, by
      change i.val < (separatedGrid2.partitionAt 1 ⟨_root_.le_refl 1, by decide +kernel⟩).windows.length
      have h := separatedLoop_join_len; have hi := i.isLt; omega0⟩
  change ((separatedGrid1.partitionAt 1 ⟨by decide +kernel, _root_.le_refl 1⟩).windows[i.val]).candidate = _ at hC1
  change ((separatedGrid2.partitionAt 1 ⟨_root_.le_refl 1, by decide +kernel⟩).windows[i.val]'(by
    have h := separatedLoop_join_len; have hi := i.isLt; omega0)).candidate = _ at hC2
  rw [hC1, hC2]
  have hi2 : i.val < 2 := by
    have hL1' : (separatedGrid1.partitionAt 1 ⟨by decide +kernel, _root_.le_refl 1⟩).windows.length = 2 := hL1
    have hi := i.isLt
    omega0
  have hEq : ∀ k : Fin 2,
      (separatedGrid1.bandCandidate k).multiplicity =
        (separatedGrid2.bandCandidate k).multiplicity :=
    fin2_all (by decide +kernel) (by decide +kernel)
  exact hEq ⟨i.val, hi2⟩

/-- Two-step collision-free `ContinuationChain` traversing the closed separated Hermitian loop
from `t = -1` to `t = 1` and back from `t = 1` to `t = 3`. -/
def separatedLoopChain :
    ContinuationChain
      (separatedPiece1.eval_hermitian separatedPiece1_hermitian (-1))
      (separatedPiece2.eval_hermitian separatedPiece2_hermitian 3)
      (separatedGrid1.partitionAt (-1) ⟨_root_.le_refl (-1), by decide +kernel⟩)
      (separatedGrid2.partitionAt 3 ⟨by decide +kernel, _root_.le_refl 3⟩) :=
  ContinuationChain.trans
    (ContinuationChain.step separatedGrid1)
    ⟨separatedLoop_join_eq, separatedLoop_join_len, separatedLoop_join_mult⟩
    (ContinuationChain.step separatedGrid2)

/-- `Relation.Loop.CollisionFreeLoop` certificate for the closed separated `2 × 2` Hermitian loop. -/
def separatedClosedLoop :
    Loop.CollisionFreeLoop (closedHermitianRefinement separatedLoopChain) :=
  hermitianClosedLoop separatedLoopChain

/-- Closed separated Hermitian loop induces the identity permutation on ordered real eigenvalues. -/
theorem separatedClosedLoop_trivial
    (label : Fin (separatedGrid1.partitionAt (-1) ⟨_root_.le_refl (-1), by decide +kernel⟩).toPathFibre.count) :
    separatedClosedLoop.permutation.forward label = label :=
  hermitianClosedLoop_permutation_eq_id separatedLoopChain label

/-- Midpoint matrix `H₁(0) = diag(-40, 40)` of the separated family. -/
@[expose] def separatedMidMatrix : SquareMatrix Canonical 2 :=
  separatedPiece1.eval 0

/-- Hermiticity of `separatedMidMatrix`. -/
theorem separatedMidMatrix_hermitian : IsHermitian separatedMidMatrix :=
  separatedPiece1.eval_hermitian separatedPiece1_hermitian 0

/-- Exact `HalfLineProjection` for `H₁(0) = diag(-40, 40)` at `μ = -80`, `0`, and `80`. -/
def separatedMidHalfLine (μ : Rational) (hSep : ∀ i : Fin 2,
    (separatedMidMatrix i i).re ≤ μ - 1 ∨ μ + 1 ≤ (separatedMidMatrix i i).re) :
    HalfLineProjection separatedMidMatrix separatedMidMatrix_hermitian μ :=
  HalfLineProjection.ofDiagonal separatedMidMatrix separatedMidMatrix_hermitian
    (fin2_pair (fun h => (h rfl).elim) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel) (fun h => (h rfl).elim))
    (fin2_all (by decide +kernel) (by decide +kernel))
    μ 1 (by decide +kernel) hSep

/-- Exact `ClusterProjection` onto the lower simple band `(-80, 0)` of `H₁(0) = diag(-40, 40)`. -/
def separatedLowerBandProj :
    ClusterProjection separatedMidMatrix separatedMidMatrix_hermitian ⟨-80, 0, 1⟩ where
  witness := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  lowerProj := separatedMidHalfLine (-80) (fin2_all (Or.inr (by decide +kernel)) (Or.inr (by decide +kernel)))
  upperProj := separatedMidHalfLine 0 (fin2_all (Or.inl (by decide +kernel)) (Or.inr (by decide +kernel)))

/-- Exact `ClusterProjection` onto the upper simple band `(0, 80)` of `H₁(0) = diag(-40, 40)`. -/
def separatedUpperBandProj :
    ClusterProjection separatedMidMatrix separatedMidMatrix_hermitian ⟨0, 80, 1⟩ where
  witness := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  lowerProj := separatedMidHalfLine 0 (fin2_all (Or.inl (by decide +kernel)) (Or.inr (by decide +kernel)))
  upperProj := separatedMidHalfLine 80 (fin2_all (Or.inl (by decide +kernel)) (Or.inl (by decide +kernel)))

/-- Exact simple eigenpair extracted from `separatedLowerBandProj`, certifying `H₁(0) v = λ v`
with `λ ∈ (-80, 0)`. -/
def separatedLowerEigenpair :
    SimpleEigenpair separatedMidMatrix separatedMidMatrix_hermitian ⟨-80, 0, 1⟩ :=
  extractExactSimpleEigenpair separatedLowerBandProj rfl

/-- Exact spectral-projection laws and simple eigenpair enclosure for `H₁(0) = diag(-40, 40)`. -/
theorem separatedMid_projection_and_eigenpair :
    mul separatedLowerBandProj.proj separatedUpperBandProj.proj = zeroMatrix 2 ∧
    SquareMatrix.Arithmetic.add separatedLowerBandProj.proj separatedUpperBandProj.proj =
      scaleIdentity (n := 2) (1 : Canonical) ∧
    (-80 : Rational) < separatedLowerEigenpair.rayleigh ∧
    separatedLowerEigenpair.rayleigh < 0 := by
  have hOrth : mul separatedLowerBandProj.proj separatedUpperBandProj.proj = zeroMatrix 2 :=
    (ClusterProjection.pairwise_orthogonal (Basic.le_refl 0)
      separatedLowerBandProj separatedUpperBandProj).1
  have hEnc := extractExactSimpleEigenpair_between separatedLowerBandProj rfl
  have hSum : SquareMatrix.Arithmetic.add separatedLowerBandProj.proj separatedUpperBandProj.proj =
      scaleIdentity (n := 2) (1 : Canonical) :=
    SquareMatrix.matrix_ext (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact ⟨hOrth, hSum, hEnc.1, hEnc.2⟩

/-! ## Example 2: Transverse eigenvalue collisions (diagonal and coupled non-diagonal) -/

/-- Example 2a: diagonal transverse collision `diag(t, -t)` on `[-1, 1]` colliding at `(0, 0)`. -/
@[expose] def transverseDiagPiece : RawPiece 2 :=
  ⟨-1, 1, polyDiag2 (polyLinear 1 0) (polyLinear (-1) 0)⟩

/-- Hermiticity of `transverseDiagPiece`. -/
theorem transverseDiagPiece_hermitian : CoefficientHermitian transverseDiagPiece :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Isolated collision cluster `(-2, 2)` around `λ = 0` for `diag(t, -t)` on `[-collEps, collEps]`. -/
def transverseDiagCluster :
    CollisionCluster transverseDiagPiece transverseDiagPiece_hermitian (-collEps) 0 collEps where
  lamLo := -2
  lam := 0
  lamHi := 2
  clusterMult := 2
  laws :=
    { left_le_coll := by decide +kernel
      coll_le_right := by decide +kernel
      lo_lt_lam := by decide +kernel
      lam_lt_hi := by decide +kernel
      clusterMult_pos := Nat.zero_lt_succ 1
      clusterMult_eq := by decide +kernel }
  lowerClear := clearanceOfCertified 0 (by decide +kernel)
  upperClear := clearanceOfCertified 0 (by decide +kernel)

/-- Order-1 `HigherOrderModel` for `diag(t, -t)` with reduced constant matrix `diag(1, -1)`. -/
def transverseDiagModel :
    HigherOrderModel (shiftScalarPiece transverseDiagPiece 0)
      (shiftScalarPiece_hermitian transverseDiagPiece_hermitian 0) (-collEps) collEps (by decide +kernel) :=
  mkFullCollisionModel 1 (Nat.zero_lt_succ 0)
    (polyDiag2 (polyConst 1) (polyConst (-1)))
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (clearanceOfCertified 0 (by decide +kernel))
    (clearanceOfCertified 0 (by decide +kernel))
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Certified `RellichSplit` for `diag(t, -t)` via `RellichSplit.ofHigherOrder`. -/
def transverseDiagRellich :
    RellichSplit transverseDiagPiece transverseDiagPiece_hermitian (-collEps) 0 collEps :=
  have hR : transverseDiagCluster.rightBelow = 1 := by
    rw [cluster_rightBelow_eq transverseDiagCluster rfl rfl]
    decide +kernel
  have hL : transverseDiagCluster.leftBelow = 1 := by
    rw [cluster_leftBelow_eq transverseDiagCluster rfl rfl]
    decide +kernel
  RellichSplit.ofHigherOrder transverseDiagCluster transverseDiagModel rfl
    (fun _ => by rw [hR, hL]; rfl)

/-- Three-time merge/split partition family for `diag(t, -t)` at `t = -collEps, 0, collEps`. -/
def transverseDiagSplitPartitions :
    CollisionSplitPartitions transverseDiagPiece transverseDiagPiece_hermitian (-collEps) 0 collEps
      transverseDiagCluster where
  leftPart := mkTwoBandPartition (-2) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  midPart := mkSingleClusterPartition (-2) 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rightPart := mkTwoBandPartition (-2) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  counts :=
    { belowOuter := 0
      aboveOuter := 0
      incoming := ⟨2, Nat.zero_lt_succ 1⟩
      outgoing := ⟨2, Nat.zero_lt_succ 1⟩ }
  agreement :=
    { leftLen := rfl
      midLen := rfl
      rightLen := rfl
      lowerOuter_left_mid _ hi := False.elim (Nat.not_lt_zero _ hi)
      lowerOuter_mid_right _ hi := False.elim (Nat.not_lt_zero _ hi)
      upperOuter_left_mid _ hj := False.elim (Nat.not_lt_zero _ hj)
      upperOuter_mid_right _ hj := False.elim (Nat.not_lt_zero _ hj)
      midCluster_eq := rfl
      leftCluster_inside k hk := by
        cases k with
        | zero => exact ⟨Basic.le_refl _, show (0 : Rational) ≤ 2 by decide +kernel⟩
        | succ k' =>
            cases k' with
            | zero => exact ⟨show (-2 : Rational) ≤ 0 by decide +kernel, Basic.le_refl _⟩
            | succ _ => dsimp only at hk; omega0
      rightCluster_inside k hk := by
        cases k with
        | zero => exact ⟨Basic.le_refl _, show (0 : Rational) ≤ 2 by decide +kernel⟩
        | succ k' =>
            cases k' with
            | zero => exact ⟨show (-2 : Rational) ≤ 0 by decide +kernel, Basic.le_refl _⟩
            | succ _ => dsimp only at hk; omega0 }

/-- Diagonal transverse collision `diag(t, -t)` swaps ordered labels `0 ↔ 1`, has zero net jump,
and exhibits genuine multivalued branching of length `2` through the collision cluster. -/
theorem transverseDiag_swaps_and_branches :
    (∀ i : Fin transverseDiagRellich.cluster.clusterMult,
      (transverseDiagRellich.exchangePermutation.forward i).val =
        transverseDiagRellich.cluster.clusterMult - 1 - i.val) ∧
    transverseDiagRellich.crossingModel.signedJump = 0 ∧
    (∀ i : Fin transverseDiagSplitPartitions.leftPart.toPathFibre.count,
      (transverseDiagSplitPartitions.composedRefinement.continues i).length = 2) := by
  have hRev : ∀ i : Fin transverseDiagRellich.cluster.clusterMult,
      (transverseDiagRellich.exchangePermutation.forward i).val =
        transverseDiagRellich.cluster.clusterMult - 1 - i.val := by
    intro i
    exact congrArg Fin.val (transverseDiagRellich.oddOrder_reverses_order rfl i)
  have hJump : transverseDiagRellich.crossingModel.signedJump = 0 := by
    apply rellichSplit_signedJump_zero_of_eq
    have hR : transverseDiagCluster.rightBelow = 1 := by
      rw [cluster_rightBelow_eq transverseDiagCluster rfl rfl]; decide +kernel
    have hL : transverseDiagCluster.leftBelow = 1 := by
      rw [cluster_leftBelow_eq transverseDiagCluster rfl rfl]; decide +kernel
    exact hL.trans hR.symm
  have hBranch : ∀ i : Fin transverseDiagSplitPartitions.leftPart.toPathFibre.count,
      (transverseDiagSplitPartitions.composedRefinement.continues i).length = 2 := by
    intro i
    have hL : transverseDiagSplitPartitions.leftPart.toPathFibre.count = 2 :=
      transverseDiagSplitPartitions.agreement.leftLen
    have hC := transverseDiagSplitPartitions.composedRefinement_cluster_branch i
      (Nat.zero_le _) (by change i.val < 0 + 2; omega0)
    rw [hC, finRangeSlice_len]
    rfl
  exact ⟨hRev, hJump, hBranch⟩

/-- Example 2b: coupled non-diagonal Hermitian transverse collision `[[0, t], [t, 0]]` on `[-1, 1]`. -/
@[expose] def transverseCoupledPiece : RawPiece 2 :=
  ⟨-1, 1, polyMat2 0 (polyLinear 1 0) (polyLinear 1 0) 0⟩

/-- Hermiticity of `transverseCoupledPiece`. -/
theorem transverseCoupledPiece_hermitian : CoefficientHermitian transverseCoupledPiece :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Isolated collision cluster `(-2, 2)` around `λ = 0` for `[[0, t], [t, 0]]` on `[-collEps, collEps]`. -/
def transverseCoupledCluster :
    CollisionCluster transverseCoupledPiece transverseCoupledPiece_hermitian (-collEps) 0 collEps where
  lamLo := -2
  lam := 0
  lamHi := 2
  clusterMult := 2
  laws :=
    { left_le_coll := by decide +kernel
      coll_le_right := by decide +kernel
      lo_lt_lam := by decide +kernel
      lam_lt_hi := by decide +kernel
      clusterMult_pos := Nat.zero_lt_succ 1
      clusterMult_eq := by decide +kernel }
  lowerClear := clearanceOfCertified 0 (by decide +kernel)
  upperClear := clearanceOfCertified 0 (by decide +kernel)

/-- Order-1 `HigherOrderModel` for `[[0, t], [t, 0]]` with reduced constant matrix `[[0, 1], [1, 0]]`. -/
def transverseCoupledModel :
    HigherOrderModel (shiftScalarPiece transverseCoupledPiece 0)
      (shiftScalarPiece_hermitian transverseCoupledPiece_hermitian 0) (-collEps) collEps (by decide +kernel) :=
  mkFullCollisionModel 1 (Nat.zero_lt_succ 0)
    (polyMat2 0 (polyConst 1) (polyConst 1) 0)
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (clearanceOfCertified 0 (by decide +kernel))
    (clearanceOfCertified 3 (by decide +kernel))
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Certified `RellichSplit` for coupled non-diagonal `[[0, t], [t, 0]]`. -/
def transverseCoupledRellich :
    RellichSplit transverseCoupledPiece transverseCoupledPiece_hermitian (-collEps) 0 collEps :=
  have hR : transverseCoupledCluster.rightBelow = 1 := by
    rw [cluster_rightBelow_eq transverseCoupledCluster rfl rfl]
    decide +kernel
  have hL : transverseCoupledCluster.leftBelow = 1 := by
    rw [cluster_leftBelow_eq transverseCoupledCluster rfl rfl]
    decide +kernel
  RellichSplit.ofHigherOrder transverseCoupledCluster transverseCoupledModel rfl
    (fun _ => by rw [hR, hL]; rfl)

/-- Three-time merge/split partition family for coupled `[[0, t], [t, 0]]` at `t = -collEps, 0, collEps`. -/
def transverseCoupledSplitPartitions :
    CollisionSplitPartitions transverseCoupledPiece transverseCoupledPiece_hermitian (-collEps) 0 collEps
      transverseCoupledCluster where
  leftPart := mkTwoBandPartition (-2) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  midPart := mkSingleClusterPartition (-2) 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rightPart := mkTwoBandPartition (-2) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  counts :=
    { belowOuter := 0
      aboveOuter := 0
      incoming := ⟨2, Nat.zero_lt_succ 1⟩
      outgoing := ⟨2, Nat.zero_lt_succ 1⟩ }
  agreement :=
    { leftLen := rfl
      midLen := rfl
      rightLen := rfl
      lowerOuter_left_mid _ hi := False.elim (Nat.not_lt_zero _ hi)
      lowerOuter_mid_right _ hi := False.elim (Nat.not_lt_zero _ hi)
      upperOuter_left_mid _ hj := False.elim (Nat.not_lt_zero _ hj)
      upperOuter_mid_right _ hj := False.elim (Nat.not_lt_zero _ hj)
      midCluster_eq := rfl
      leftCluster_inside k hk := by
        cases k with
        | zero => exact ⟨Basic.le_refl _, show (0 : Rational) ≤ 2 by decide +kernel⟩
        | succ k' =>
            cases k' with
            | zero => exact ⟨show (-2 : Rational) ≤ 0 by decide +kernel, Basic.le_refl _⟩
            | succ _ => dsimp only at hk; omega0
      rightCluster_inside k hk := by
        cases k with
        | zero => exact ⟨Basic.le_refl _, show (0 : Rational) ≤ 2 by decide +kernel⟩
        | succ k' =>
            cases k' with
            | zero => exact ⟨show (-2 : Rational) ≤ 0 by decide +kernel, Basic.le_refl _⟩
            | succ _ => dsimp only at hk; omega0 }

/-- Coupled non-diagonal crossing `[[0, t], [t, 0]]` swaps ordered labels `0 ↔ 1`, has zero net jump,
and exhibits genuine multivalued branching of length `2` through the collision cluster. -/
theorem transverseCoupled_swaps_and_branches :
    (∀ i : Fin transverseCoupledRellich.cluster.clusterMult,
      (transverseCoupledRellich.exchangePermutation.forward i).val =
        transverseCoupledRellich.cluster.clusterMult - 1 - i.val) ∧
    transverseCoupledRellich.crossingModel.signedJump = 0 ∧
    (∀ i : Fin transverseCoupledSplitPartitions.leftPart.toPathFibre.count,
      (transverseCoupledSplitPartitions.composedRefinement.continues i).length = 2) := by
  have hRev : ∀ i : Fin transverseCoupledRellich.cluster.clusterMult,
      (transverseCoupledRellich.exchangePermutation.forward i).val =
        transverseCoupledRellich.cluster.clusterMult - 1 - i.val := by
    intro i
    exact congrArg Fin.val (transverseCoupledRellich.oddOrder_reverses_order rfl i)
  have hJump : transverseCoupledRellich.crossingModel.signedJump = 0 := by
    apply rellichSplit_signedJump_zero_of_eq
    have hR : transverseCoupledCluster.rightBelow = 1 := by
      rw [cluster_rightBelow_eq transverseCoupledCluster rfl rfl]; decide +kernel
    have hL : transverseCoupledCluster.leftBelow = 1 := by
      rw [cluster_leftBelow_eq transverseCoupledCluster rfl rfl]; decide +kernel
    exact hL.trans hR.symm
  have hBranch : ∀ i : Fin transverseCoupledSplitPartitions.leftPart.toPathFibre.count,
      (transverseCoupledSplitPartitions.composedRefinement.continues i).length = 2 := by
    intro i
    have hL : transverseCoupledSplitPartitions.leftPart.toPathFibre.count = 2 :=
      transverseCoupledSplitPartitions.agreement.leftLen
    have hC := transverseCoupledSplitPartitions.composedRefinement_cluster_branch i
      (Nat.zero_le _) (by change i.val < 0 + 2; omega0)
    rw [hC, finRangeSlice_len]
    rfl
  exact ⟨hRev, hJump, hBranch⟩

/-! ## Example 3: Avoided crossing with persistent separation, exact projection, and zero flow -/

/-- Avoided crossing `[[4, 3 t], [3 t, -4]]` on `[-1, 1]` with uniform gap `≥ 4` at `λ = 0`
and exact Pythagorean spectrum `±5` at `t = ±1`. -/
@[expose] def avoidedCrossingPiece : RawPiece 2 :=
  ⟨-1, 1, polyMat2
    (polyConst 4) (polyLinear 3 0)
    (polyLinear 3 0) (polyConst (-4))⟩

/-- Classic narrow-gap avoided crossing `[[t, 1/2], [1/2, -t]]` on `[-1, 1]` for runtime tests. -/
@[expose] def avoidedCrossingClassicPiece : RawPiece 2 :=
  ⟨-1, 1, polyMat2
    (polyLinear 1 0) (polyConst ((1 : Rational) / 2))
    (polyConst ((1 : Rational) / 2)) (polyLinear (-1) 0)⟩

/-- Hermiticity of `avoidedCrossingPiece`. -/
theorem avoidedCrossingPiece_hermitian : CoefficientHermitian avoidedCrossingPiece :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Hermiticity of `avoidedCrossingClassicPiece`. -/
theorem avoidedCrossingClassicPiece_hermitian : CoefficientHermitian avoidedCrossingClassicPiece :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Certified `IntervalClearance` of `avoidedCrossingPiece` at `λ = 0` across `[-collEps, collEps]`. -/
def avoidedCrossingZeroClear :
    IntervalClearance (shiftScalarPiece avoidedCrossingPiece 0)
      (shiftScalarPiece_hermitian avoidedCrossingPiece_hermitian 0) (-collEps) collEps (by decide +kernel) :=
  clearanceOfCertified (piece := shiftScalarPiece avoidedCrossingPiece 0)
    (h := shiftScalarPiece_hermitian avoidedCrossingPiece_hermitian 0) 0 (by decide +kernel)

/-- Persistent separating threshold grid `[-8, 0, 8]` for `avoidedCrossingPiece` across `[-collEps, collEps]`. -/
def avoidedCrossingGrid :
    SeparatingGrid avoidedCrossingPiece avoidedCrossingPiece_hermitian (-collEps) collEps (by decide +kernel) where
  bands := 2
  threshold j :=
    match j.val with
    | 0 => -8
    | 1 => 0
    | _ => 8
  strictMono := fin2_all (by decide +kernel) (by decide +kernel)
  clearance := fin3_elim
    (clearanceOfCertified (piece := shiftScalarPiece avoidedCrossingPiece (-8))
      (h := shiftScalarPiece_hermitian avoidedCrossingPiece_hermitian (-8))
      (lo := -collEps) (hi := collEps) (ord := by decide +kernel) 0 (by decide +kernel))
    avoidedCrossingZeroClear
    (clearanceOfCertified (piece := shiftScalarPiece avoidedCrossingPiece 8)
      (h := shiftScalarPiece_hermitian avoidedCrossingPiece_hermitian 8)
      (lo := -collEps) (hi := collEps) (ord := by decide +kernel) 0 (by decide +kernel))
  belowAll := by decide +kernel
  aboveAll := by decide +kernel
  nonempty := fin2_all (by decide +kernel) (by decide +kernel)

/-- Zero spectral flow across the avoided crossing: both endpoint negative branch counts match,
every individual ordered branch has net zero crossing `0`, and the total branch crossing sum is `0`. -/
theorem avoidedCrossing_zero_flow
    (zpStart : ZeroSeparatedPartition (avoidedCrossingPiece.eval (-collEps))
      (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian (-collEps)))
    (zpEnd : ZeroSeparatedPartition (avoidedCrossingPiece.eval collEps)
      (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian collEps)) :
    zpStart.negBranchCount = zpEnd.negBranchCount ∧
      (∀ k : Fin 2, orderedBranchNetCrossing zpStart zpEnd k = 0) ∧
      sumFinInt (orderedBranchNetCrossing zpStart zpEnd) = 0 :=
  clear_interval_branch_crossings_zero
    (clearanceOfCertified (piece := avoidedCrossingPiece)
      (h := avoidedCrossingPiece_hermitian) (lo := -collEps) (hi := collEps)
      (ord := by decide +kernel) 0 (by decide +kernel))
    zpStart zpEnd

/-- Exact non-diagonal spectral projection `P_{< 0} = (1/10) * [[1, -3], [-3, 9]]` for
`avoidedCrossingPiece.eval 1 = [[4, 3], [3, -4]]`. -/
@[expose] def avoidedEndProjMat : SquareMatrix Canonical 2 :=
  mat2 ⟨(1 : Rational) / 10, 0⟩ ⟨-(3 : Rational) / 10, 0⟩
    ⟨-(3 : Rational) / 10, 0⟩ ⟨(9 : Rational) / 10, 0⟩

/-- Certified non-diagonal `HalfLineProjection` at `μ = 0` for `avoidedCrossingPiece.eval 1`. -/
def avoidedEndHalfLineZero :
    HalfLineProjection (avoidedCrossingPiece.eval 1)
      (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian 1) 0 :=
  HalfLineProjection.ofCertifiedMatrix
    (avoidedCrossingPiece.eval 1)
    (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian 1)
    0 5 (by decide +kernel)
    avoidedEndProjMat
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (SquareMatrix.matrix_ext
      (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    (SquareMatrix.matrix_ext
      (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    (loewnerLe_of_eq
      (SquareMatrix.matrix_ext
        (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))
    (loewnerLe_of_eq
      (SquareMatrix.matrix_ext
        (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))

/-- Exact `ClusterProjection` onto the lower simple band of `avoidedCrossingPiece.eval 1`
bounded below by `-strictSpectralRadius` and above by `0`. -/
def avoidedEndLowerBandProj :
    ClusterProjection (avoidedCrossingPiece.eval 1)
      (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian 1)
      ⟨-strictSpectralRadius (avoidedCrossingPiece.eval 1), 0, 1⟩ where
  witness := ⟨by decide +kernel, Nat.zero_lt_succ 0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  lowerProj := halfLineProjection_zero_below_radius (avoidedCrossingPiece.eval 1)
    (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian 1)
  upperProj := avoidedEndHalfLineZero

/-- Exact simple eigenpair extracted from the non-diagonal avoided-crossing projection at `t = 1`. -/
def avoidedEndLowerEigenpair :
    SimpleEigenpair (avoidedCrossingPiece.eval 1)
      (avoidedCrossingPiece.eval_hermitian avoidedCrossingPiece_hermitian 1)
      ⟨-strictSpectralRadius (avoidedCrossingPiece.eval 1), 0, 1⟩ :=
  extractExactSimpleEigenpair avoidedEndLowerBandProj rfl

/-- Exact eigenvalue check for the extracted non-diagonal eigenpair at `t = 1`:
`-strictSpectralRadius < λ₀ < 0` and exact eigenprojection rotation `P_{< 0}(1) ≠ diag(0, 1)`. -/
theorem avoidedEndLowerEigenpair_between :
    -strictSpectralRadius (avoidedCrossingPiece.eval 1) < avoidedEndLowerEigenpair.rayleigh ∧
      avoidedEndLowerEigenpair.rayleigh < 0 ∧
      avoidedEndHalfLineZero.proj ⟨0, by decide +kernel⟩ ⟨1, by decide +kernel⟩ ≠ 0 :=
  ⟨(extractExactSimpleEigenpair_between avoidedEndLowerBandProj rfl).1,
   (extractExactSimpleEigenpair_between avoidedEndLowerBandProj rfl).2,
   by decide +kernel⟩

/-! ## Example 4: Order-2 tangency `diag(t^2, -t^2)` -/

/-- Order-2 tangency `diag(t^2, -t^2)` on `[-1, 1]` colliding tangentially at `(0, 0)`. -/
@[expose] def tangencyDiagPiece : RawPiece 2 :=
  ⟨-1, 1, polyDiag2 (polyQuad 1 0 0) (polyQuad (-1) 0 0)⟩

/-- Hermiticity of `tangencyDiagPiece`. -/
theorem tangencyDiagPiece_hermitian : CoefficientHermitian tangencyDiagPiece :=
  fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Isolated collision cluster `(-2, 2)` around `λ = 0` for `diag(t^2, -t^2)` on `[-collEps, collEps]`. -/
def tangencyCluster :
    CollisionCluster tangencyDiagPiece tangencyDiagPiece_hermitian (-collEps) 0 collEps where
  lamLo := -2
  lam := 0
  lamHi := 2
  clusterMult := 2
  laws :=
    { left_le_coll := by decide +kernel
      coll_le_right := by decide +kernel
      lo_lt_lam := by decide +kernel
      lam_lt_hi := by decide +kernel
      clusterMult_pos := Nat.zero_lt_succ 1
      clusterMult_eq := by decide +kernel }
  lowerClear := clearanceOfCertified 0 (by decide +kernel)
  upperClear := clearanceOfCertified 0 (by decide +kernel)

/-- Order-2 `HigherOrderModel` for `diag(t^2, -t^2)` with reduced constant matrix `diag(1, -1)`. -/
def tangencyModel :
    HigherOrderModel (shiftScalarPiece tangencyDiagPiece 0)
      (shiftScalarPiece_hermitian tangencyDiagPiece_hermitian 0) (-collEps) collEps (by decide +kernel) :=
  mkFullCollisionModel 2 (Nat.zero_lt_succ 1)
    (polyDiag2 (polyConst 1) (polyConst (-1)))
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (clearanceOfCertified 0 (by decide +kernel))
    (clearanceOfCertified 0 (by decide +kernel))
    (fin2_pair (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Certified `RellichSplit` for the order-2 tangency `diag(t^2, -t^2)`. -/
def tangencyRellich :
    RellichSplit tangencyDiagPiece tangencyDiagPiece_hermitian (-collEps) 0 collEps :=
  RellichSplit.ofHigherOrder tangencyCluster tangencyModel rfl (fun h => by cases h)

/-- Three-time merge/split partition family for `diag(t^2, -t^2)` at `t = -collEps, 0, collEps`. -/
def tangencySplitPartitions :
    CollisionSplitPartitions tangencyDiagPiece tangencyDiagPiece_hermitian (-collEps) 0 collEps
      tangencyCluster where
  leftPart := mkTwoBandPartition (-2) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  midPart := mkSingleClusterPartition (-2) 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rightPart := mkTwoBandPartition (-2) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  counts :=
    { belowOuter := 0
      aboveOuter := 0
      incoming := ⟨2, Nat.zero_lt_succ 1⟩
      outgoing := ⟨2, Nat.zero_lt_succ 1⟩ }
  agreement :=
    { leftLen := rfl
      midLen := rfl
      rightLen := rfl
      lowerOuter_left_mid _ hi := False.elim (Nat.not_lt_zero _ hi)
      lowerOuter_mid_right _ hi := False.elim (Nat.not_lt_zero _ hi)
      upperOuter_left_mid _ hj := False.elim (Nat.not_lt_zero _ hj)
      upperOuter_mid_right _ hj := False.elim (Nat.not_lt_zero _ hj)
      midCluster_eq := rfl
      leftCluster_inside k hk := by
        cases k with
        | zero => exact ⟨Basic.le_refl _, show (0 : Rational) ≤ 2 by decide +kernel⟩
        | succ k' =>
            cases k' with
            | zero => exact ⟨show (-2 : Rational) ≤ 0 by decide +kernel, Basic.le_refl _⟩
            | succ _ => dsimp only at hk; omega0
      rightCluster_inside k hk := by
        cases k with
        | zero => exact ⟨Basic.le_refl _, show (0 : Rational) ≤ 2 by decide +kernel⟩
        | succ k' =>
            cases k' with
            | zero => exact ⟨show (-2 : Rational) ≤ 0 by decide +kernel, Basic.le_refl _⟩
            | succ _ => dsimp only at hk; omega0 }

/-- Order-2 tangency `diag(t^2, -t^2)` preserves ordered branch labels (`exchangePermutation = id`),
has zero net crossing jump, and merges/splits explicitly through the collision cluster. -/
theorem tangency_preserves_order_and_zero_jump :
    (∀ i : Fin tangencyRellich.cluster.clusterMult,
      tangencyRellich.exchangePermutation.forward i = i) ∧
    tangencyRellich.crossingModel.signedJump = 0 ∧
    (∀ i : Fin tangencySplitPartitions.leftPart.toPathFibre.count,
      (tangencySplitPartitions.composedRefinement.continues i).length = 2) := by
  have hEven := tangencyRellich.evenOrder_preserves_order_and_zero_jump rfl
  have hBranch : ∀ i : Fin tangencySplitPartitions.leftPart.toPathFibre.count,
      (tangencySplitPartitions.composedRefinement.continues i).length = 2 := by
    intro i
    have hL : tangencySplitPartitions.leftPart.toPathFibre.count = 2 :=
      tangencySplitPartitions.agreement.leftLen
    have hC := tangencySplitPartitions.composedRefinement_cluster_branch i
      (Nat.zero_le _) (by change i.val < 0 + 2; omega0)
    rw [hC, finRangeSlice_len]
    rfl
  exact ⟨hEven.1, hEven.2, hBranch⟩

/-! ## Example 5: 3-band Hamiltonian matching `SpectralFlow.signedFlow` with branch crossings -/

/-- 3-band Hamiltonian `diag([t], [[2, t/2], [t/2, -2]])` on `[-1, 1]`, combining one upward
transverse crossing (`-1 → +1`) with one coupled avoided crossing (`±√(4 + t^2/4)`). -/
@[expose] def threeBandPiece : RawPiece 3 :=
  ⟨-1, 1, polyBlock1x2
    (polyLinear 1 0)
    (polyConst 2) (polyLinear ((1 : Rational) / 2) 0)
    (polyLinear ((1 : Rational) / 2) 0) (polyConst (-2))⟩

/-- Hermiticity of `threeBandPiece`. -/
theorem threeBandPiece_hermitian : CoefficientHermitian threeBandPiece :=
  fin3_all
    (fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Single-piece checked Hermitian chain for `threeBandPiece`. -/
def threeBandChain : Chain [threeBandPiece] :=
  .single (by decide +kernel : (-1 : Rational) < 1) threeBandPiece_hermitian

/-- Certified `ZeroSeparatedPartition` for `threeBandPiece` at `t = -1` (`2` negative branches). -/
def threeBandStartZeroPart :
    ZeroSeparatedPartition (threeBandPiece.eval threeBandPiece.start)
      (threeBandPiece.eval_hermitian threeBandChain.headHermitian threeBandPiece.start) :=
  ZeroSeparatedPartition.prepare (threeBandPiece.eval threeBandPiece.start)
    (threeBandPiece.eval_hermitian threeBandChain.headHermitian threeBandPiece.start) (by decide +kernel) 2

/-- Certified `ZeroSeparatedPartition` for `threeBandPiece` at `t = 1` (`1` negative branch). -/
def threeBandEndZeroPart :
    ZeroSeparatedPartition (threeBandChain.lastPiece.eval threeBandChain.lastPiece.stop)
      (threeBandChain.lastPiece.eval_hermitian threeBandChain.lastHermitian
        threeBandChain.lastPiece.stop) :=
  ZeroSeparatedPartition.prepare (threeBandChain.lastPiece.eval threeBandChain.lastPiece.stop)
    (threeBandChain.lastPiece.eval_hermitian threeBandChain.lastHermitian
      threeBandChain.lastPiece.stop) (by decide +kernel) 2

/-- Direct branch-level spectral flow agreement for the 3-band Hamiltonian:
for any certified `PathInventory threeBandChain`, `inv.signedFlow` equals the sum of individual
ordered branch zero-crossings (`0 + 1 + 0 = 1`) and equals `negBranchCount(-1) - negBranchCount(1)`. -/
theorem threeBand_signedFlow_eq_branch_crossings (inv : PathInventory threeBandChain) :
    inv.signedFlow = sumFinInt (orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart) ∧
    inv.signedFlow = 1 ∧
    orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart ⟨0, by decide +kernel⟩ = 0 ∧
    orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart ⟨1, by decide +kernel⟩ = 1 ∧
    orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart ⟨2, by decide +kernel⟩ = 0 := by
  have hBridge := signedFlow_eq_branch_crossings inv threeBandStartZeroPart threeBandEndZeroPart
  have hStartNeg : threeBandStartZeroPart.negBranchCount = 2 := by
    rw [threeBandStartZeroPart.negBranchCount_eq_negInertia]; decide +kernel
  have hEndNeg : threeBandEndZeroPart.negBranchCount = 1 := by
    rw [threeBandEndZeroPart.negBranchCount_eq_negInertia]; decide +kernel
  have hFlow1 : inv.signedFlow = 1 := by
    rw [hBridge.2, hStartNeg, hEndNeg]; rfl
  have hS : negInertiaAt (threeBandPiece.eval threeBandPiece.start)
      (threeBandPiece.eval_hermitian threeBandChain.headHermitian threeBandPiece.start) 0 = 2 := by
    decide
  have hE : negInertiaAt (threeBandChain.lastPiece.eval threeBandChain.lastPiece.stop)
      (threeBandChain.lastPiece.eval_hermitian threeBandChain.lastHermitian
        threeBandChain.lastPiece.stop) 0 = 1 := by
    decide
  have hB0 : orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart ⟨0, by decide +kernel⟩ = 0 := by
    unfold orderedBranchNetCrossing
    rw [threeBandStartZeroPart.ordinalBelowZero_eq_ite, threeBandEndZeroPart.ordinalBelowZero_eq_ite, hS, hE]
    decide
  have hB1 : orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart ⟨1, by decide +kernel⟩ = 1 := by
    unfold orderedBranchNetCrossing
    rw [threeBandStartZeroPart.ordinalBelowZero_eq_ite, threeBandEndZeroPart.ordinalBelowZero_eq_ite, hS, hE]
    decide
  have hB2 : orderedBranchNetCrossing threeBandStartZeroPart threeBandEndZeroPart ⟨2, by decide +kernel⟩ = 0 := by
    unfold orderedBranchNetCrossing
    rw [threeBandStartZeroPart.ordinalBelowZero_eq_ite, threeBandEndZeroPart.ordinalBelowZero_eq_ite, hS, hE]
    decide
  exact ⟨hBridge.1, hFlow1, hB0, hB1, hB2⟩

end Purelib.Examples.LinearAlgebra.SpectralFlow.Branches
