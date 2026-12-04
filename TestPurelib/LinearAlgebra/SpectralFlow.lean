module

public import Purelib.LinearAlgebra.SpectralFlow
public import Purelib.Examples.LinearAlgebra.SpectralFlow

/-!
# Spectral flow, suspension winding, Cayley, Laurent index, and deformation regressions

Exact rational fixtures and compile-time structural checks covering arbitrary
dimension `n` (including `n = 0`), transverse and higher-order crossings,
algebraic/congruence/Weyl laws, completeness and sufficiency, Cayley winding,
geometric Laurent index comparisons, and 2D deformation invariance.
-/

public section

namespace TestPurelib.LinearAlgebra.SpectralFlow

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul identity matrixVector matrixVector_mul)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension
  (suspensionWindingOfClear suspensionWindingOfInventory
    suspensionWindingOfInventory_eq_signedFlow unitBoxBot unitBox1D_winding)
open Purelib.LinearAlgebra.SpectralFlow.Index
open Purelib.LinearAlgebra.SpectralFlow.Index.Direct
open Purelib.LinearAlgebra.SpectralFlow.BulkBoundary
open Purelib.LinearAlgebra.SpectralFlow.Deformation
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.Symplectic hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.Polynomial.Laurent.Matrix hiding PolyMatrix
open Purelib.Examples.LinearAlgebra.SpectralFlow

/-! ## Additional SF-6 test fixtures -/

/-- Case 2: dimension `n = 0` Hermitian path on `[-1, 1]`. -/
@[expose] def dimZeroPath : List (RawPiece 0) :=
  [diagLinearPiece 0]

/-- Case 3a: simultaneous mixed-direction crossing `diag(t, t, -t)` on `[-1, 1]`
(multiplicity `3`, upward `2`, downward `1`, signed flow `1`). -/
@[expose] def simultaneousMixedPath : List (RawPiece 3) :=
  [⟨-1, 1, polyDiag3 (polyLinear 1 0) (polyLinear 1 0) (polyLinear (-1) 0)⟩]

/-- Case 3b: simultaneous cancelling crossing `diag(t, -t)` on `[-1, 1]`
(multiplicity `2`, upward `1`, downward `1`, signed flow `0`). -/
@[expose] def simultaneousCancelPath : List (RawPiece 2) :=
  [⟨-1, 1, polyDiag2 (polyLinear 1 0) (polyLinear (-1) 0)⟩]

/-- Case 4: nearby distinct events (`t = -1/10` multiplicity `1`, `t = 1/10` 2-eigenvalue cluster)
`diag(t + 1/10, t - 1/10, t - 1/10)` on `[-1, 1]`, total flow `+3`. -/
@[expose] def nearbyClusterPath : List (RawPiece 3) :=
  let f1 := polyLinear 1 ((1 : Rational) / 10)
  let f2 := polyLinear 1 (-(1 : Rational) / 10)
  [⟨-1, 1, polyDiag3 f1 f2 f2⟩]

/-- Case 5a: genuinely nondiagonal invertible zero-flow control `[[t, 1], [1, 0]]` on `[-1, 1]`
whose `(0, 0)` leading diagonal pivot vanishes at `t = 0`. -/
@[expose] def nondiagonalPivotZeroPath : List (RawPiece 2) :=
  [⟨-1, 1, polyMat2 (polyLinear 1 0) (polyConst 1) (polyConst 1) 0⟩]

/-- Case 6: irrational zero crossing `[t^2 - 2]` on `[1, 2]` enclosing `√2`. -/
@[expose] def irrationalRootPath : List (RawPiece 1) :=
  [⟨1, 2, polyMat1 (polyQuad 1 0 (-2))⟩]

/-- Case 7a: two polynomial pieces agreeing at a nonzero join `t = 1/2`:
`[t - 1/4]` on `[0, 1/2]` and `[t - 1/4 + (t - 1/2)^2] = [t^2]` on `[1/2, 1]`. -/
@[expose] def nonzeroJoinPath : List (RawPiece 1) :=
  let p1 := polyLinear 1 (-(1 : Rational) / 4)
  -- `t - 1/4 + (t - 1/2)^2 = t^2`
  let p2 := polyQuad 1 0 0
  [⟨0, (1 : Rational) / 2, polyMat1 p1⟩, ⟨(1 : Rational) / 2, 1, polyMat1 p2⟩]

/-- Case 8a: nontransverse crossing `[t^2]` on `[-1, 1]`. -/
@[expose] def nontransverseSquarePath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyQuad 1 0 0)⟩]

/-- Case 8b: identically singular piece `[0]` on `[-1, 1]`. -/
@[expose] def identicallySingularPath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 0⟩]

/-- Case 8c: singular initial endpoint `[t]` on `[0, 1]`. -/
@[expose] def singularStartPath : List (RawPiece 1) :=
  [⟨0, 1, polyMat1 (polyLinear 1 0)⟩]

/-- Case 8d: singular final endpoint `[t]` on `[-1, 0]`. -/
@[expose] def singularEndPath : List (RawPiece 1) :=
  [⟨-1, 0, polyMat1 (polyLinear 1 0)⟩]

/-- Case 9b: invalid non-Hermitian raw path `[[t, 1], [0, 1]]` on `[-1, 1]`. -/
@[expose] def invalidNonHermitianPath : List (RawPiece 2) :=
  [⟨-1, 1, polyMat2 (polyLinear 1 0) (polyConst 1) 0 (polyConst 1)⟩]

/-- Case 9c: invalid join-mismatch raw path (`[t]` on `[-1, 0]` joined with `[t + 1]` on `[0, 1]`). -/
@[expose] def invalidJoinMismatchPath : List (RawPiece 1) :=
  [⟨-1, 0, polyMat1 (polyLinear 1 0)⟩, ⟨0, 1, polyMat1 (polyLinear 1 1)⟩]

/-- Case 13b: rank-2 upward path `diag(t, t)` on `[-1, 1]` with Laurent boundary index `-2`. -/
@[expose] def rankTwoUpPath : List (RawPiece 2) :=
  [diagLinearPiece 2]

/-! ## Compile-time regression theorems -/

/-- Dimension `n = 0` specialization of the dimension-generic suspension winding theorem. -/
theorem dimZero_suspensionWinding :
    suspensionWindingOfClear (diagLinearChain 0) (diagLinear_startClear 0) (diagLinear_endClear 0) 1 (by decide) = 0 :=
  diagLinear_suspensionWinding 0 1 (by decide)

/-- Dimension `n = 0` specialization of the dimension-generic Laurent boundary index theorem. -/
theorem dimZero_boundaryIndex :
    (SuspensionLaurentModel.prepareOfClear (diagLinearChain 0)).boundaryIndex = 0 :=
  diagLinear_boundaryIndex 0

/-- Dimension `n = 2` specialization asserting the negative Laurent boundary index `-2`. -/
theorem dimTwo_boundaryIndex :
    (SuspensionLaurentModel.prepareOfClear (diagLinearChain 2)).boundaryIndex = -2 :=
  diagLinear_boundaryIndex 2

/-- Dimension `n = 3` specialization asserting suspension winding `3` and boundary index `-3`. -/
theorem dimThree_winding_and_index :
    suspensionWindingOfClear (diagLinearChain 3) (diagLinear_startClear 3) (diagLinear_endClear 3) 1 (by decide) = 3 ∧
      (SuspensionLaurentModel.prepareOfClear (diagLinearChain 3)).boundaryIndex = -3 :=
  ⟨diagLinear_suspensionWinding 3 1 (by decide), diagLinear_boundaryIndex 3⟩

/-- Geometric comparison witness on the upward 1D Laurent factor (`-1 → +1`, index `-1`, dot `≥ 1`). -/
theorem upwardFactor_geometric_and_index :
    (FactorModel.prepare true false).toeplitz.index = -1 ∧
      (∀ τ : Rational, (1 : Rational) ≤
        realDot ((unitBoxBot true false).evalAt τ) ((factorSymbol true false).eval (circleArcBot τ))) :=
  ⟨by rw [(FactorModel.prepare true false).index_eq_neg_boxWinding, unitBox1D_winding]; rfl,
    (FactorModel.prepare true false).dot_bot⟩

/-- Exercise `suspensionWindingOfInventory_eq_signedFlow` (zero extra `EndpointClear` args)
and `boundaryIndex_eq_neg_suspensionWindingOfInventory`. -/
theorem inventory_winding_and_index {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) (ε : Rational) (εPos : 0 < ε) :
    suspensionWindingOfInventory inv ε εPos = inv.signedFlow ∧
      (SuspensionLaurentModel.prepareOfClear chain).boundaryIndex =
        -suspensionWindingOfInventory inv ε εPos :=
  ⟨suspensionWindingOfInventory_eq_signedFlow inv ε εPos,
    SuspensionLaurentModel.boundaryIndex_eq_neg_suspensionWindingOfInventory inv ε εPos⟩

/-- Exercise `CertifiedDeformationGrid.suspensionWinding_eq` with independent `ε1 ≠ ε2`
and zero caller-supplied `EndpointClear` arguments. -/
theorem deformation_winding_indep_eps {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    suspensionWindingOfClear g.targetChain g.targetStartClear g.targetEndClear 2 (by decide) =
      suspensionWindingOfClear g.sourceChain g.sourceStartClear g.sourceEndClear 1 (by decide) :=
  g.suspensionWinding_eq 1 2 (by decide) (by decide)

/-- M8 compile-time check: direct-sum boundary-index additivity for `H_2 ⊕ H_3`. -/
theorem m8_directSum_boundaryIndex :
    (SuspensionLaurentModel.prepareOfClear
      (directSumChain (diagLinearChain 2) (diagLinearChain 3) (.cons rfl rfl .nil))).boundaryIndex = -5 :=
  diagLinear_directSum_boundaryIndex 2 3

/-- M8 compile-time check: negation boundary-index sign flip for `-H_3`. -/
theorem m8_neg_boundaryIndex :
    (SuspensionLaurentModel.prepareOfClear (negChain (diagLinearChain 3))).boundaryIndex = 3 :=
  diagLinear_neg_boundaryIndex 3

/-- M9 compile-time check: isolated inventory telescoping agrees with `SuspensionLaurentModel.boundaryIndex`. -/
theorem m9_isolated_telescoping {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : IsolatedPathInventory chain) :
    inv.signedFlow =
      ((Diagonalization.build (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) :=
  inv.signedFlow_eq_inertia_diff

/-- M10 compile-time check: every certified `InteriorCrossing` has enclosing-box winding `+1`. -/
theorem m10_unique_root_owner {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian) :
    event.enclosingBoxLoop.winding = 1 :=
  event.unique_root_owner

/-- M10 compile-time check: every complex root of `det(H)` in the certified strip belongs to a listed crossing cell. -/
theorem m10_strip_algebraic_completeness {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : PieceStripSegment piece hermitian lower upper ordered)
    (z : Canonical)
    (inStrip : (complexStripBox lower upper seg.minHeight ordered seg.minHeight_pos.le).Contains z)
    (detZero : scalarDeterminant n (evalMatrix z piece.entries) = 0) :
    ∃ event ∈ seg.events, event.lower ≤ z.re ∧ z.re ≤ event.upper ∧ event.enclosingBoxLoop.winding = 1 :=
  seg.algebraic_completeness z inStrip detZero

/-- M10 compile-time check: constructive termination of `SpectralFlow.prepare` at `w.sufficientRequest`. -/
theorem m10_sufficiency_termination {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : TransversePathWitness chain) :
    ∃ inv : PathInventory chain,
      prepare (piece :: tail) w.sufficientRequest =
        .success chain rfl chain.prepareStart w.startClear
          (endpointClear_outcome_eq chain.prepareStart w.startClear)
          chain.prepareEnd w.endClear
          (endpointClear_outcome_eq chain.prepareEnd w.endClear) inv :=
  w.prepare_succeeds_at_sufficientRequest

/-- M11 compile-time check: unitarity, unit-circle determinant, and eigenvalue `-1` law of `cayleyMatrix`. -/
theorem m11_cayley_properties {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    mul (adjoint (Cayley.cayleyMatrix H hH)) (Cayley.cayleyMatrix H hH) = identity ∧
      Gaussian.Norm.Basic.normSq (scalarDeterminant n (Cayley.cayleyMatrix H hH)) = 1 ∧
      (scalarDeterminant n (SquareMatrix.add (Cayley.cayleyMatrix H hH) identity) = 0 ↔
        scalarDeterminant n H = 0) :=
  ⟨Cayley.cayley_unitary hH, Cayley.cayley_det_unit_circle hH, Cayley.cayley_eigenvalue_neg_one_iff hH⟩

/-- M11 compile-time check: 1D Cayley winding equals `signedFlow` and `suspensionWinding` for any `PathInventory`. -/
theorem m11_cayley_winding_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    Cayley.cayleyWindingOfInventory inv = inv.signedFlow ∧
      Cayley.cayleyWindingOfInventory inv = suspensionWindingOfInventory inv 1 (by decide) :=
  ⟨Cayley.cayleyWindingOfInventory_eq_signedFlow inv,
    (Cayley.cayleyWindingOfInventory_eq_signedFlow inv).trans
      (suspensionWindingOfInventory_eq_signedFlow inv 1 (by decide)).symm⟩

/-- M11 compile-time check: dimension-generic Cayley winding in dimensions `0` and `3`. -/
theorem m11_diagLinear_cayleyWinding_0_and_3 :
    Cayley.cayleyWindingOfClear (diagLinearChain 0) (diagLinear_startClear 0) (diagLinear_endClear 0) = 0 ∧
      Cayley.cayleyWindingOfClear (diagLinearChain 3) (diagLinear_startClear 3) (diagLinear_endClear 3) = 3 :=
  ⟨diagLinear_cayleyWinding 0, diagLinear_cayleyWinding 3⟩

/-- A1 compile-time check: constructive termination of `prepareIsolated` at `w.sufficientRequest`. -/
theorem a1_isolated_sufficiency_termination {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : IsolatedPathWitness chain) :
    ∃ inv : IsolatedPathInventory chain,
      prepareIsolated (piece :: tail) w.sufficientRequest =
        .success chain rfl chain.prepareStart w.startClear
          (endpointClear_outcome_eq chain.prepareStart w.startClear)
          chain.prepareEnd w.endClear
          (endpointClear_outcome_eq chain.prepareEnd w.endClear) inv ∧
      inv.signedFlow =
        ((Diagonalization.build (piece.eval piece.start)
            (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
          ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
            (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) :=
  w.prepareIsolated_succeeds_at_sufficientRequest

/-- A2 compile-time check: worked 1D rotation (`maslovIndex = 1`) and 2D coupled shear (`maslovIndex = 2`). -/
theorem a2_maslov_worked_examples :
    maslovIndex maslov1DRotationPath 1 1 (by decide) (by decide)
      maslov1DRotation_startGap maslov1DRotation_stopGap = 1 ∧
      maslovIndex maslov2DCoupledShearPath 1 1 (by decide) (by decide)
        (by unfold maslov2DCoupledShearPath; rw [startX_applyLowerShear]; exact maslov2DBase_startGap)
        (by unfold maslov2DCoupledShearPath; rw [stopX_applyLowerShear]; exact maslov2DBase_stopGap) = 2 :=
  ⟨maslov1DRotation_index, maslov2DCoupledShear_index⟩

/-- A2 compile-time check: symplectic congruence invariance (`[[U, 0], [C U, U]]`) on `maslov2DBasePath`. -/
theorem a2_maslov_symplectic_congruence :
    maslovIndex
      ((maslov2DBasePath.applySymplectic
        (unitarySymplecticBlock swapUnitaryMatrix swapUnitaryMatrix_unitary)).applySymplectic
        (SymplecticBlock.lowerShear coupledShearMatrix coupledShearMatrix_hermitian))
      1 1 (by decide) (by decide)
      (by
        rw [startX_applyLowerShear]
        intro v
        have hS : (maslov2DBasePath.applySymplectic
            (unitarySymplecticBlock swapUnitaryMatrix swapUnitaryMatrix_unitary)).startX =
            mul swapUnitaryMatrix maslov2DBasePath.startX :=
          (eval_applyUnitary swapUnitaryMatrix swapUnitaryMatrix_unitary _ _).1
        rw [hS, matrixVector_mul, norm_vector_mul_unitary swapUnitaryMatrix_unitary]
        exact maslov2DBase_startGap v)
      (by
        rw [stopX_applyLowerShear]
        intro v
        have hE : (maslov2DBasePath.applySymplectic
            (unitarySymplecticBlock swapUnitaryMatrix swapUnitaryMatrix_unitary)).stopX =
            mul swapUnitaryMatrix maslov2DBasePath.stopX :=
          (eval_applyUnitary swapUnitaryMatrix swapUnitaryMatrix_unitary _ _).1
        rw [hE, matrixVector_mul, norm_vector_mul_unitary swapUnitaryMatrix_unitary]
        exact maslov2DBase_stopGap v) =
      maslovIndex maslov2DBasePath 1 1 (by decide) (by decide) maslov2DBase_startGap maslov2DBase_stopGap :=
  maslovIndex_symplectic_congruence maslov2DBasePath
    swapUnitaryMatrix swapUnitaryMatrix_unitary
    coupledShearMatrix coupledShearMatrix_hermitian
    1 1 (by decide) (by decide) maslov2DBase_startGap maslov2DBase_stopGap

/-- A2 compile-time check: Robbin–Salamon crossing theorem for both transverse `PathInventory`
and higher-order `IsolatedPathInventory`. -/
theorem a2_robbin_salamon_contracts {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (inv : PathInventory (crossingFormChain path))
    (isoInv : IsolatedPathInventory (crossingFormChain path))
    (gA gB gY : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB) (gYPos : 0 < gY)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v))
    (gapY : ∀ q ∈ piece :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * Norm.vector v ≤ Norm.vector (matrixVector (q.evalY t) v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB = inv.signedFlow ∧
      maslovIndex path gA gB gAPos gBPos gapA gapB = isoInv.signedFlow :=
  ⟨maslovIndex_eq_crossingForm_spectralFlow path inv gA gB gY gAPos gBPos gYPos gapA gapB gapY,
   maslovIndex_eq_crossingForm_isolatedFlow path isoInv gA gB gY gAPos gBPos gYPos gapA gapB gapY⟩

/-- B2 compile-time check: coupled `BlockRecurrence` index theorem
`dim ker T_F - dim coker T_F = -winding(det F)` and polynomial unimodular index invariance. -/
theorem b2_matrix_toeplitz_contracts {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (compU : MatrixComparison (MatrixLaurent.ofPolyMatrix shearUnimodularPoly))
    {G : MatrixLaurent 2} (compG : MatrixComparison G)
    (compUG : MatrixComparison ((MatrixLaurent.ofPolyMatrix shearUnimodularPoly).mul G)) :
    ((rec.kernelDim : Int) - (rec.cokerDim : Int) = -(MatrixComparison.ofBlockRecurrence rec).detWinding) ∧
      compUG.index = compG.index :=
  ⟨MatrixComparison.blockRecurrence_index_eq_neg_winding_det rec,
   MatrixComparison.unimodular_left_index compU
     (MatrixComparison.polyUnimodular_index_zero shearUnimodularPoly shearUnimodularPolyInv
       (fun z _ => shearUnimodularPoly_mul_inv z) compU)
     compG compUG⟩

/-- B2 compile-time check: direct non-diagonalized spectral-flow bridge for both transverse
`PathInventory` and higher-order `IsolatedPathInventory`. -/
theorem b2_direct_suspension_contracts {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) (isoInv : IsolatedPathInventory chain)
    (m : DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop)) :
    m.boundaryIndex = -inv.signedFlow ∧ m.boundaryIndex = -isoInv.signedFlow :=
  ⟨m.boundaryIndex_eq_neg_signedFlow inv, m.boundaryIndex_eq_neg_isolatedSignedFlow isoInv⟩

/-- B3 compile-time check: constructive 1D bulk–boundary correspondence
`dim ker_A T_{H_Bloch} - dim ker_B T_{H_Bloch} = -winding(det h)` and topological phase-transition
edge-index jump via `Laurent.Crossing`. -/
theorem b3_bulk_boundary_contracts {n : Nat} {hLo hHi : MatrixLaurent n}
    (rLo : ChiralBlochRecurrence hLo) (rHi : ChiralBlochRecurrence hHi)
    {path : Purelib.Polynomial.Laurent.Path} {lo hi : Rational}
    (inv : Purelib.Polynomial.Laurent.Crossing.CrossingInventory path lo hi)
    (epLo : Purelib.Polynomial.Laurent.Crossing.EndpointLedger path lo)
    (epHi : Purelib.Polynomial.Laurent.Crossing.EndpointLedger path hi)
    (hDetLo : ∀ z : Canonical, z.normSq = 1 → hLo.detSymbol.eval z = (path.symbol lo).eval z)
    (hDetHi : ∀ z : Canonical, z.normSq = 1 → hHi.detSymbol.eval z = (path.symbol hi).eval z) :
    ((rLo.sublatticeAEdgeDim : Int) - (rLo.sublatticeBEdgeDim : Int) = -rLo.bulkWinding) ∧
      (rHi.model.chiralEdgeIndex - rLo.model.chiralEdgeIndex = inv.signedCrossings) :=
  ⟨rLo.chiral_edge_index_eq_neg_bulk_winding,
   chiral_edge_index_phase_transition_jump rLo.model rHi.model inv epLo epHi hDetLo hDetHi⟩

end TestPurelib.LinearAlgebra.SpectralFlow
