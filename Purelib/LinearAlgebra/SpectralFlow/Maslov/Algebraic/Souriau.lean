module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Reference
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Atlas
import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
import Purelib.LinearAlgebra.Symplectic.GraphChart
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.Data.List.Map
import Purelib.Algebra.Ring.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Crossing
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.Path
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Bridge
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Homotopy
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.ActionGap
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance

/-! Comparison of algebraic Lagrangian crossings with the Souriau index and isolated Sturm inventories. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Algebraic

private theorem det_ne_of_gap {n : Nat} {M : SquareMatrix Gaussian.Basic.Canonical n}
    {g : Rational} (pos : 0 < g) (gap : ∀ v, g * vector v ≤ vector (matrixVector M v)) :
    scalarDeterminant n M ≠ 0 := by
  intro zero
  have positive := (Rat.Fraction.Order.Arithmetic.pow_pos_direct pos n).trans_le
    (det_normSq_lower_of_actionGap M pos gap)
  rw [zero, Gaussian.Norm.Basic.normSq_zero] at positive
  exact (lt_irrefl _) positive

private def clearAt {n : Nat} (p : RawPiece n) (h : CoefficientHermitian p) (t : Rational)
    (regular : (detPoly p).eval t ≠ 0) :
    Diagonalization.EndpointClear (Diagonalization.build (p.eval t) (p.eval_hermitian h t)) :=
  endpointClearOfZeroNullity _ (Diagonalization.zeroCount_eq_zero_of_det_ne_zero (p.eval_hermitian h t) _
    (fun zero => regular ((detPoly_zero_iff p h t).mpr zero)))

/-- Compute an action gap for the horizontal block from its Hermitian crossing determinant at a rational parameter. -/
def horizontalGapOfRegularCrossing {n : Nat} (p : LagrangianPiece n) (t : Rational)
    (regular : (detPoly (crossingFormPiece p)).eval t ≠ 0) :
    {g : Rational // 0 < g ∧ ∀ v, g * vector v ≤ vector (matrixVector (p.evalX t) v)} :=
  let inverse := (clearAt (crossingFormPiece p) (crossingFormPiece_hermitian p) t regular).inverse
  ⟨derivedHorizontalGap (p.evalY t) inverse.actionGap, derivedHorizontalGap_pos _ inverse.actionGap_pos,
    actionGap_of_crossingFormGap (fun v => (inverse.actionGap_lower v).trans_eq
      (congrArg (fun m => vector (matrixVector m v)) (crossingFormPiece_eval p t)))⟩

/-- Open Souriau Maslov index with endpoint action gaps derived directly from regular endpoint
crossing determinants. -/
def maslovIndexOfRegular {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail))
    (lo : (detPoly (crossingFormPiece p)).eval p.start ≠ 0)
    (hi : (detPoly (crossingFormPiece path.lastPiece)).eval path.lastPiece.stop ≠ 0) : Int :=
  let a := horizontalGapOfRegularCrossing p p.start lo
  let b := horizontalGapOfRegularCrossing path.lastPiece path.lastPiece.stop hi
  maslovIndex path a.val b.val a.property.1 b.property.1
    (by have hS : p.evalX p.start = path.startX := by cases path <;> rfl
        rw [← hS]; exact a.property.2)
    b.property.2

variable {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
  (path : LagrangianPath (p :: tail)) (nz : CrossingDeterminantsNonzero (p :: tail))

private theorem crossing_regular_of_block_gaps {q : LagrangianPiece n} {t a b : Rational}
    (ha : 0 < a) (hb : 0 < b) (gx : ∀ v, a * vector v ≤ vector (matrixVector (q.evalX t) v))
    (gy : ∀ v, b * vector v ≤ vector (matrixVector (q.evalY t) v)) :
    (detPoly (crossingFormPiece q)).eval t ≠ 0 :=
  fun z => det_ne_of_gap ha gx ((crossingForm_det_zero_iff q t (det_ne_of_gap hb gy)).mp z)

section

variable (gA gB gY : Rational)
    (ha : 0 < gA) (hb : 0 < gB) (hy : 0 < gY)
    (gapA : ∀ v, gA * vector v ≤ vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * vector v ≤ vector (matrixVector path.stopX v))
    (gapY : ∀ q ∈ p :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop → ∀ v,
      gY * vector v ≤ vector (matrixVector (q.evalY t) v))

include ha hb hy gapA gapB gapY in
private theorem regular_crossing_endpoints :
    (detPoly (crossingFormPiece p)).eval p.start ≠ 0 ∧
      (detPoly (crossingFormPiece path.lastPiece)).eval path.lastPiece.stop ≠ 0 :=
  ⟨crossing_regular_of_block_gaps ha hy gapA (gapY p (.head _) _ ⟨le_rfl, p.ordered.le⟩),
    crossing_regular_of_block_gaps hb hy gapB
      (gapY path.lastPiece (lastPiece_mem path) _ ⟨path.lastPiece.ordered.le, le_rfl⟩)⟩

include hy gapY in
/-- With a uniform vertical gap, the Souriau index is the change in negative inertia of the crossing form. -/
theorem maslovIndex_eq_crossingForm_inertia_diff :
    maslovIndex path gA gB ha hb gapA gapB =
      ((crossingFormChain path).prepareStart.diagonalization.signCounts.negative : Int) -
        (crossingFormChain path).prepareEnd.diagonalization.signCounts.negative := by
  obtain ⟨lo, hi⟩ := regular_crossing_endpoints path _ _ _ ha hb hy gapA gapB gapY
  let chain := crossingFormChain path
  let a := (clearAt (crossingFormPiece p) chain.headHermitian p.start lo).inverse
  let b := (clearAt chain.lastPiece chain.lastHermitian chain.lastPiece.stop (by
    dsimp only [chain]; rw [crossingFormChain_lastPiece]; exact hi)).inverse
  exact (maslovIndex_eq_crossingForm_cayleyWinding path _ _ _ _ _ ha hb a.actionGap_pos b.actionGap_pos hy
    gapA gapB a.actionGap_lower b.actionGap_lower gapY).trans
    (Cayley.cayleyWinding_eq_inertia_diff chain _ _ a.actionGap_pos b.actionGap_pos
      a.actionGap_lower b.actionGap_lower)

include hy gapY in
/-- The algebraic jump sum agrees with the Souriau index for every valid choice of action gaps. -/
theorem maslovIndex_eq_algebraicTotal :
    maslovIndex path gA gB ha hb gapA gapB = maslovAlgebraicTotal path nz := by
  obtain ⟨lo, hi⟩ := regular_crossing_endpoints path _ _ _ ha hb hy gapA gapB gapY
  exact (maslovIndex_eq_crossingForm_inertia_diff path _ _ _ ha hb hy gapA gapB gapY).trans
    (maslovAlgebraicTotal_eq_inertia_diff path nz lo hi).symm

private theorem wall_at_regular (q : LagrangianPiece n) (t : Rational) (inside : q.start ≤ t ∧ t ≤ q.stop)
    (reg : (detPoly (crossingFormPiece q)).eval t ≠ 0) :
    let d := ((crossingFormPiece q).prepareAt (crossingFormPiece_hermitian q) t).diagonalization
    kashiwaraIndex (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) (q.frameAt t inside) =
      (n : Int) - 2 * d.signCounts.negative := by
  let h := crossingFormPiece_hermitian q
  let d := ((crossingFormPiece q).prepareAt h t).diagonalization
  have total := d.signCounts_total
  have zero := Diagonalization.zeroCount_eq_zero_of_det_ne_zero ((crossingFormPiece q).eval_hermitian h t) d
    (fun z => reg ((detPoly_zero_iff _ h t).mpr z))
  rw [← crossingForm_signature_eq_wall]
  change (d.signCounts.positive : Int) - d.signCounts.negative = (n : Int) - 2 * d.signCounts.negative
  omega0

include hy gapY in
/-- In coordinates with a uniform vertical gap, twice the open Souriau index is the change of
the Wall index against the two coordinate axes. Interior horizontal blocks may be singular. -/
theorem twice_maslovIndex_eq_wall_endpoints :
    2 * maslovIndex path gA gB ha hb gapA gapB =
      kashiwaraIndex (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) path.stopFrame -
      kashiwaraIndex (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) path.startFrame := by
  obtain ⟨lo, hi⟩ := regular_crossing_endpoints path _ _ _ ha hb hy gapA gapB gapY
  rw [maslovIndex_eq_crossingForm_inertia_diff path _ _ _ ha hb hy gapA gapB gapY,
    LagrangianPath.stopFrame, LagrangianPath.startFrame, wall_at_regular _ _ _ hi, wall_at_regular _ _ _ lo]
  have stop (a b : RawPiece n) (e : a = b) (ha : CoefficientHermitian a) (hb : CoefficientHermitian b) :
      (a.prepareAt ha a.stop).diagonalization.signCounts.negative =
      (b.prepareAt hb b.stop).diagonalization.signCounts.negative := by cases e; rfl
  unfold Chain.prepareEnd Chain.prepareStart
  rw [stop _ _ (crossingFormChain_lastPiece path) _ (crossingFormPiece_hermitian _)]
  have arithmetic (a b : Nat) : 2 * ((a : Int) - b) = ((n : Int) - 2 * b) - ((n : Int) - 2 * a) := by omega0
  exact arithmetic _ _

end

/-- Evaluate a path in one clearing symplectic chart, with the two Wall indices expressed
in the original coordinates. The crossing determinants may vanish identically on some pieces. -/
theorem twice_maslovIndex_applySymplectic_eq_wall (S : SymplecticBlock n) (a b g : Rational)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (ga : ∀ v, a * vector v ≤ vector (matrixVector (path.applySymplectic S).startX v))
    (gb : ∀ v, b * vector v ≤ vector (matrixVector (path.applySymplectic S).stopX v))
    (gy : ∀ q ∈ (p :: tail).map (LagrangianPiece.applySymplectic S), ∀ t, q.start ≤ t ∧ t ≤ q.stop → ∀ v,
      g * vector v ≤ vector (matrixVector (q.evalY t) v)) :
    let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
    let H := (LagrangianFrame.horizontal n).applySymplectic S.inverse
    2 * maslovIndex (path.applySymplectic S) a b ha hb ga gb =
      kashiwaraIndex P H path.stopFrame - kashiwaraIndex P H path.startFrame := by
  let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
  let H := (LagrangianFrame.horizontal n).applySymplectic S.inverse
  have atFrame (F : LagrangianFrame n) := kashiwaraIndex_symplectic S P H F
  dsimp only [P, H] at atFrame
  have drop (F : LagrangianFrame n) :
      kashiwaraIndex (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) (F.applySymplectic S) =
        kashiwaraIndex P H F := by
    have h := atFrame F
    rw [LagrangianFrame.inverse_applySymplectic, LagrangianFrame.inverse_applySymplectic] at h
    exact h
  rw [twice_maslovIndex_eq_wall_endpoints (path.applySymplectic S) _ _ _ ha hb hg ga gb gy,
    (path.applySymplectic_endpointFrames S).1, (path.applySymplectic_endpointFrames S).2, drop, drop]

/-- At transverse chart endpoints the doubled signed count of a chart segment equals twice
the capped Souriau index computed in that chart. Its Sturm certificate supplies the uniform gap. -/
theorem ChartSegment.localTwice_eq_twice_maslovIndex (seg : ChartSegment n) (a b : Rational)
    (ha : 0 < a) (hb : 0 < b)
    (ga : ∀ v, a * vector v ≤ vector (matrixVector ((seg.piece.applySymplectic seg.chart).evalX seg.piece.start) v))
    (gb : ∀ v, b * vector v ≤ vector (matrixVector ((seg.piece.applySymplectic seg.chart).evalX seg.piece.stop) v)) :
    seg.localTwice = 2 * maslovIndex ((LagrangianPath.single seg.piece).applySymplectic seg.chart) a b ha hb ga gb := by
  let p := seg.piece
  obtain ⟨g, hg, gy⟩ := vertical_actionGap_of_sturm_clear _ seg.clear
  rw [seg.localTwice_eq, seg.signatureAt_eq_wall _ ⟨p.ordered.le, le_rfl⟩,
    seg.signatureAt_eq_wall _ ⟨le_rfl, p.ordered.le⟩]
  refine (twice_maslovIndex_applySymplectic_eq_wall (.single p) seg.chart a b g ha hb hg ga gb ?_).symm
  intro q mem
  cases mem with
  | head => exact gy
  | tail _ h => exact nomatch h

private theorem flatten_graph {n : Nat} (F : LagrangianFrame n) (regular : scalarDeterminant n F.x ≠ 0) :
    ∃ (C : SquareMatrix Gaussian.Basic.Canonical n) (hC : IsHermitian C),
      (F.applySymplectic (.lowerShear C hC)).y = Matrix.matrixOfFn fun _ _ => 0 := by
  have hx : F.shearHorizontal 0 = F.x := by
    apply Matrix.matrix_ext
    intro i j
    rw [LagrangianFrame.shearHorizontal, Matrix.add_apply, Matrix.Arithmetic.scale_apply]
    change _ + (0 : Gaussian.Basic.Canonical) * _ = _
    rw [zero_mul, add_zero]
  let graph := F.graphCoordinates 0 (fun z => regular (hx ▸ z))
  have eq := graph.graph
  rw [hx] at eq
  let C := Matrix.Arithmetic.scale (-1 : Gaussian.Basic.Canonical) graph.operator
  have herm : IsHermitian C := isHermitian_scale_real graph.hermitian (-1)
  refine ⟨C, herm, ?_⟩
  have coord := congrArg Prod.snd (F.lowerShear_blocks C herm)
  change (F.applySymplectic (.lowerShear C herm)).y = SquareMatrix.add (Matrix.Multiplication.mul C F.x) F.y at coord
  rw [coord, show Matrix.Multiplication.mul C F.x = Matrix.Arithmetic.scale (-1 : Gaussian.Basic.Canonical) F.y by
    dsimp only [C]
    rw [mul_scale_left, eq]]
  apply Matrix.matrix_ext
  intro i j
  rw [Matrix.add_apply, Matrix.Arithmetic.scale_apply, Matrix.matrixOfFn_apply,
    Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul, Gaussian.Basic.Canonical.neg_add_cancel]

private theorem horizontal_span_wall {n : Nat} (F P G : LagrangianFrame n)
    (zero : F.y = Matrix.matrixOfFn fun _ _ => 0) :
    kashiwaraIndex P F G = kashiwaraIndex P (LagrangianFrame.horizontal n) G := by
  let H := LagrangianFrame.horizontal n
  have x : F.x = Matrix.Multiplication.mul H.x F.x := (identity_mul _).symm
  have y : F.y = Matrix.Multiplication.mul H.y F.x := by
    rw [zero]
    exact (Matrix.Rectangular.zeros_mul F.x).symm
  exact (kashiwaraIndex_cyclic G P F).symm.trans
    ((kashiwaraIndex_rightMul G P H F F.x x y).trans (kashiwaraIndex_cyclic G P H))

/-- A complement transverse to the vertical axis and uniformly transverse to the path
computes the original Souriau index from its two endpoint Wall signatures. -/
theorem twice_maslovIndex_eq_complement_wall (A : LagrangianFrame n) (regular : scalarDeterminant n A.x ≠ 0)
    (a b g : Rational) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (ga : ∀ v, a * vector v ≤ vector (matrixVector path.startX v))
    (gb : ∀ v, b * vector v ≤ vector (matrixVector path.stopX v))
    (pairGap : path.PairGap A g) :
    2 * maslovIndex path a b ha hb ga gb =
      kashiwaraIndex (LagrangianFrame.vertical n) A path.stopFrame -
      kashiwaraIndex (LagrangianFrame.vertical n) A path.startFrame := by
  obtain ⟨C, hC, flat⟩ := flatten_graph A regular
  let S := SymplecticBlock.lowerShear C hC
  let D := A.applySymplectic S
  let W := adjoint (Matrix.Arithmetic.scale (-1 : Gaussian.Basic.Canonical) (adjoint D.x))
  have gy : ∀ q ∈ (p :: tail).map (LagrangianPiece.applySymplectic S), ∀ t, q.start ≤ t ∧ t ≤ q.stop → ∀ v,
      derivedHorizontalGap W g * vector v ≤ vector (matrixVector (q.evalY t) v) := by
    intro q mem
    obtain ⟨r, hr, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mem
    intro t inside
    let F := r.frameAt t inside
    have eq := ((A.pairMatrix_applySymplectic F S).symm.trans (D.pairMatrix_horizontal_left (F.applySymplectic S) flat))
    rw [← r.frameAt_applySymplectic S t inside, ((r.applySymplectic S).frameAt_blocks t inside).2] at eq
    apply actionGap_of_crossingFormGap
    intro v
    have read := pairGap r hr t inside v
    change g * vector v ≤ vector (matrixVector (A.pairMatrix F) v) at read
    rw [eq] at read
    dsimp only [W]
    rwa [adjoint_adjoint]
  have same := maslovIndex_lowerShear path C hC a b ha hb ga gb
  have gsa : ∀ v, a * vector v ≤ vector (matrixVector (path.applySymplectic S).startX v) := by
    rw [startX_applyLowerShear]; exact ga
  have gsb : ∀ v, b * vector v ≤ vector (matrixVector (path.applySymplectic S).stopX v) := by
    rw [stopX_applyLowerShear]; exact gb
  have e := twice_maslovIndex_eq_wall_endpoints (path.applySymplectic S) a b _ ha hb
    (derivedHorizontalGap_pos W hg) gsa gsb gy
  let V := LagrangianFrame.vertical n
  let H := LagrangianFrame.horizontal n
  have endWall (F : LagrangianFrame n) :
      kashiwaraIndex V H (F.applySymplectic S) = kashiwaraIndex V A F := by
    have geom := kashiwaraIndex_symplectic S V A F
    rw [LagrangianFrame.vertical_apply_lowerShear, horizontal_span_wall D _ _ flat] at geom
    exact geom
  rw [← same, e, (path.applySymplectic_endpointFrames S).1, (path.applySymplectic_endpointFrames S).2,
    endWall, endWall]

/-- A clearing complement evaluates the open index in arbitrary symplectic coordinates.
The original frame pairing gives the same uniform lower bound in both coordinate systems. -/
theorem twice_maslovIndex_applySymplectic_eq_complement (S : SymplecticBlock n) (A : LagrangianFrame n)
    (regular : scalarDeterminant n (A.applySymplectic S).x ≠ 0)
    (a b g : Rational) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (ga : ∀ v, a * vector v ≤ vector (matrixVector (path.applySymplectic S).startX v))
    (gb : ∀ v, b * vector v ≤ vector (matrixVector (path.applySymplectic S).stopX v))
    (gap : path.PairGap A g) :
    let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
    2 * maslovIndex (path.applySymplectic S) a b ha hb ga gb =
      kashiwaraIndex P A path.stopFrame - kashiwaraIndex P A path.startFrame := by
  have e := twice_maslovIndex_eq_complement_wall (path.applySymplectic S) (A.applySymplectic S) regular
    a b g ha hb hg ga gb (gap.applySymplectic S)
  let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
  have ends (F : LagrangianFrame n) :
      kashiwaraIndex (LagrangianFrame.vertical n) (A.applySymplectic S) (F.applySymplectic S) =
        kashiwaraIndex P A F := by
    have eq := kashiwaraIndex_symplectic S P A F
    dsimp only [P] at eq
    rwa [LagrangianFrame.inverse_applySymplectic] at eq
  rw [e, (path.applySymplectic_endpointFrames S).1, (path.applySymplectic_endpointFrames S).2, ends, ends]

/-- A vertical Sturm test supplies the missing path gap for arbitrary valid endpoint gaps. -/
theorem maslovIndex_eq_algebraicTotal_of_sturmClear (clear : ∀ q ∈ p :: tail, VerticalSturmClear q)
    (gA gB : Rational) (ha : 0 < gA) (hb : 0 < gB)
    (gapA : ∀ v, gA * vector v ≤ vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * vector v ≤ vector (matrixVector path.stopX v)) :
    maslovIndex path gA gB ha hb gapA gapB = maslovAlgebraicTotal path nz := by
  obtain ⟨g, pos, gap⟩ := path_vertical_actionGap_of_sturm_clear path clear
  exact maslovIndex_eq_algebraicTotal path nz gA gB g ha hb pos gapA gapB gap

/-- For a uniformly invertible vertical block, the Souriau index derived from regular endpoint
crossing determinants equals the algebraic crossing total. -/
theorem maslovIndexOfRegular_eq_algebraicTotal
    (lo : (detPoly (crossingFormPiece p)).eval p.start ≠ 0)
    (hi : (detPoly (crossingFormPiece path.lastPiece)).eval path.lastPiece.stop ≠ 0)
    (gY : Rational) (gYPos : 0 < gY)
    (gapY : ∀ q ∈ p :: tail, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, gY * vector v ≤ vector (matrixVector (q.evalY t) v)) :
    maslovIndexOfRegular path lo hi = maslovAlgebraicTotal path nz := by
  unfold maslovIndexOfRegular
  exact maslovIndex_eq_algebraicTotal path nz _ _ gY _ _ gYPos _ _ gapY

/-- Sturm clearance of the vertical block equates `maslovIndexOfRegular` with the algebraic total. -/
theorem maslovIndexOfRegular_eq_algebraicTotal_of_sturmClear
    (clear : ∀ q ∈ p :: tail, VerticalSturmClear q)
    (lo : (detPoly (crossingFormPiece p)).eval p.start ≠ 0)
    (hi : (detPoly (crossingFormPiece path.lastPiece)).eval path.lastPiece.stop ≠ 0) :
    maslovIndexOfRegular path lo hi = maslovAlgebraicTotal path nz := by
  obtain ⟨g, pos, gap⟩ := path_vertical_actionGap_of_sturm_clear path clear
  exact maslovIndexOfRegular_eq_algebraicTotal path nz lo hi g pos gap

/-- Nonzero endpoint crossing determinants and Sturm clearance supply all action gaps. -/
theorem exists_maslovIndex_eq_algebraicTotal_of_sturmClear (clear : ∀ q ∈ p :: tail, VerticalSturmClear q)
    (lo : (detPoly (crossingFormPiece p)).eval p.start ≠ 0)
    (hi : (detPoly (crossingFormPiece path.lastPiece)).eval path.lastPiece.stop ≠ 0) :
    ∃ (gA gB : Rational) (ha : 0 < gA) (hb : 0 < gB)
      (gapA : ∀ v, gA * vector v ≤ vector (matrixVector path.startX v))
      (gapB : ∀ v, gB * vector v ≤ vector (matrixVector path.stopX v)),
      maslovIndex path gA gB ha hb gapA gapB = maslovAlgebraicTotal path nz := by
  let a := horizontalGapOfRegularCrossing p p.start lo
  let b := horizontalGapOfRegularCrossing path.lastPiece path.lastPiece.stop hi
  have hS : p.evalX p.start = path.startX := by cases path <;> rfl
  exact ⟨a.val, b.val, a.property.1, b.property.1, (by rw [← hS]; exact a.property.2), b.property.2,
    maslovIndexOfRegular_eq_algebraicTotal_of_sturmClear path nz clear lo hi⟩

/-- Transporting to the original reference frame's vertical coordinates gives the relative Souriau index. -/
theorem maslovIndexRel_eq_algebraicTotalRel (ref : LagrangianFrame n)
    (valid : CrossingDeterminantsNonzero ((p :: tail).map (LagrangianPiece.applySymplectic ref.referenceToVertical)))
    (clear : ∀ q ∈ (p :: tail).map (LagrangianPiece.applySymplectic ref.referenceToVertical), VerticalSturmClear q)
    (gA gB : Rational) (ha : 0 < gA) (hb : 0 < gB)
    (ga : ∀ v, gA * vector v ≤ vector (matrixVector (path.applySymplectic ref.referenceToVertical).startX v))
    (gb : ∀ v, gB * vector v ≤ vector (matrixVector (path.applySymplectic ref.referenceToVertical).stopX v)) :
    maslovIndexRel path ref gA gB ha hb ga gb = maslovAlgebraicTotalRel path ref valid := by
  rw [maslovIndexRel_eq]
  exact maslovIndex_eq_algebraicTotal_of_sturmClear (path.applySymplectic ref.referenceToVertical) valid clear
    _ _ ha hb ga gb

/-- Every isolated inventory of the same crossing-form chain has the algebraic signed total. -/
theorem maslovAlgebraicTotal_eq_isolatedFlow (inv : IsolatedPathInventory (crossingFormChain path)) :
    maslovAlgebraicTotal path nz = inv.signedFlow := by
  let chain := crossingFormChain path
  let a := endpointClearOfZeroNullity _ (isolatedStartZero inv)
  let b := endpointClearOfZeroNullity _ (isolatedStopZero inv)
  exact (chain_matrix_algebraic_flow_eq chain nz.onChain
    (fun z => determinant_ne_zero_of_endpointClear (hermitian := chain.headHermitian) _ a
      ((detPoly_zero_iff _ chain.headHermitian _).mp z))
    (fun z => determinant_ne_zero_of_endpointClear (hermitian := chain.lastHermitian) _ b
      ((detPoly_zero_iff _ chain.lastHermitian _).mp z))).trans inv.signedFlow_eq_inertia_diff.symm

/-- The two inventories count the same distinct interior crossings and singular joins. -/
theorem maslovAlgebraicEventCount_eq_prepareInventory (w : IsolatedPathWitness (crossingFormChain path)) :
    maslovAlgebraicEventCount path nz = (Clusters.SturmMesh.prepareInventory w).eventCount :=
  chainMatrixEventCount_eq_prepareInventory w

end Purelib.LinearAlgebra.SpectralFlow.Maslov
