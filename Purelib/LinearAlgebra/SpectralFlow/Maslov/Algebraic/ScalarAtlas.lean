module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Atlas
public import Purelib.LinearAlgebra.Symplectic.ScalarShear
import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
import Purelib.RootIsolation.Sturm.Count.Comparison
import Purelib.Algebra.Ring.Multiplication
import Purelib.Tactic.Ring

/-! Certified finite symplectic charts for spatial paths of elementary plane shears. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Symplectic
open ScalarShear (coordinate)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_one)
open Purelib.LinearAlgebra.SpectralFlow.Algebraic (detPoly)
open Purelib.RootIsolation.Sturm.Count (count_zero_of_constant)

/-- For a real plane frame the Wall signature against the axes is the sign of its coordinate product. -/
theorem wall_axes_scalar (F : LagrangianFrame 1) (x y : Rational) (hx : F.x = coordinate x) (hy : F.y = coordinate y) :
    kashiwaraIndex (LagrangianFrame.vertical 1) (LagrangianFrame.horizontal 1) F = Rat.Sign.Basic.sign (y * x) := by
  let Q := Matrix.Multiplication.mul (Matrix.Hermitian.adjoint F.y) F.x
  have eq : Q = coordinate (y * x) := by
    dsimp only [Q]
    rw [hy, hx, ScalarShear.coordinate_adjoint, ScalarShear.coordinate_mul]
  rw [kashiwaraIndex_vertical_horizontal F, Matrix.Hermitian.signature_one]
  change Rat.Sign.Basic.sign (Q 0 0).re = _
  rw [eq, coordinate, Matrix.matrixOfFn_apply]

private theorem det_coordinate (x : Rational) : scalarDeterminant 1 (coordinate x) = ⟨x, 0⟩ := by
  rw [scalarDeterminant_one, coordinate, Matrix.matrixOfFn_apply]

private theorem real_ne {x : Rational} (nx : x ≠ 0) : (⟨x, 0⟩ : Canonical) ≠ 0 :=
  fun eq => nx (congrArg Canonical.re eq)

private def chartWithFixedVertical (p : LagrangianPiece 1) (u : Rational × Rational)
    (original : p.evalX p.start = coordinate u.1 ∧ p.evalY p.start = coordinate u.2)
    (a b c d : Rational) (det : a * d - c * b = 1) (k : Rational) (kn : k ≠ 0)
    (xStart : a * u.1 + b * u.2 ≠ 0)
    (vertical : ∀ t, (p.applySymplectic (ScalarShear.chart a b c d det)).evalY t = coordinate k) :
    { seg : ChartSegment 1 // seg.piece = p } := by
  let S := ScalarShear.chart a b c d det
  let q := p.applySymplectic S
  let K := Gaussian.Norm.Basic.normSq (⟨k, 0⟩ : Canonical)
  have nk : K ≠ 0 := (Gaussian.Norm.Basic.normSq_pos (real_ne kn)).ne'
  have gram t : (detPoly (yGramPiece q)).eval t = K := by
    rw [detPoly_yGramPiece_eval, vertical, det_coordinate]
  have clear : VerticalSturmClear q := ⟨.inl (fun eq => nk ((gram _).symm.trans eq)),
    count_zero_of_constant _ nk gram⟩
  have yn : scalarDeterminant 1 (q.evalY p.start) ≠ 0 := by
    rw [vertical, det_coordinate]; exact real_ne kn
  have xn : scalarDeterminant 1 (q.evalX p.start) ≠ 0 := by
    rw [(ScalarShear.chart_eval a b c d det p _ _ _ original.1 original.2).1, det_coordinate]
    exact real_ne xStart
  have regular : (detPoly (crossingFormPiece q)).eval p.start ≠ 0 :=
    fun eq => xn ((crossingForm_det_zero_iff q p.start yn).1 eq)
  exact ⟨⟨p, S, clear, Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne regular⟩, rfl⟩

/-- Choose a chart for an elementary segment using a fixed nonzero coordinate as its vertical coordinate.

An upper chart shear clears its initial horizontal coordinate even when the entire original segment is stationary. -/
def scalarChart (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    { seg : ChartSegment 1 // seg.piece = s.piece u nz start } := by
  let p := s.piece u nz start
  have original := s.piece_start u nz start
  by_cases fixedX : (s.velocity u).1 = 0 ∧ u.1 ≠ 0
  · let k : Rational := if u.2 = 0 then 1 else 0
    have det : k * 0 - (-1) * 1 = 1 := by ring1
    apply chartWithFixedVertical p u original k (-1) 1 0 det u.1 fixedX.2
    · by_cases y : u.2 = 0
      · dsimp only [k]; rw [ite_eq_left y, y, one_mul, mul_zero, add_zero]; exact fixedX.2
      · dsimp only [k]; rw [ite_eq_right y, zero_mul, zero_add, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]
        exact fun eq => y (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero eq)
    · intro t
      have read := s.piece_eval u nz start t
      rw [(ScalarShear.chart_eval k (-1) 1 0 det p t _ _ read.1 read.2).2, one_mul, zero_mul, add_zero]
      apply congrArg coordinate
      change u.1 + (t - start) * _ = u.1
      rw [fixedX.1, mul_zero, add_zero]
  · have fixedY := (s.fixed_coordinate u nz).resolve_left fixedX
    let k : Rational := if u.1 = 0 then 1 else 0
    have det : 1 * 1 - 0 * k = 1 := by ring1
    apply chartWithFixedVertical p u original 1 k 0 1 det u.2 fixedY.2
    · by_cases x : u.1 = 0
      · dsimp only [k]; rw [ite_eq_left x, x, one_mul, one_mul, zero_add]; exact fixedY.2
      · dsimp only [k]; rw [ite_eq_right x, one_mul, zero_mul, add_zero]; exact x
    · intro t
      have read := s.piece_eval u nz start t
      rw [(ScalarShear.chart_eval 1 k 0 1 det p t _ _ read.1 read.2).2, zero_mul, one_mul, zero_add]
      apply congrArg coordinate
      change u.2 + (t - start) * _ = u.2
      rw [fixedY.1, mul_zero, add_zero]

private theorem wall_vertical_column (D F : LagrangianFrame 1) (r : Rational)
    (hx : D.x = coordinate 0) (hy : D.y = coordinate r) :
    kashiwaraIndex (LagrangianFrame.vertical 1) D F = 0 := by
  let V := LagrangianFrame.vertical 1
  have col := ScalarShear.vertical_coordinates
  have xx : D.x = Matrix.Multiplication.mul V.x (coordinate r) := by
    rw [hx, show V.x = coordinate 0 from col.1, ScalarShear.coordinate_mul, zero_mul]
  have yy : D.y = Matrix.Multiplication.mul V.y (coordinate r) := by
    rw [hy, show V.y = coordinate 1 from col.2, ScalarShear.coordinate_mul, one_mul]
  exact (kashiwaraIndex_rightMul_second V V D F (coordinate r) xx yy).trans (kashiwaraIndex_self_left V F)

/-- The exact doubled contribution of an elementary plane shear.

A fixed nonzero horizontal coordinate precludes a vertical crossing. With a fixed vertical coordinate
the contribution is the change in the sign of the scalar crossing form, including zero endpoint values. -/
private theorem scalarChart_fixed_coordinate (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0)
    (start : Rational) :
    let v := s.act 1 u
    (scalarChart s u nz start).val.correctedTwice = if (s.velocity u).1 = 0 ∧ u.1 ≠ 0 then 0 else
      Rat.Sign.Basic.sign (v.2 * v.1) - Rat.Sign.Basic.sign (u.2 * u.1) := by
  let seg := (scalarChart s u nz start).val
  let p := s.piece u nz start
  let V := LagrangianFrame.vertical 1
  let F := p.frameAt p.start ⟨le_rfl, p.ordered.le⟩
  let G := p.frameAt p.stop ⟨p.ordered.le, le_rfl⟩
  have original : seg.piece = p := (scalarChart s u nz start).property
  have read := seg.correctedTwiceRel_eq_complement V
  rw [original] at read
  change seg.correctedTwice = kashiwaraIndex V seg.complement G - kashiwaraIndex V seg.complement F at read
  change seg.correctedTwice = _
  rw [read]
  by_cases fixedX : (s.velocity u).1 = 0 ∧ u.1 ≠ 0
  · rw [ite_eq_left fixedX]
    let k : Rational := if u.2 = 0 then 1 else 0
    have det : k * 0 - (-1) * 1 = 1 := by ring1
    have eq : seg.chart = ScalarShear.chart k (-1) 1 0 det := by
      dsimp only [seg, scalarChart]; rw [dite_eq_left fixedX]; rfl
    have c := ScalarShear.chart_complement k (-1) 1 0 det
    have h : seg.complement.x = coordinate 0 ∧ seg.complement.y = coordinate (-1) := by
      dsimp only [ChartSegment.complement]; rw [eq]; exact c
    rw [wall_vertical_column _ _ _ h.1 h.2, wall_vertical_column _ _ _ h.1 h.2, sub_self]
  · rw [ite_eq_right fixedX]
    let k : Rational := if u.1 = 0 then 1 else 0
    have det : 1 * 1 - 0 * k = 1 := by ring1
    have eq : seg.chart = ScalarShear.chart 1 k 0 1 det := by
      dsimp only [seg, scalarChart]; rw [dite_eq_right fixedX]; rfl
    have c := ScalarShear.chart_complement 1 k 0 1 det
    dsimp only at c
    rw [neg_zero] at c
    have axes := ScalarShear.horizontal_coordinates
    have complement : seg.complement = LagrangianFrame.horizontal 1 := by
      dsimp only [ChartSegment.complement]; rw [eq]
      exact LagrangianFrame.eq_of_blocks (c.1.trans axes.1.symm) (c.2.trans axes.2.symm)
    have startFrame := p.frameAt_blocks p.start ⟨le_rfl, p.ordered.le⟩
    have stopFrame := p.frameAt_blocks p.stop ⟨p.ordered.le, le_rfl⟩
    have a := s.piece_start u nz start
    have b := s.piece_stop u nz start
    rw [complement, wall_axes_scalar G _ _ (stopFrame.1.trans b.1) (stopFrame.2.trans b.2),
      wall_axes_scalar F _ _ (startFrame.1.trans a.1) (startFrame.2.trans a.2)]

/-- The doubled signed crossing of a plane shear. A lower shear fixes the horizontal coordinate.
An upper shear records the change of sign of the crossing form at its actual endpoints. -/
@[expose] def scalarShearJumpTwice (s : ScalarShear) (u : Rational × Rational) : Int :=
  match s with
  | .lower _ => 0
  | .upper _ => Rat.Sign.Basic.sign (u.2 * (s.act 1 u).1) - Rat.Sign.Basic.sign (u.2 * u.1)

/-- The pointwise sign formula agrees with the corrected Wall and Sturm count, even at a vertical endpoint. -/
theorem scalarChart_correctedTwice (s : ScalarShear) (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0)
    (start : Rational) : (scalarChart s u nz start).val.correctedTwice = scalarShearJumpTwice s u := by
  rw [scalarChart_fixed_coordinate]
  cases s with
  | upper a =>
    change (if a * u.2 = 0 ∧ u.1 ≠ 0 then 0 else _) = _
    have y : ((ScalarShear.upper a).act 1 u).2 = u.2 := by change _ + 1 * 0 = _; rw [mul_zero, add_zero]
    rw [y]
    split
    next fixed =>
      have x : ((ScalarShear.upper a).act 1 u).1 = u.1 := by
        change _ + 1 * (a * u.2) = _; rw [fixed.1, one_mul, add_zero]
      rw [scalarShearJumpTwice, x, sub_self]
    next => rfl
  | lower a =>
    change (if (0 : Rational) = 0 ∧ u.1 ≠ 0 then 0 else _) = 0
    split
    next => rfl
    next no =>
      by_cases x : u.1 = 0
      · have z : ((ScalarShear.lower a).act 1 u).1 = 0 := by
          change u.1 + 1 * 0 = 0; rw [x, mul_zero, add_zero]
        rw [z, x, mul_zero, mul_zero, sub_self]
      · exact (no ⟨rfl, x⟩).elim

/-- Sum the doubled elementary jumps while propagating the original rational state. -/
@[expose] def scalarShearTotalTwice (u : Rational × Rational) : List ScalarShear → Int
  | [] => 0
  | s :: tail => scalarShearJumpTwice s u + scalarShearTotalTwice (s.act 1 u) tail

/-- Concatenating two spatial shear sequences adds their jumps at the propagated intermediate state. -/
theorem scalarShearTotalTwice_append (tail : List ScalarShear) : ∀ (initial : List ScalarShear)
    (u : Rational × Rational), scalarShearTotalTwice u (initial ++ tail) = scalarShearTotalTwice u initial +
      scalarShearTotalTwice (initial.foldl (fun w s => s.act 1 w) u) tail
  | [], u => (Int.zero_add _).symm
  | s :: rest, u => by
    change scalarShearJumpTwice s u + scalarShearTotalTwice (s.act 1 u) (rest ++ tail) = _
    rw [scalarShearTotalTwice_append tail rest, ← Int.add_assoc]
    rfl

private def chartList (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    List ScalarShear → List (ChartSegment 1)
  | [] => []
  | s :: rest => (scalarChart s u nz start).val :: chartList (s.act 1 u) (s.nonzero 1 u nz) (start + 1) rest

private theorem chartList_pieces (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    ∀ ops, (chartList u nz start ops).map ChartSegment.piece = ScalarShear.pieces u nz start ops
  | [] => rfl
  | s :: ops => congrArg₂ List.cons (scalarChart s u nz start).property (chartList_pieces _ _ _ ops)

/-- Assemble the certified charts on the original matched spatial path. -/
def scalarAtlas (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational)
    (s : ScalarShear) (rest : List ScalarShear) : SymplecticAtlas 1 := by
  let first := scalarChart s u nz start
  let tail := chartList (s.act 1 u) (s.nonzero 1 u nz) (start + 1) rest
  refine ⟨first.val, tail, ?_⟩
  dsimp only [tail]
  rw [first.property, chartList_pieces]
  exact ScalarShear.path u nz start s rest

/-- The atlas uses every original polynomial piece in the original traversal order. -/
theorem scalarAtlas_pieces (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational)
    (s : ScalarShear) (rest : List ScalarShear) :
    let atlas := scalarAtlas u nz start s rest
    atlas.first.piece :: atlas.tail.map ChartSegment.piece = ScalarShear.pieces u nz start (s :: rest) :=
  congrArg₂ List.cons (scalarChart s u nz start).property (chartList_pieces _ _ _ rest)

/-- The first and last pieces in the scalar atlas are the endpoint pieces of the original path. -/
theorem scalarAtlas_endpoints (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational)
    (s : ScalarShear) (rest : List ScalarShear) :
    let atlas := scalarAtlas u nz start s rest
    atlas.first.piece = s.piece u nz start ∧ atlas.path.lastPiece = (ScalarShear.path u nz start s rest).lastPiece :=
  ⟨(scalarChart s u nz start).property, LagrangianPath.lastPiece_eq_of_pieces_eq
    (scalarAtlas_pieces u nz start s rest) _ _⟩

private theorem chartList_total (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational) :
    ∀ ops, ((chartList u nz start ops).map ChartSegment.correctedTwice).sum = scalarShearTotalTwice u ops
  | [] => rfl
  | s :: rest => congrArg₂ (· + ·) (scalarChart_correctedTwice s u nz start) (chartList_total _ _ _ rest)

/-- The doubled atlas Maslov index is computed by adding the endpoint sign changes of the original plane shears. -/
theorem scalarAtlas_totalTwice (u : Rational × Rational) (nz : u.1 ≠ 0 ∨ u.2 ≠ 0) (start : Rational)
    (s : ScalarShear) (rest : List ScalarShear) :
    atlasMaslovTotalTwice (scalarAtlas u nz start s rest) = scalarShearTotalTwice u (s :: rest) := by
  rw [atlasMaslovTotalTwice_eq_sum]
  exact congrArg₂ (· + ·) (scalarChart_correctedTwice s u nz start) (chartList_total _ _ _ rest)

end Purelib.LinearAlgebra.SpectralFlow.Maslov
