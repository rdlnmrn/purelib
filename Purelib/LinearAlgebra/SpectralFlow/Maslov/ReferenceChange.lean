module

import Purelib.LinearAlgebra.SpectralFlow.Maslov.Stabilization
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Homotopy
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Souriau
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Kashiwara
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Closed
public import Purelib.LinearAlgebra.SpectralFlow.Algebra
import Purelib.LinearAlgebra.Symplectic.GraphPath
import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Additivity
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.List.Map

/-! Endpoint Wall corrections for changes of reference on open Lagrangian paths. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.SpectralFlow.Algebra (EndpointActionGap)

private theorem capped_eq_closed_matching {n : Nat} {p : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (same : ps = qs) (capped : LagrangianPath (p :: ps)) (loop : LagrangianPath (p :: qs))
    (closed : loop.FrameClosure) (a b : Rational) (ha : 0 < a) (hb : 0 < b)
    (ga : ∀ v, a * vector v ≤ vector (matrixVector capped.startX v))
    (gb : ∀ v, b * vector v ≤ vector (matrixVector capped.stopX v)) :
    maslovIndex capped a b ha hb ga gb = closedMaslovIndex loop (souriauRay_of_frameClosure closed) := by
  subst qs
  cases LagrangianPath.eq_of_same_pieces capped loop
  exact maslovIndex_eq_closed_of_frameClosure capped closed a b ha hb ga gb

/-- A path and a return path have a reference-independent sum of capped indices. The return
must close the original frames geometrically, and the two joining frames must be transverse
in the chosen symplectic coordinates. -/
theorem maslovIndex_add_return_eq_closed {n : Nat} {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (back : LagrangianPath (q :: qs)) (time : path.stopParam = back.startParam)
    (x : path.stopX = back.startX) (y : path.stopY = back.startY) (closed : (path.concat back time x y).FrameClosure)
    (S : SymplecticBlock n) (a m b : Rational) (ha : 0 < a) (hm : 0 < m) (hb : 0 < b)
    (ga : ∀ v, a * vector v ≤ vector (matrixVector (path.applySymplectic S).startX v))
    (gm : ∀ v, m * vector v ≤ vector (matrixVector (path.applySymplectic S).stopX v))
    (gb : ∀ v, b * vector v ≤ vector (matrixVector (back.applySymplectic S).stopX v)) :
    maslovIndex (path.applySymplectic S) a m ha hm ga gm +
      maslovIndex (back.applySymplectic S) m b hm hb
        (by rw [← (LagrangianPath.applySymplectic_join S x y).1]; exact gm) gb =
      closedMaslovIndex (path.concat back time x y) (souriauRay_of_frameClosure closed) := by
  let first := path.applySymplectic S
  let last := back.applySymplectic S
  have matchTime : first.stopParam = last.startParam := by
    unfold LagrangianPath.stopParam
    rw [path.applySymplectic_lastPiece]
    exact time
  have matchFrame := LagrangianPath.applySymplectic_join S x y
  let joined := path.concat back time x y
  have sum := maslovIndex_concat first last matchTime matchFrame.1 matchFrame.2 a m b ha hm hb ga gm gb
  have pieces := Data.List.Map.map_append (LagrangianPiece.applySymplectic S) ps (q :: qs)
  exact sum.symm.trans ((capped_eq_closed_matching pieces.symm _ (joined.applySymplectic S)
    (closed.applySymplectic S) a b ha hb _ _).trans (closedMaslovIndex_symplectic joined closed S))

private theorem joinedBlocks {n : Nat} {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (first : LagrangianPath (p :: ps)) (next : LagrangianPath (q :: qs)) (same : first.stopFrame = next.startFrame) :
    (first.stopX, first.stopY) = (next.startX, next.startY) :=
  first.endpointFrameBlocks.2.symm.trans
    ((congrArg (fun F : LagrangianFrame n => (F.x, F.y)) same).trans next.endpointFrameBlocks.1)

private theorem periodic_return_eq {n : Nat} {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (back : LagrangianPath (q :: qs)) (time : path.stopParam = back.startParam)
    (start : back.startFrame = path.stopFrame) (stop : back.stopFrame = path.startFrame)
    (A : LagrangianFrame n) (g : Rational) (hg : 0 < g) (gap : back.PairGap A g)
    (S : SymplecticBlock n) (reg : scalarDeterminant n (A.applySymplectic S).x ≠ 0)
    (lo : EndpointActionGap (path.applySymplectic S).startX)
    (hi : EndpointActionGap (path.applySymplectic S).stopX) :
    let join := joinedBlocks path back start.symm
    let final := joinedBlocks back path stop
    let loop := path.concat back time (congrArg Prod.fst join) (congrArg Prod.snd join)
    let endPiece := path.concat_lastPiece back time (congrArg Prod.fst join) (congrArg Prod.snd join)
    let closed := LagrangianPath.FrameClosure.periodic loop
      ((congrArg (fun r : LagrangianPiece n => r.evalX r.stop) endPiece).trans (congrArg Prod.fst final))
      ((congrArg (fun r : LagrangianPiece n => r.evalY r.stop) endPiece).trans (congrArg Prod.snd final))
    let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
    2 * maslovIndex (path.applySymplectic S) lo.gap hi.gap lo.gapPos hi.gapPos lo.bound hi.bound =
      2 * closedMaslovIndex loop (souriauRay_of_frameClosure closed) +
        kashiwaraIndex P A path.stopFrame - kashiwaraIndex P A path.startFrame := by
  intro join final loop endPiece closed P
  have endX := (LagrangianPath.applySymplectic_join (first := back) (second := path) S
    (congrArg Prod.fst final) (congrArg Prod.snd final)).1
  have gb : ∀ v, lo.gap * vector v ≤ vector (matrixVector (back.applySymplectic S).stopX v) := by
    rw [endX]; exact lo.bound
  have ga : ∀ v, hi.gap * vector v ≤ vector (matrixVector (back.applySymplectic S).startX v) := by
    rw [← (LagrangianPath.applySymplectic_join (first := path) (second := back) S
      (congrArg Prod.fst join) (congrArg Prod.snd join)).1]
    exact hi.bound
  have sum := maslovIndex_add_return_eq_closed path back time
    (congrArg Prod.fst join) (congrArg Prod.snd join) closed S lo.gap hi.gap lo.gap
    lo.gapPos hi.gapPos lo.gapPos lo.bound hi.bound gb
  have wall := twice_maslovIndex_applySymplectic_eq_complement back S A reg hi.gap lo.gap g hi.gapPos lo.gapPos hg
    ga gb gap
  dsimp only at wall ⊢
  rw [stop, start] at wall
  dsimp only [loop, P] at ⊢
  omega0

private theorem periodic_return_formula {n : Nat} {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (back : LagrangianPath (q :: qs)) (time : path.stopParam = back.startParam)
    (start : back.startFrame = path.stopFrame) (stop : back.stopFrame = path.startFrame)
    (A : LagrangianFrame n) (g : Rational) (hg : 0 < g) (gap : back.PairGap A g) :
    ∃ value : Int, ∀ (S : SymplecticBlock n), scalarDeterminant n (A.applySymplectic S).x ≠ 0 →
      ∀ (lo : EndpointActionGap (path.applySymplectic S).startX)
        (hi : EndpointActionGap (path.applySymplectic S).stopX),
      let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
      2 * maslovIndex (path.applySymplectic S) lo.gap hi.gap lo.gapPos hi.gapPos lo.bound hi.bound =
        value + kashiwaraIndex P A path.stopFrame - kashiwaraIndex P A path.startFrame :=
  ⟨_, fun S reg lo hi => periodic_return_eq path back time start stop A g hg gap S reg lo hi⟩

/-- The open Souriau indices in two arbitrary symplectic coordinate systems differ by the
endpoint Wall correction. Only the two outer frames must be transverse in both systems. -/
theorem maslovIndex_change_coordinates {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (S T : SymplecticBlock n)
    (sa : EndpointActionGap (path.applySymplectic S).startX) (sb : EndpointActionGap (path.applySymplectic S).stopX)
    (ta : EndpointActionGap (path.applySymplectic T).startX) (tb : EndpointActionGap (path.applySymplectic T).stopX) :
    let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
    let Q := (LagrangianFrame.vertical n).applySymplectic T.inverse
    2 * maslovIndex (path.applySymplectic S) sa.gap sb.gap sa.gapPos sb.gapPos sa.bound sb.bound -
      2 * maslovIndex (path.applySymplectic T) ta.gap tb.gap ta.gapPos tb.gapPos ta.bound tb.bound =
      kashiwaraIndex P Q path.stopFrame - kashiwaraIndex P Q path.startFrame := by
  let V := LagrangianFrame.vertical n
  let P := V.applySymplectic S.inverse
  let Q := V.applySymplectic T.inverse
  let chart := LagrangianFrame.commonGraphChart [path.stopFrame, path.startFrame, P, Q]
  let K := LagrangianFrame.graphShear n chart.val
  let A := V.applySymplectic K.inverse
  let f := path.stopFrame.graphCoordinates chart.val (chart.property _ (.head _))
  let h := path.startFrame.graphCoordinates chart.val (chart.property _ (.tail _ (.head _)))
  let r := GraphPath.connect f h path.stopParam
  let back := r.val.path.applySymplectic K.inverse
  have frames := r.val.path.applySymplectic_endpointFrames K.inverse
  have start : back.startFrame = path.stopFrame := frames.1.trans
    ((congrArg (LagrangianFrame.applySymplectic K.inverse) r.property.2.1).trans
      (path.stopFrame.applySymplectic_inverse K))
  have stop : back.stopFrame = path.startFrame := frames.2.trans
    ((congrArg (LagrangianFrame.applySymplectic K.inverse) r.property.2.2).trans
      (path.startFrame.applySymplectic_inverse K))
  have time : path.stopParam = back.startParam := r.property.1.symm
  have gap : r.val.path.PairGap V r.val.gap := by
    intro q mem t inside v
    rw [LagrangianFrame.pairMatrix_vertical_left, (q.frameAt_blocks t inside).1]
    exact r.val.horizontal q mem t inside v
  obtain ⟨value, read⟩ := periodic_return_formula path back time start stop A r.val.gap r.val.positive
    (gap.applySymplectic K.inverse)
  have sr : scalarDeterminant n (P.applySymplectic K).x ≠ 0 := by
    rw [(P.graphShear_blocks chart.val).1]
    exact chart.property _ (.tail _ (.tail _ (.head _)))
  have tr : scalarDeterminant n (Q.applySymplectic K).x ≠ 0 := by
    rw [(Q.graphShear_blocks chart.val).1]
    exact chart.property _ (.tail _ (.tail _ (.tail _ (.head _))))
  have s := read S (LagrangianFrame.vertical_chart_regular S K sr) sa sb
  have t := read T (LagrangianFrame.vertical_chart_regular T K tr) ta tb
  have first := kashiwaraIndex_cocycle P Q A path.startFrame
  have last := kashiwaraIndex_cocycle P Q A path.stopFrame
  rw [s, t]
  change (value + kashiwaraIndex P A path.stopFrame - kashiwaraIndex P A path.startFrame) -
      (value + kashiwaraIndex Q A path.stopFrame - kashiwaraIndex Q A path.startFrame) =
      kashiwaraIndex P Q path.stopFrame - kashiwaraIndex P Q path.startFrame
  omega0

/-- Changing the reference Lagrangian on a path transverse to both references at its endpoints
changes twice the relative index by the difference of the two Kashiwara–Wall triple indices. -/
theorem maslovIndexRel_change_reference {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (P Q : LagrangianFrame n)
    (pa : EndpointActionGap (path.applySymplectic P.referenceToVertical).startX)
    (pb : EndpointActionGap (path.applySymplectic P.referenceToVertical).stopX)
    (qa : EndpointActionGap (path.applySymplectic Q.referenceToVertical).startX)
    (qb : EndpointActionGap (path.applySymplectic Q.referenceToVertical).stopX) :
    2 * maslovIndexRel path P pa.gap pb.gap pa.gapPos pb.gapPos pa.bound pb.bound -
      2 * maslovIndexRel path Q qa.gap qb.gap qa.gapPos qb.gapPos qa.bound qb.bound =
      kashiwaraIndex P Q path.stopFrame - kashiwaraIndex P Q path.startFrame := by
  rw [maslovIndexRel_eq, maslovIndexRel_eq, maslovIndex_change_coordinates path P.referenceToVertical
    Q.referenceToVertical pa pb qa qb, LagrangianFrame.vertical_inverse_referenceToVertical,
    LagrangianFrame.vertical_inverse_referenceToVertical]

/-- Relative to the standard vertical reference, `maslovIndexRel` coincides with `maslovIndex`. -/
theorem maslovIndexRel_vertical {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps))
    (a : EndpointActionGap path.startX) (b : EndpointActionGap path.stopX)
    (va : EndpointActionGap (path.applySymplectic (LagrangianFrame.vertical n).referenceToVertical).startX)
    (vb : EndpointActionGap (path.applySymplectic (LagrangianFrame.vertical n).referenceToVertical).stopX) :
    maslovIndexRel path (LagrangianFrame.vertical n) va.gap vb.gap va.gapPos vb.gapPos va.bound vb.bound =
      maslovIndex path a.gap b.gap a.gapPos b.gapPos a.bound b.bound := by
  let S := (LagrangianFrame.vertical n).referenceToVertical
  have hId : S = SymplecticBlock.id n := LagrangianFrame.referenceToVertical_vertical n
  have hMesh : ∀ {qs : List (LagrangianPiece n)} (ch : LagrangianPath qs), (ch.applySymplectic S).SameMesh ch := by
    intro qs ch
    induction ch with
    | single => exact .single rfl rfl
    | cons _ _ _ _ _ _ ih => exact .cons rfl rfl ih
  have hMap : ∀ (xs : List (LagrangianPiece n)) (k : Nat) (q1 q2 : LagrangianPiece n),
      (xs.map (LagrangianPiece.applySymplectic S))[k]? = some q1 → xs[k]? = some q2 →
        q1 = q2.applySymplectic S := by
    intro xs
    induction xs with
    | nil => intro k _ _ h; cases k <;> cases h
    | cons x rest ih =>
      intro k q1 q2 h1 h2
      cases k with
      | zero => cases h1; cases h2; rfl
      | succ k => exact ih k q1 q2 h1 h2
  have hEval (q : LagrangianPiece n) (t : Rational) :
      (q.applySymplectic S).evalX t = q.evalX t ∧ (q.applySymplectic S).evalY t = q.evalY t := by
    rw [hId]; exact q.applySymplectic_id_eval t
  rw [maslovIndexRel_eq]
  apply maslovIndex_eq_of_pointwise_eq (path.applySymplectic S) path (hMesh path)
    (fun k q1 q2 h1 h2 t => by rw [hMap (p :: ps) k q1 q2 h1 h2]; exact hEval q2 t)
  refine ⟨(hEval p p.start).1, (hEval p p.start).2, ?_, ?_⟩
  · unfold LagrangianPath.stopX; rw [path.applySymplectic_lastPiece]; exact (hEval path.lastPiece _).1
  · unfold LagrangianPath.stopY; rw [path.applySymplectic_lastPiece]; exact (hEval path.lastPiece _).2

/-- Comparing the vertical-reference open Souriau index with any transformed coordinate chart
introduces the endpoint Wall correction between the vertical frame and the pulled-back chart frame. -/
theorem maslovIndex_change_from_vertical {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (K : SymplecticBlock n)
    (a : EndpointActionGap path.startX) (b : EndpointActionGap path.stopX)
    (ka : EndpointActionGap (path.applySymplectic K).startX)
    (kb : EndpointActionGap (path.applySymplectic K).stopX) :
    let V := LagrangianFrame.vertical n
    let P := V.applySymplectic K.inverse
    2 * maslovIndex path a.gap b.gap a.gapPos b.gapPos a.bound b.bound -
      2 * maslovIndex (path.applySymplectic K) ka.gap kb.gap ka.gapPos kb.gapPos ka.bound kb.bound =
      kashiwaraIndex V P path.stopFrame - kashiwaraIndex V P path.startFrame := by
  let V := LagrangianFrame.vertical n
  let S := V.referenceToVertical
  have hId : S = SymplecticBlock.id n := LagrangianFrame.referenceToVertical_vertical n
  have hStartX : (path.applySymplectic S).startX = path.startX := by
    change (p.applySymplectic S).evalX p.start = p.evalX p.start
    rw [hId]; exact (p.applySymplectic_id_eval p.start).1
  have hStopX : (path.applySymplectic S).stopX = path.stopX := by
    unfold LagrangianPath.stopX
    rw [path.applySymplectic_lastPiece, hId]
    exact (path.lastPiece.applySymplectic_id_eval path.lastPiece.stop).1
  let va : EndpointActionGap (path.applySymplectic S).startX := ⟨a.gap, a.gapPos, by rw [hStartX]; exact a.bound⟩
  let vb : EndpointActionGap (path.applySymplectic S).stopX := ⟨b.gap, b.gapPos, by rw [hStopX]; exact b.bound⟩
  have eq := maslovIndex_change_coordinates path S K va vb ka kb
  have same := maslovIndexRel_vertical path a b va vb
  rw [maslovIndexRel_eq] at same
  dsimp only at eq ⊢
  rw [LagrangianFrame.vertical_inverse_referenceToVertical] at eq
  rw [← same]
  exact eq

/-- Concatenation additivity for the relative open Souriau index at a join transverse to `P`. -/
theorem maslovIndexRel_concat {n : Nat}
    {p1 : LagrangianPiece n} {t1 : List (LagrangianPiece n)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    (first : LagrangianPath (p1 :: t1)) (second : LagrangianPath (p2 :: t2)) (P : LagrangianFrame n)
    (hB : first.stopParam = second.startParam)
    (hX : first.stopX = second.startX) (hY : first.stopY = second.startY)
    (a : EndpointActionGap (first.applySymplectic P.referenceToVertical).startX)
    (m : EndpointActionGap (first.applySymplectic P.referenceToVertical).stopX)
    (c : EndpointActionGap (second.applySymplectic P.referenceToVertical).stopX) :
    let joined := first.concat second hB hX hY
    have hStart : (joined.applySymplectic P.referenceToVertical).startX =
        (first.applySymplectic P.referenceToVertical).startX := by
      cases first <;> rfl
    have hStop : (joined.applySymplectic P.referenceToVertical).stopX =
        (second.applySymplectic P.referenceToVertical).stopX := by
      unfold LagrangianPath.stopX
      rw [joined.applySymplectic_lastPiece, first.concat_lastPiece second hB hX hY,
        second.applySymplectic_lastPiece]
    maslovIndexRel joined P a.gap c.gap a.gapPos c.gapPos
        (by rw [hStart]; exact a.bound) (by rw [hStop]; exact c.bound) =
      maslovIndexRel first P a.gap m.gap a.gapPos m.gapPos a.bound m.bound +
        maslovIndexRel second P m.gap c.gap m.gapPos c.gapPos
          (by rw [← (LagrangianPath.applySymplectic_join P.referenceToVertical hX hY).1]; exact m.bound) c.bound := by
  intro joined hStart hStop
  let S := P.referenceToVertical
  have matchTime : (first.applySymplectic S).stopParam = (second.applySymplectic S).startParam := by
    unfold LagrangianPath.stopParam; rw [first.applySymplectic_lastPiece]; exact hB
  have matchFrame := LagrangianPath.applySymplectic_join (first := first) (second := second) S hX hY
  have pieces := Data.List.Map.map_append (LagrangianPiece.applySymplectic S) t1 (p2 :: t2)
  have samePath : ∀ {qs rs : List (LagrangianPiece n)} (eq : qs = rs)
      (u : LagrangianPath (p1.applySymplectic S :: qs)) (v : LagrangianPath (p1.applySymplectic S :: rs))
      (ga : ∀ w, a.gap * vector w ≤ vector (matrixVector u.startX w))
      (gc : ∀ w, c.gap * vector w ≤ vector (matrixVector u.stopX w))
      (ga' : ∀ w, a.gap * vector w ≤ vector (matrixVector v.startX w))
      (gc' : ∀ w, c.gap * vector w ≤ vector (matrixVector v.stopX w)),
      maslovIndex u a.gap c.gap a.gapPos c.gapPos ga gc =
        maslovIndex v a.gap c.gap a.gapPos c.gapPos ga' gc' := by
    intro qs rs eq u v ga gc ga' gc'
    subst rs
    cases LagrangianPath.eq_of_same_pieces u v
    exact maslovIndex_indep_gaps u a.gap c.gap a.gapPos c.gapPos ga gc a.gap c.gap a.gapPos c.gapPos ga' gc'
  rw [maslovIndexRel_eq, maslovIndexRel_eq, maslovIndexRel_eq]
  exact (samePath pieces (joined.applySymplectic S)
    ((first.applySymplectic S).concat (second.applySymplectic S) matchTime matchFrame.1 matchFrame.2)
    _ _ (by cases first <;> exact a.bound)
    (by
      unfold LagrangianPath.stopX
      rw [(first.applySymplectic S).concat_lastPiece (second.applySymplectic S) matchTime matchFrame.1 matchFrame.2]
      exact c.bound)).trans
    (maslovIndex_concat (first.applySymplectic S) (second.applySymplectic S)
      matchTime matchFrame.1 matchFrame.2 a.gap m.gap c.gap a.gapPos m.gapPos c.gapPos a.bound m.bound c.bound)

private theorem closed_eq_matching {n : Nat} {p : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (same : ps = qs) (u : LagrangianPath (p :: ps)) (v : LagrangianPath (p :: qs))
    (cu : u.FrameClosure) (cv : v.FrameClosure) :
    closedMaslovIndex u (souriauRay_of_frameClosure cu) =
      closedMaslovIndex v (souriauRay_of_frameClosure cv) := by
  subst qs
  cases LagrangianPath.eq_of_same_pieces u v
  rfl

private theorem regular_transported_complement {n : Nat} (P : LagrangianFrame n) (K S : SymplecticBlock n)
    (sr : scalarDeterminant n (P.applySymplectic K).x ≠ 0) :
    scalarDeterminant n
      ((((LagrangianFrame.vertical n).applySymplectic K.inverse).applySymplectic S).applySymplectic
        (P.applySymplectic S).referenceToVertical).x ≠ 0 := by
  let V := LagrangianFrame.vertical n
  let A := V.applySymplectic K.inverse
  let PS := P.applySymplectic S
  let AS := A.applySymplectic S
  let T := PS.referenceToVertical
  have hV : PS.applySymplectic T = V := by
    have e := PS.applySymplectic_blocks T
    have v := PS.referenceToVertical_maps_to_vertical
    exact LagrangianFrame.eq_of_blocks (e.1.trans v.1) (e.2.trans v.2)
  have hPair : (AS.applySymplectic T).x =
      Purelib.LinearAlgebra.Matrix.Arithmetic.scale (-1 : Gaussian.Basic.Canonical)
        (Purelib.LinearAlgebra.Matrix.Hermitian.adjoint (P.applySymplectic K).x) := by
    rw [← LagrangianFrame.pairMatrix_vertical_left (AS.applySymplectic T)]
    have h1 := PS.pairMatrix_applySymplectic AS T
    rw [hV] at h1
    have h2 := P.pairMatrix_applySymplectic A S
    have h3 := P.pairMatrix_applySymplectic A K
    dsimp only [A] at h3
    rw [LagrangianFrame.inverse_applySymplectic, LagrangianFrame.pairMatrix_vertical_right] at h3
    exact h1.trans (h2.trans h3.symm)
  rw [hPair, Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant_scale,
    Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant_adjoint]
  exact Gaussian.Basic.Canonical.mul_ne_zero
    (Gaussian.Power.pow_ne_zero_direct _ (by decide +kernel) n)
    (Gaussian.Basic.Canonical.conj_ne_zero sr)

private theorem periodic_loop_symplectic {n : Nat}
    {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (back : LagrangianPath (q :: qs))
    (time : path.stopParam = back.startParam)
    (start : back.startFrame = path.stopFrame) (stop : back.stopFrame = path.startFrame)
    (S : SymplecticBlock n)
    (timeS : (path.applySymplectic S).stopParam = (back.applySymplectic S).startParam)
    (startS : (back.applySymplectic S).startFrame = (path.applySymplectic S).stopFrame)
    (stopS : (back.applySymplectic S).stopFrame = (path.applySymplectic S).startFrame) :
    let j1 := joinedBlocks path back start.symm
    let f1 := joinedBlocks back path stop
    let l1 := path.concat back time (congrArg Prod.fst j1) (congrArg Prod.snd j1)
    let e1 := path.concat_lastPiece back time (congrArg Prod.fst j1) (congrArg Prod.snd j1)
    let c1 := LagrangianPath.FrameClosure.periodic l1
      ((congrArg (fun r : LagrangianPiece n => r.evalX r.stop) e1).trans (congrArg Prod.fst f1))
      ((congrArg (fun r : LagrangianPiece n => r.evalY r.stop) e1).trans (congrArg Prod.snd f1))
    let j2 := joinedBlocks (path.applySymplectic S) (back.applySymplectic S) startS.symm
    let f2 := joinedBlocks (back.applySymplectic S) (path.applySymplectic S) stopS
    let l2 := (path.applySymplectic S).concat (back.applySymplectic S) timeS
      (congrArg Prod.fst j2) (congrArg Prod.snd j2)
    let e2 := (path.applySymplectic S).concat_lastPiece (back.applySymplectic S) timeS
      (congrArg Prod.fst j2) (congrArg Prod.snd j2)
    let c2 := LagrangianPath.FrameClosure.periodic l2
      ((congrArg (fun r : LagrangianPiece n => r.evalX r.stop) e2).trans (congrArg Prod.fst f2))
      ((congrArg (fun r : LagrangianPiece n => r.evalY r.stop) e2).trans (congrArg Prod.snd f2))
    closedMaslovIndex l2 (souriauRay_of_frameClosure c2) =
      closedMaslovIndex l1 (souriauRay_of_frameClosure c1) := by
  intro j1 f1 l1 e1 c1 j2 f2 l2 e2 c2
  have hPieces := Data.List.Map.map_append (LagrangianPiece.applySymplectic S) ps (q :: qs)
  exact (closed_eq_matching hPieces.symm l2 (l1.applySymplectic S) c2 (c1.applySymplectic S)).trans
    (closedMaslovIndex_symplectic l1 c1 S)

private theorem symplectic_from_return {n : Nat} {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (back : LagrangianPath (q :: qs)) (time : path.stopParam = back.startParam)
    (start : back.startFrame = path.stopFrame) (stop : back.stopFrame = path.startFrame)
    (P A : LagrangianFrame n) (S : SymplecticBlock n) (g : Rational) (hg : 0 < g) (gap : back.PairGap A g)
    (hRegP : scalarDeterminant n (A.applySymplectic P.referenceToVertical).x ≠ 0)
    (hRegPS : scalarDeterminant n
      ((A.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).x ≠ 0)
    (pa : EndpointActionGap (path.applySymplectic P.referenceToVertical).startX)
    (pb : EndpointActionGap (path.applySymplectic P.referenceToVertical).stopX)
    (sa : EndpointActionGap
      ((path.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).startX)
    (sb : EndpointActionGap
      ((path.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).stopX) :
    maslovIndexRel (path.applySymplectic S) (P.applySymplectic S) sa.gap sb.gap sa.gapPos sb.gapPos sa.bound sb.bound =
      maslovIndexRel path P pa.gap pb.gap pa.gapPos pb.gapPos pa.bound pb.bound := by
  have h1 := periodic_return_eq path back time start stop A g hg gap P.referenceToVertical hRegP pa pb
  dsimp only at h1
  rw [LagrangianFrame.vertical_inverse_referenceToVertical] at h1
  have timeS : (path.applySymplectic S).stopParam = (back.applySymplectic S).startParam := by
    unfold LagrangianPath.stopParam; rw [path.applySymplectic_lastPiece]; exact time
  have startS : (back.applySymplectic S).startFrame = (path.applySymplectic S).stopFrame := by
    rw [(back.applySymplectic_endpointFrames S).1, (path.applySymplectic_endpointFrames S).2, start]
  have stopS : (back.applySymplectic S).stopFrame = (path.applySymplectic S).startFrame := by
    rw [(back.applySymplectic_endpointFrames S).2, (path.applySymplectic_endpointFrames S).1, stop]
  have h2 := periodic_return_eq (path.applySymplectic S) (back.applySymplectic S) timeS startS stopS
    (A.applySymplectic S) g hg (gap.applySymplectic S) (P.applySymplectic S).referenceToVertical hRegPS sa sb
  dsimp only at h2
  rw [LagrangianFrame.vertical_inverse_referenceToVertical] at h2
  have hKStop : kashiwaraIndex (P.applySymplectic S) (A.applySymplectic S) (path.applySymplectic S).stopFrame =
      kashiwaraIndex P A path.stopFrame := by
    rw [(path.applySymplectic_endpointFrames S).2, kashiwaraIndex_symplectic S]
  have hKStart : kashiwaraIndex (P.applySymplectic S) (A.applySymplectic S) (path.applySymplectic S).startFrame =
      kashiwaraIndex P A path.startFrame := by
    rw [(path.applySymplectic_endpointFrames S).1, kashiwaraIndex_symplectic S]
  rw [hKStop, hKStart] at h2
  have hClosedEq := periodic_loop_symplectic path back time start stop S timeS startS stopS
  dsimp only at hClosedEq
  rw [maslovIndexRel_eq, maslovIndexRel_eq]
  rw [hClosedEq] at h2
  omega0

/-- Arbitrary symplectic invariance of the open relative Maslov index: applying any ambient
symplectic transformation `S` to both an open Lagrangian path and its reference Lagrangian `P`
leaves `maslovIndexRel` unchanged. -/
theorem maslovIndexRel_symplectic {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (P : LagrangianFrame n) (S : SymplecticBlock n)
    (pa : EndpointActionGap (path.applySymplectic P.referenceToVertical).startX)
    (pb : EndpointActionGap (path.applySymplectic P.referenceToVertical).stopX)
    (sa : EndpointActionGap
      ((path.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).startX)
    (sb : EndpointActionGap
      ((path.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).stopX) :
    maslovIndexRel (path.applySymplectic S) (P.applySymplectic S) sa.gap sb.gap sa.gapPos sb.gapPos sa.bound sb.bound =
      maslovIndexRel path P pa.gap pb.gap pa.gapPos pb.gapPos pa.bound pb.bound := by
  let V := LagrangianFrame.vertical n
  let chart := LagrangianFrame.commonGraphChart [path.stopFrame, path.startFrame, P]
  let K := LagrangianFrame.graphShear n chart.val
  let A := V.applySymplectic K.inverse
  let f := path.stopFrame.graphCoordinates chart.val (chart.property _ (.head _))
  let h := path.startFrame.graphCoordinates chart.val (chart.property _ (.tail _ (.head _)))
  let r := GraphPath.connect f h path.stopParam
  let back := r.val.path.applySymplectic K.inverse
  have frames := r.val.path.applySymplectic_endpointFrames K.inverse
  have start : back.startFrame = path.stopFrame := frames.1.trans
    ((congrArg (LagrangianFrame.applySymplectic K.inverse) r.property.2.1).trans
      (path.stopFrame.applySymplectic_inverse K))
  have stop : back.stopFrame = path.startFrame := frames.2.trans
    ((congrArg (LagrangianFrame.applySymplectic K.inverse) r.property.2.2).trans
      (path.startFrame.applySymplectic_inverse K))
  have time : path.stopParam = back.startParam := r.property.1.symm
  have gap : back.PairGap A r.val.gap := by
    have base : r.val.path.PairGap V r.val.gap := by
      intro q mem t inside v
      rw [LagrangianFrame.pairMatrix_vertical_left, (q.frameAt_blocks t inside).1]
      exact r.val.horizontal q mem t inside v
    exact base.applySymplectic K.inverse
  have sr : scalarDeterminant n (P.applySymplectic K).x ≠ 0 := by
    rw [(P.graphShear_blocks chart.val).1]
    exact chart.property _ (.tail _ (.tail _ (.head _)))
  have hRegP : scalarDeterminant n (A.applySymplectic P.referenceToVertical).x ≠ 0 :=
    LagrangianFrame.vertical_chart_regular P.referenceToVertical K
      (by rw [LagrangianFrame.vertical_inverse_referenceToVertical]; exact sr)
  exact symplectic_from_return path back time start stop P A S r.val.gap r.val.positive gap
    hRegP (regular_transported_complement P K S sr) pa pb sa sb

end Purelib.LinearAlgebra.SpectralFlow.Maslov
