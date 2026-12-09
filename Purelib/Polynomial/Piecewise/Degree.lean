module

public import Purelib.Polynomial.Piecewise.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Scalar.BoundaryAlgebraic
public import Purelib.RootIsolation.Sturm.Cut.Relation
import Purelib.Polynomial.Dense.Rational.Roots.Crossing
import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Algebraic 1D Brouwer degree, constructive IVT, and planar ray-crossing winding for piecewise-polynomial paths. -/

public section

namespace Purelib.Polynomial.Piecewise

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Sign.Basic (sign sign_of_pos sign_of_neg)
open Purelib.Data.List.Membership
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Roots
open FactorAt (negativeInertia)
open Purelib.LinearAlgebra.SpectralFlow.Scalar
open Purelib.RootIsolation.Sturm.Cut (SingletonCut)

/-! ## 1. Algebraic 1D Brouwer degree and constructive algebraic IVT -/

/-- Exact signed crossing count on a single nonzero piece `p - y` (interior events only). -/
def pieceInteriorDegree (piece : Piece) (y : Rational)
    (nz : (piece.poly - DensePolynomial.constant y).isZero = false) : Int :=
  (fullAlgebraicInventory (piece.poly - DensePolynomial.constant y) nz piece.cell).interiorTotal

set_option genInjectivity false in
/-- Reading pair tracking inward negative inertias and accumulated crossing sum along a piecewise chain. -/
private structure DegreeReading (a b : Int) where
  enter : Int
  leave : Int
  total : Int
  enter_eq : enter = a
  leave_eq : leave = b
  telescopes : total = enter - leave

private abbrev pieceStartInertia (p : Piece) (y : Rational)
    (nz : (p.poly - DensePolynomial.constant y).isZero = false) : Int :=
  negativeInertia (factorAt (p.poly - DensePolynomial.constant y) nz p.start).rightSign

private abbrev pieceStopInertia (p : Piece) (y : Rational)
    (nz : (p.poly - DensePolynomial.constant y).isZero = false) : Int :=
  negativeInertia (factorAt (p.poly - DensePolynomial.constant y) nz p.stop).leftSign

private def singleDegreeReading (p : Piece) (y : Rational)
    (nz : (p.poly - DensePolynomial.constant y).isZero = false) :
    DegreeReading (pieceStartInertia p y nz) (pieceStopInertia p y nz) :=
  let inv := fullAlgebraicInventory (p.poly - DensePolynomial.constant y) nz p.cell
  ⟨negativeInertia inv.boundary.lowerFactor.rightSign,
   negativeInertia inv.boundary.upperFactor.leftSign,
   inv.interiorTotal,
   congrArg negativeInertia (inv.boundary.lowerFactor.signs_eq (factorAt _ nz p.start)).2,
   congrArg negativeInertia (inv.boundary.upperFactor.signs_eq (factorAt _ nz p.stop)).1,
   inv.interiorTotal_eq⟩

private def DegreeReading.join {a b c d : Int} (l : DegreeReading a b) (r : DegreeReading c d) :
    DegreeReading a d :=
  ⟨l.enter, r.leave, l.total + (l.leave - r.enter) + r.total, l.enter_eq, r.leave_eq,
    by rw [l.telescopes, r.telescopes]; omega0⟩

private def listDegreeReading : (ps : List Piece) → (hne : ps ≠ []) → (y : Rational) →
    (nz : ∀ p ∈ ps, (p.poly - DensePolynomial.constant y).isZero = false) →
    DegreeReading (pieceStartInertia (firstPiece ps hne) y (nz _ (firstPiece_mem ps hne)))
      (pieceStopInertia (lastPiece ps hne) y (nz _ (lastPiece_mem ps hne)))
  | [], hne, _, _ => (hne rfl).elim
  | [p], _, y, nz => singleDegreeReading p y (nz p (.head _))
  | p :: q :: rest, _, y, nz =>
    (singleDegreeReading p y (nz p (.head _))).join
      (listDegreeReading (q :: rest) (List.cons_ne_nil _ _) y (fun a m => nz a (.tail _ m)))

/-- **Algebraic 1D Brouwer degree** of a piecewise polynomial `f` at target value `y`,
summing signed interior crossings on each piece and single join jumps across every breakpoint. -/
def PiecewisePoly.brouwerDegree (f : PiecewisePoly) (y : Rational)
    (nz : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false) : Int :=
  (listDegreeReading f.pieces f.nonempty y nz).total

/-- **Boundary-sign theorem for 1D Brouwer degree (with endpoints):**
including both outer half-jumps gives the exact endpoint negative-inertia drop. -/
theorem PiecewisePoly.brouwerDegree_with_endpoints (f : PiecewisePoly) (y : Rational)
    (nz : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false) :
    (factorAt (f.head.poly - DensePolynomial.constant y)
      (nz _ (firstPiece_mem f.pieces f.nonempty)) f.start).initialJump +
      f.brouwerDegree y nz +
      (factorAt (f.last.poly - DensePolynomial.constant y)
        (nz _ (lastPiece_mem f.pieces f.nonempty)) f.stop).terminalJump =
      negativeInertia (sign (f.eval f.start - y)) - negativeInertia (sign (f.eval f.stop - y)) := by
  let rd := listDegreeReading f.pieces f.nonempty y nz
  have hTot : f.brouwerDegree y nz = rd.enter - rd.leave := rd.telescopes
  rw [hTot, rd.enter_eq, rd.leave_eq, f.eval_start, f.eval_stop]
  unfold FactorAt.initialJump FactorAt.terminalJump pieceStartInertia pieceStopInertia
  dsimp only [PiecewisePoly.head, PiecewisePoly.last, PiecewisePoly.start, PiecewisePoly.stop]
  change (negativeInertia (sign (((firstPiece f.pieces f.nonempty).poly - DensePolynomial.constant y).eval
      (firstPiece f.pieces f.nonempty).start)) - _) + _ +
    (_ - negativeInertia (sign (((lastPiece f.pieces f.nonempty).poly - DensePolynomial.constant y).eval
      (lastPiece f.pieces f.nonempty).stop))) = _
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant, DensePolynomial.eval_sub, DensePolynomial.eval_constant]
  change (negativeInertia (sign ((firstPiece f.pieces f.nonempty).eval
      (firstPiece f.pieces f.nonempty).start - y)) - _) +
    _ + (_ - negativeInertia (sign ((lastPiece f.pieces f.nonempty).eval
      (lastPiece f.pieces f.nonempty).stop - y))) = _
  omega0

private theorem eval_sub_const_ne_zero {p : CoordinatePolynomial} {x y : Rational} (h : p.eval x ≠ y) :
    (p - DensePolynomial.constant y).eval x ≠ 0 := by
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant]
  intro z
  exact h (Purelib.Algebra.Group.eq_of_sub_eq_zero z)

/-- **Boundary-sign theorem for regular values:** when `f(a) ≠ y` and `f(b) ≠ y`,
`brouwerDegree f y = negativeInertia (sign (f(a) - y)) - negativeInertia (sign (f(b) - y))`. -/
theorem PiecewisePoly.brouwerDegree_eq_boundary_inertia (f : PiecewisePoly) (y : Rational)
    (nz : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (lo : f.eval f.start ≠ y) (hi : f.eval f.stop ≠ y) :
    f.brouwerDegree y nz =
      negativeInertia (sign (f.eval f.start - y)) - negativeInertia (sign (f.eval f.stop - y)) := by
  have hFull := f.brouwerDegree_with_endpoints y nz
  have hLo := eval_sub_const_ne_zero (f.eval_start ▸ lo)
  have hHi := eval_sub_const_ne_zero (f.eval_stop ▸ hi)
  rw [((factorAt _ _ _).endpoint_jumps_of_regular hLo).1,
    ((factorAt _ _ _).endpoint_jumps_of_regular hHi).2, Int.zero_add, Int.add_zero] at hFull
  exact hFull

/-- Twice the algebraic 1D Brouwer degree at a regular value equals `sign (f(b) - y) - sign (f(a) - y)`. -/
theorem PiecewisePoly.two_mul_brouwerDegree (f : PiecewisePoly) (y : Rational)
    (nz : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (lo : f.eval f.start ≠ y) (hi : f.eval f.stop ≠ y) :
    2 * f.brouwerDegree y nz = sign (f.eval f.stop - y) - sign (f.eval f.start - y) := by
  rw [f.brouwerDegree_eq_boundary_inertia y nz lo hi]
  have unitOfNe {u : Rational} (hu : u ≠ y) : sign (u - y) = 1 ∨ sign (u - y) = -1 := by
    rcases lt_trichotomy (u - y) 0 with hn | hz | hp
    · exact .inr (sign_of_neg hn)
    · exact (hu (Purelib.Algebra.Group.eq_of_sub_eq_zero hz)).elim
    · exact .inl (sign_of_pos hp)
  rcases unitOfNe lo with sL | sL <;> rcases unitOfNe hi with sH | sH <;>
    rw [sL, sH] <;> decide

private theorem ne_of_sign_eq_ne {a b y : Rational} (ha : a ≠ y) (hSign : sign (a - y) = sign (b - y)) :
    b ≠ y := fun hb => by
  rw [hb, sub_self, Sign.Basic.sign_zero] at hSign
  rcases lt_trichotomy (a - y) 0 with hn | hz | hp
  · rw [sign_of_neg hn] at hSign; cases hSign
  · exact ha (Purelib.Algebra.Group.eq_of_sub_eq_zero hz)
  · rw [sign_of_pos hp] at hSign; cases hSign

/-- **Homotopy invariance of 1D Brouwer degree:** any two piecewise polynomials with matching regular
endpoint signs relative to `y` have identical Brouwer degrees. -/
theorem PiecewisePoly.brouwerDegree_homotopy_invariant (f g : PiecewisePoly) (y : Rational)
    (nzF : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (nzG : ∀ p ∈ g.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (loF : f.eval f.start ≠ y) (hiF : f.eval f.stop ≠ y)
    (sameLo : sign (f.eval f.start - y) = sign (g.eval g.start - y))
    (sameHi : sign (f.eval f.stop - y) = sign (g.eval g.stop - y)) :
    f.brouwerDegree y nzF = g.brouwerDegree y nzG := by
  rw [f.brouwerDegree_eq_boundary_inertia y nzF loF hiF,
    g.brouwerDegree_eq_boundary_inertia y nzG (ne_of_sign_eq_ne loF sameLo) (ne_of_sign_eq_ne hiF sameHi),
    sameLo, sameHi]

/-- **Concatenation additivity of 1D Brouwer degree** at any regular shared breakpoint `f.stop = g.start`
with matching sign (outer endpoints `f.start`, `g.stop` may be singular!). -/
theorem PiecewisePoly.brouwerDegree_concat (f g : PiecewisePoly) (meet : f.stop = g.start) (y : Rational)
    (nzF : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (nzG : ∀ p ∈ g.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (nzFG : ∀ p ∈ (f.concat g meet).pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (hiF : f.eval f.stop ≠ y)
    (sameMeet : sign (f.eval f.stop - y) = sign (g.eval g.start - y)) :
    (f.concat g meet).brouwerDegree y nzFG = f.brouwerDegree y nzF + g.brouwerDegree y nzG := by
  let rdFG := listDegreeReading (f.concat g meet).pieces (f.concat g meet).nonempty y nzFG
  let rdF := listDegreeReading f.pieces f.nonempty y nzF
  let rdG := listDegreeReading g.pieces g.nonempty y nzG
  have headConcat : (f.concat g meet).head = f.head := f.head_concat g meet
  have lastConcat : (f.concat g meet).last = g.last := f.last_concat g meet
  have hStartEq : rdFG.enter = rdF.enter := by
    rw [rdFG.enter_eq, rdF.enter_eq]
    unfold pieceStartInertia
    change negativeInertia (factorAt ((f.concat g meet).head.poly - DensePolynomial.constant y) _
      (f.concat g meet).head.start).rightSign =
      negativeInertia (factorAt (f.head.poly - DensePolynomial.constant y) _ f.head.start).rightSign
    generalize_proofs h1 h2
    have hEq : ∀ (p q : Piece) (hp : (p.poly - DensePolynomial.constant y).isZero = false)
        (hq : (q.poly - DensePolynomial.constant y).isZero = false), p = q →
        (factorAt (p.poly - DensePolynomial.constant y) hp p.start).rightSign =
        (factorAt (q.poly - DensePolynomial.constant y) hq q.start).rightSign := fun p q hp hq e => by
      subst e; exact ((factorAt _ hp p.start).signs_eq (factorAt _ hq p.start)).2
    exact congrArg negativeInertia (hEq _ _ h1 h2 headConcat)
  have hStopEq : rdFG.leave = rdG.leave := by
    rw [rdFG.leave_eq, rdG.leave_eq]
    unfold pieceStopInertia
    change negativeInertia (factorAt ((f.concat g meet).last.poly - DensePolynomial.constant y) _
      (f.concat g meet).last.stop).leftSign =
      negativeInertia (factorAt (g.last.poly - DensePolynomial.constant y) _ g.last.stop).leftSign
    generalize_proofs h1 h2
    have hEq : ∀ (p q : Piece) (hp : (p.poly - DensePolynomial.constant y).isZero = false)
        (hq : (q.poly - DensePolynomial.constant y).isZero = false), p = q →
        (factorAt (p.poly - DensePolynomial.constant y) hp p.stop).leftSign =
        (factorAt (q.poly - DensePolynomial.constant y) hq q.stop).leftSign := fun p q hp hq e => by
      subst e; exact ((factorAt _ hp p.stop).signs_eq (factorAt _ hq p.stop)).1
    exact congrArg negativeInertia (hEq _ _ h1 h2 lastConcat)
  have hMidEq : rdF.leave = rdG.enter := by
    rw [rdF.leave_eq, rdG.enter_eq]
    unfold pieceStopInertia pieceStartInertia
    have hRegF : ((lastPiece f.pieces f.nonempty).poly - DensePolynomial.constant y).eval
        (lastPiece f.pieces f.nonempty).stop ≠ 0 :=
      eval_sub_const_ne_zero (by change f.last.eval f.stop ≠ y; rwa [← f.eval_stop])
    have hRegG : ((firstPiece g.pieces g.nonempty).poly - DensePolynomial.constant y).eval
        (firstPiece g.pieces g.nonempty).start ≠ 0 :=
      eval_sub_const_ne_zero (by
        change g.head.eval g.start ≠ y
        rw [← g.eval_start]
        exact ne_of_sign_eq_ne hiF sameMeet)
    rw [((factorAt _ _ _).signs_of_regular hRegF).1, ((factorAt _ _ _).signs_of_regular hRegG).2,
      DensePolynomial.eval_sub, DensePolynomial.eval_constant,
      DensePolynomial.eval_sub, DensePolynomial.eval_constant]
    change negativeInertia (sign (f.last.eval f.stop - y)) = negativeInertia (sign (g.head.eval g.start - y))
    rw [← f.eval_stop, ← g.eval_start, sameMeet]
  change rdFG.total = rdF.total + rdG.total
  rw [rdFG.telescopes, rdF.telescopes, rdG.telescopes, hStartEq, hStopEq, hMidEq]
  omega0

/-- A piece with nonzero interior degree contains an isolating root cut of `p - y`. -/
private theorem exists_cut_of_interiorTotal_ne_zero (p : Piece) (y : Rational)
    (nz : (p.poly - DensePolynomial.constant y).isZero = false)
    (hNe : (fullAlgebraicInventory (p.poly - DensePolynomial.constant y) nz p.cell).interiorTotal ≠ 0) :
    ∃ c : SingletonCut, c.cell.interval.Refines p.cell.interval ∧
      c.Vanishes (p.poly - DensePolynomial.constant y) := by
  let inv := fullAlgebraicInventory (p.poly - DensePolynomial.constant y) nz p.cell
  cases hEv : inv.interior.events with
  | nil =>
    exact (hNe (inv.even_orders_zero_flow (fun _ m => by rw [hEv] at m; cases m)).1).elim
  | cons e _ =>
    have em : e ∈ inv.interior.events := hEv ▸ .head _
    have hFits := inv.interior.refines e em
    refine ⟨e.toCut, hFits, fun r => ?_⟩
    have hGtStart : r.order.Lt (r.embedding.ringMap.toFun p.start) r.point :=
      r.order.lt_of_le_of_lt
        (r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr hFits.1))
        r.above
    have hLtStop : r.order.Lt r.point (r.embedding.ringMap.toFun p.stop) :=
      r.order.lt_of_lt_of_le r.below
        (r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr hFits.2))
    have hAway : ∀ s ∈ [p.start, p.stop], r.point ≠ r.embedding.ringMap.toFun s := by
      intro s ms
      rcases mem_cons.mp ms with rfl | ms'
      · exact fun eq => r.order.pos_ne_zero hGtStart
          ((congrArg (· - r.embedding.ringMap.toFun p.start) eq).trans (sub_self _))
      · exact (mem_singleton.mp ms') ▸ fun eq => r.order.pos_ne_zero hLtStop
          ((congrArg (r.embedding.ringMap.toFun p.stop - ·) eq).trans (sub_self _))
    exact (inv.boundary.removed.eval_zero_iff r.embedding.ringMap r.point hAway).mp r.is_root

/-- **Constructive algebraic 1D Intermediate Value Theorem:**
if a continuous piecewise polynomial has `brouwerDegree f y ≠ 0`, then either an interior algebraic root
cut exists on one of its pieces or `y` is attained at a rational breakpoint. -/
theorem PiecewisePoly.exists_root_of_brouwerDegree_ne_zero (f : PiecewisePoly) (y : Rational)
    (cont : f.Continuous)
    (nz : ∀ p ∈ f.pieces, (p.poly - DensePolynomial.constant y).isZero = false)
    (hDeg : f.brouwerDegree y nz ≠ 0) :
    (∃ p ∈ f.pieces, ∃ c : SingletonCut, c.cell.interval.Refines p.cell.interval ∧
      c.Vanishes (p.poly - DensePolynomial.constant y)) ∨
    (∃ p ∈ f.pieces, p.eval p.start = y ∨ p.eval p.stop = y) := by
  have decideJoin : ∀ ps : List Piece,
      (∃ p ∈ ps, p.eval p.start = y ∨ p.eval p.stop = y) ∨
      (∀ p ∈ ps, p.eval p.start ≠ y ∧ p.eval p.stop ≠ y) := by
    intro ps
    induction ps with
    | nil => exact .inr (fun _ m => nomatch m)
    | cons p rest ih =>
      match decEq (p.eval p.start) y with
      | isTrue h1 => exact .inl ⟨p, .head _, .inl h1⟩
      | isFalse h1 =>
        match decEq (p.eval p.stop) y with
        | isTrue h2 => exact .inl ⟨p, .head _, .inr h2⟩
        | isFalse h2 =>
          rcases ih with ⟨q, mq, hq⟩ | hRest
          · exact .inl ⟨q, .tail _ mq, hq⟩
          · refine .inr fun q mq => ?_
            rcases mem_cons.mp mq with rfl | mt
            · exact ⟨h1, h2⟩
            · exact hRest q mt
  rcases decideJoin f.pieces with hJoin | regAll
  · exact .inr hJoin
  · left
    have pieceFind : ∀ (ps : List Piece) (hne : ps ≠ []),
        ChainContinuous ps →
        (nzP : ∀ p ∈ ps, (p.poly - DensePolynomial.constant y).isZero = false) →
        (∀ p ∈ ps, p.eval p.start ≠ y ∧ p.eval p.stop ≠ y) →
        (listDegreeReading ps hne y nzP).total ≠ 0 →
        ∃ p ∈ ps, ∃ c : SingletonCut, c.cell.interval.Refines p.cell.interval ∧
          c.Vanishes (p.poly - DensePolynomial.constant y) := by
      intro ps
      induction ps with
      | nil => intro hne; exact (hne rfl).elim
      | cons p rest ih =>
        intro _ hC nzP hReg hTot
        cases rest with
        | nil =>
          obtain ⟨c, fits, van⟩ := exists_cut_of_interiorTotal_ne_zero p y (nzP p (.head _)) hTot
          exact ⟨p, .head _, c, fits, van⟩
        | cons q qt =>
          let nzHead := nzP p (.head _)
          let nzTail : ∀ a ∈ q :: qt, (a.poly - DensePolynomial.constant y).isZero = false :=
            fun a m => nzP a (.tail _ m)
          let rdH := singleDegreeReading p y nzHead
          let rdT := listDegreeReading (q :: qt) (List.cons_ne_nil _ _) y nzTail
          have hJoinZero : rdH.leave - rdT.enter = 0 := by
            rw [rdH.leave_eq, rdT.enter_eq]
            unfold pieceStopInertia pieceStartInertia firstPiece
            have hRegP := eval_sub_const_ne_zero (hReg p (.head _)).2
            have hRegQ := eval_sub_const_ne_zero (hReg q (.tail _ (.head _))).1
            rw [((factorAt _ nzHead p.stop).signs_of_regular hRegP).1,
              ((factorAt _ (nzTail q (.head _)) q.start).signs_of_regular hRegQ).2,
              DensePolynomial.eval_sub, DensePolynomial.eval_constant,
              DensePolynomial.eval_sub, DensePolynomial.eval_constant, hC.1]
            omega0
          have hSumNe : rdH.total + rdT.total ≠ 0 := by
            change rdH.total + (rdH.leave - rdT.enter) + rdT.total ≠ 0 at hTot
            omega0
          match decEq rdH.total 0 with
          | isFalse hHeadNe =>
            obtain ⟨c, fits, van⟩ := exists_cut_of_interiorTotal_ne_zero p y nzHead hHeadNe
            exact ⟨p, .head _, c, fits, van⟩
          | isTrue hHeadZ =>
            have hTailNe : rdT.total ≠ 0 := by omega0
            obtain ⟨a, ma, c, fits, van⟩ := ih (List.cons_ne_nil _ _) hC.2 nzTail
              (fun a m => hReg a (.tail _ m)) hTailNe
            exact ⟨a, .tail _ ma, c, fits, van⟩
    exact pieceFind f.pieces f.nonempty cont nz regAll hDeg

/-- **Classic algebraic 1D Intermediate Value Theorem (no non-constancy hypothesis):**
if a continuous piecewise polynomial takes strictly opposite signs relative to `y` at its endpoints,
then either an interior algebraic root cut exists on some piece or `y` is attained at a breakpoint
(including the case where a piece is identically equal to `y`). -/
theorem PiecewisePoly.exists_root_of_opposite_endpoints (f : PiecewisePoly) (y : Rational)
    (cont : f.Continuous)
    (hOpp : (f.eval f.start < y ∧ y < f.eval f.stop) ∨ (f.eval f.stop < y ∧ y < f.eval f.start)) :
    (∃ p ∈ f.pieces, ∃ c : SingletonCut, c.cell.interval.Refines p.cell.interval ∧
      c.Vanishes (p.poly - DensePolynomial.constant y)) ∨
    (∃ p ∈ f.pieces, p.eval p.start = y ∨ p.eval p.stop = y) := by
  have scanNz : ∀ ps : List Piece,
      (∃ p ∈ ps, (p.poly - DensePolynomial.constant y).isZero = true) ∨
      (∀ p ∈ ps, (p.poly - DensePolynomial.constant y).isZero = false) := by
    intro ps
    induction ps with
    | nil => exact .inr fun _ m => nomatch m
    | cons p rest ih =>
      cases hz : (p.poly - DensePolynomial.constant y).isZero with
      | true => exact .inl ⟨p, .head _, hz⟩
      | false =>
        rcases ih with ⟨q, mq, hq⟩ | hRest
        · exact .inl ⟨q, .tail _ mq, hq⟩
        · exact .inr fun q mq => match mem_cons.mp mq with | .inl e => e ▸ hz | .inr mt => hRest q mt
  rcases scanNz f.pieces with ⟨p, mp, hZero⟩ | hAllNz
  · right
    refine ⟨p, mp, .inl ?_⟩
    have hEval : (p.poly - DensePolynomial.constant y).eval p.start = 0 := by
      rw [← DensePolynomial.eval_normalize, DensePolynomial.normalize_eq_zero_of_isZero hZero,
        DensePolynomial.eval_zero]
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant] at hEval
    exact Purelib.Algebra.Group.eq_of_sub_eq_zero hEval
  · have hLo : f.eval f.start ≠ y := by rcases hOpp with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1.ne; exact h2.ne'
    have hHi : f.eval f.stop ≠ y := by rcases hOpp with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2.ne'; exact h1.ne
    have hDegNe : f.brouwerDegree y hAllNz ≠ 0 := by
      intro h0
      have hTwo := f.two_mul_brouwerDegree y hAllNz hLo hHi
      rw [h0, Int.mul_zero] at hTwo
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [sign_of_pos (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_pos_direct h2),
          sign_of_neg (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_neg_direct h1)] at hTwo
        cases hTwo
      · rw [sign_of_neg (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_neg_direct h1),
          sign_of_pos (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_pos_direct h2)] at hTwo
        cases hTwo
    exact f.exists_root_of_brouwerDegree_ne_zero y cont hAllNz hDegNe

/-! ## 2. Algebraic planar ray-crossing winding for piecewise-polynomial curves -/

set_option genInjectivity false in
/-- A planar rational polynomial curve segment `t ↦ (xPoly(t), yPoly(t))` on `[start, stop]`. -/
structure PlanarPiece where
  /-- Left parameter endpoint. -/
  start : Rational
  /-- Right parameter endpoint. -/
  stop : Rational
  /-- Proper parameter domain. -/
  ordered : start < stop
  /-- Horizontal coordinate polynomial `x(t)`. -/
  xPoly : CoordinatePolynomial
  /-- Vertical coordinate polynomial `y(t)`. -/
  yPoly : CoordinatePolynomial

constructive_injectivity PlanarPiece

namespace PlanarPiece

/-- Parameter cell `[p.start, p.stop]`. -/
@[expose] def cell (p : PlanarPiece) : Interval.Proper.Cell :=
  ⟨⟨p.start, p.stop, p.ordered.le⟩, p.ordered⟩

/-- Shift a planar piece so `(x₀, y₀)` moves to the origin. -/
@[expose] def shiftOrigin (p : PlanarPiece) (x₀ y₀ : Rational) : PlanarPiece :=
  ⟨p.start, p.stop, p.ordered, p.xPoly - DensePolynomial.constant x₀, p.yPoly - DensePolynomial.constant y₀⟩

/-- Signed upward crossings of the positive horizontal ray `{(x, y₀) : x > x₀}` on the open interior
of a single planar piece whose shifted vertical coordinate is not identically zero. -/
def interiorRayCrossings (p : PlanarPiece) (x₀ y₀ : Rational)
    (nzY : (p.yPoly - DensePolynomial.constant y₀).isZero = false) : Int :=
  let dx := p.xPoly - DensePolynomial.constant x₀
  let dy := p.yPoly - DensePolynomial.constant y₀
  let inv := fullAlgebraicInventory dy nzY p.cell
  (inv.interior.events.map fun e => if e.toCut.evalSign dx = .positive then inv.eventJump e else 0).sum

/-- If no interior root of `y(t) - y₀` lies on the open positive ray `x > x₀`, then the piece
contributes zero interior ray crossings. -/
theorem interiorRayCrossings_zero_of_clear (p : PlanarPiece) (x₀ y₀ : Rational)
    (nzY : (p.yPoly - DensePolynomial.constant y₀).isZero = false)
    (clearRay : ∀ e ∈ (fullAlgebraicInventory (p.yPoly - DensePolynomial.constant y₀) nzY p.cell).interior.events,
      e.toCut.evalSign (p.xPoly - DensePolynomial.constant x₀) ≠ .positive) :
    p.interiorRayCrossings x₀ y₀ nzY = 0 := by
  unfold interiorRayCrossings
  dsimp only
  let inv := fullAlgebraicInventory (p.yPoly - DensePolynomial.constant y₀) nzY p.cell
  let dx := p.xPoly - DensePolynomial.constant x₀
  suffices go : ∀ (es : List (AlgebraicEvent inv.boundary.residual)),
      (∀ e ∈ es, e.toCut.evalSign dx ≠ .positive) →
      (es.map fun e => if e.toCut.evalSign dx = .positive then inv.eventJump e else 0).sum = 0 from
    go inv.interior.events clearRay
  intro es
  induction es with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro h
    rw [List.map_cons, List.sum_cons, ite_eq_right (h e (.head _)), Int.zero_add]
    exact ih fun e' m => h e' (.tail _ m)

/-- If `y(t) - y₀` has no roots in `(p.start, p.stop)`, the piece contributes zero interior ray crossings. -/
theorem interiorRayCrossings_zero_of_no_y_roots (p : PlanarPiece) (x₀ y₀ : Rational)
    (nzY : (p.yPoly - DensePolynomial.constant y₀).isZero = false)
    (noRoots : (fullAlgebraicInventory (p.yPoly - DensePolynomial.constant y₀) nzY p.cell).interior.events = []) :
    p.interiorRayCrossings x₀ y₀ nzY = 0 :=
  p.interiorRayCrossings_zero_of_clear x₀ y₀ nzY (fun _ m => by rw [noRoots] at m; cases m)

/-- Translation invariance of `interiorRayCrossings`: shifting `(x₀, y₀)` to `(0, 0)` gives the same count. -/
theorem interiorRayCrossings_shiftOrigin (p : PlanarPiece) (x₀ y₀ : Rational)
    (nzY : (p.yPoly - DensePolynomial.constant y₀).isZero = false)
    (nzY0 : ((p.shiftOrigin x₀ y₀).yPoly - DensePolynomial.constant 0).isZero = false) :
    p.interiorRayCrossings x₀ y₀ nzY = (p.shiftOrigin x₀ y₀).interiorRayCrossings 0 0 nzY0 := by
  have subZero (q : CoordinatePolynomial) : q - DensePolynomial.constant (0 : Rational) = q.normalize := by
    have hNeg0 : -(DensePolynomial.constant (0 : Rational)) = (0 : CoordinatePolynomial) := by
      apply DensePolynomial.ext
      decide +kernel
    change q + -(DensePolynomial.constant (0 : Rational)) = _
    rw [hNeg0, DensePolynomial.add_zero_normalize]
  have sameY : (p.shiftOrigin x₀ y₀).yPoly - DensePolynomial.constant 0 = p.yPoly - DensePolynomial.constant y₀ := by
    dsimp only [shiftOrigin]
    rw [subZero, DensePolynomial.normalize_sub]
  have sameX : (p.shiftOrigin x₀ y₀).xPoly - DensePolynomial.constant 0 = p.xPoly - DensePolynomial.constant x₀ := by
    dsimp only [shiftOrigin]
    rw [subZero, DensePolynomial.normalize_sub]
  have go : ∀ (dx1 dx2 dy1 dy2 : CoordinatePolynomial) (hdx : dx1 = dx2) (hdy : dy1 = dy2)
      (nz1 : dy1.isZero = false) (nz2 : dy2.isZero = false),
      let inv1 := fullAlgebraicInventory dy1 nz1 p.cell
      let inv2 := fullAlgebraicInventory dy2 nz2 p.cell
      (inv1.interior.events.map fun e => if e.toCut.evalSign dx1 = .positive then inv1.eventJump e else 0).sum =
      (inv2.interior.events.map fun e => if e.toCut.evalSign dx2 = .positive then inv2.eventJump e else 0).sum := by
    intro dx1 dx2 dy1 dy2 hdx hdy nz1 nz2
    subst hdx; subst hdy
    rfl
  exact go _ _ _ _ sameX.symm sameY.symm nzY nzY0

end PlanarPiece

/-- Signed ray-crossing jump across a seam from piece `p` (leaving at `p.stop`) to piece `q`
(entering at `q.start`) when `p(p.stop)` lies on the positive horizontal ray `y = y₀, x > x₀`. -/
private def planarRayJoinJump (p q : PlanarPiece) (x₀ y₀ : Rational)
    (nzP : (p.yPoly - DensePolynomial.constant y₀).isZero = false)
    (nzQ : (q.yPoly - DensePolynomial.constant y₀).isZero = false) : Int :=
  if p.yPoly.eval p.stop = y₀ ∧ x₀ < p.xPoly.eval p.stop then
    negativeInertia (factorAt (p.yPoly - DensePolynomial.constant y₀) nzP p.stop).leftSign -
      negativeInertia (factorAt (q.yPoly - DensePolynomial.constant y₀) nzQ q.start).rightSign
  else 0

/-- Signed ray-crossing winding number around `(x₀, y₀)` of a finite chain of planar polynomial pieces,
counting interior crossings of `{(x, y₀) : x > x₀}` plus breakpoint ray crossings at every interior join. -/
def rayCrossingWinding (pieces : List PlanarPiece) (x₀ y₀ : Rational)
    (nzY : ∀ p ∈ pieces, (p.yPoly - DensePolynomial.constant y₀).isZero = false) : Int :=
  match pieces with
  | [] => 0
  | [p] => p.interiorRayCrossings x₀ y₀ (nzY p (.head _))
  | p :: q :: rest =>
    let nzP := nzY p (.head _)
    let nzQ := nzY q (.tail _ (.head _))
    p.interiorRayCrossings x₀ y₀ nzP + planarRayJoinJump p q x₀ y₀ nzP nzQ +
      rayCrossingWinding (q :: rest) x₀ y₀ (fun a m => nzY a (.tail _ m))

/-- For a closed piecewise-polynomial loop where every `y - y₀` is nonzero, include the closing seam
crossing from `last` (at `last.stop`) into `first` (at `first.start`). -/
def closedRayCrossingWinding (pieces : List PlanarPiece) (hne : pieces ≠ []) (x₀ y₀ : Rational)
    (nzY : ∀ p ∈ pieces, (p.yPoly - DensePolynomial.constant y₀).isZero = false) : Int :=
  let first := pieces.head hne
  let last := pieces.getLast hne
  rayCrossingWinding pieces x₀ y₀ nzY +
    planarRayJoinJump last first x₀ y₀ (nzY last (List.getLast_mem hne)) (nzY first (List.head_mem hne))

/-- A curve disjoint from the open positive ray `{(x, y₀) : x > x₀}` (no interior `y = y₀` root
with `x > x₀`, and no breakpoint with `y = y₀, x > x₀`) has zero ray-crossing winding. -/
theorem rayCrossingWinding_zero_of_clear (pieces : List PlanarPiece) (x₀ y₀ : Rational)
    (nzY : ∀ p ∈ pieces, (p.yPoly - DensePolynomial.constant y₀).isZero = false)
    (clearInt : ∀ p (m : p ∈ pieces),
      ∀ e ∈ (fullAlgebraicInventory (p.yPoly - DensePolynomial.constant y₀) (nzY p m) p.cell).interior.events,
        e.toCut.evalSign (p.xPoly - DensePolynomial.constant x₀) ≠ .positive)
    (noJoin : ∀ p ∈ pieces, ¬ (p.yPoly.eval p.stop = y₀ ∧ x₀ < p.xPoly.eval p.stop)) :
    rayCrossingWinding pieces x₀ y₀ nzY = 0 := by
  induction pieces with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil =>
      exact p.interiorRayCrossings_zero_of_clear x₀ y₀ (nzY p (.head _)) (clearInt p (.head _))
    | cons q qt =>
      unfold rayCrossingWinding planarRayJoinJump
      dsimp only
      rw [p.interiorRayCrossings_zero_of_clear x₀ y₀ (nzY p (.head _)) (clearInt p (.head _)),
        ite_eq_right (noJoin p (.head _)),
        ih (fun a m => nzY a (.tail _ m)) (fun a m => clearInt a (.tail _ m)) (fun a m => noJoin a (.tail _ m))]
      rfl

/-- A closed loop disjoint from the open positive ray `{(x, y₀) : x > x₀}` has zero closed
ray-crossing winding. -/
theorem closedRayCrossingWinding_zero_of_clear (pieces : List PlanarPiece) (hne : pieces ≠ [])
    (x₀ y₀ : Rational)
    (nzY : ∀ p ∈ pieces, (p.yPoly - DensePolynomial.constant y₀).isZero = false)
    (clearInt : ∀ p (m : p ∈ pieces),
      ∀ e ∈ (fullAlgebraicInventory (p.yPoly - DensePolynomial.constant y₀) (nzY p m) p.cell).interior.events,
        e.toCut.evalSign (p.xPoly - DensePolynomial.constant x₀) ≠ .positive)
    (noJoin : ∀ p ∈ pieces, ¬ (p.yPoly.eval p.stop = y₀ ∧ x₀ < p.xPoly.eval p.stop)) :
    closedRayCrossingWinding pieces hne x₀ y₀ nzY = 0 := by
  unfold closedRayCrossingWinding planarRayJoinJump
  dsimp only
  rw [rayCrossingWinding_zero_of_clear pieces x₀ y₀ nzY clearInt noJoin,
    ite_eq_right (noJoin _ (List.getLast_mem hne))]
  rfl

end Purelib.Polynomial.Piecewise

end
