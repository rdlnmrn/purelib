module

public import Purelib.Data.Rat.Interval.Proper
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.RealRadical
import Purelib.Algebra.Galois.SolvableSeries
import Purelib.Polynomial.Dense.Rational.Derivative.Degree
import Purelib.Polynomial.Ascending.Rational.Antiderivative
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Piecewise-polynomial 1D chains with exact formal derivatives and antiderivatives. -/

public section

namespace Purelib.Polynomial.Piecewise

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Ascending.Rational.Antiderivative (antiderivative derivative_antiderivative)
open Purelib.Polynomial.Ascending.Rational.Dense (toDense fromDense fromDense_eval)

/-- Every ring homomorphism from `ℚ` into an `OrderedExplicitField` automatically preserves
strict positivity. -/
theorem orderedField_map_rat_pos {L : Type*} [Purelib.Algebra.Field.ExplicitField L]
    (ord : OrderedExplicitField L) (φ : RingMap Rational L) {c : Rational} (hc : 0 < c) :
    ord.Pos (φ.toFun c) := by
  have h1 : (0 : Int) * (c.den : Int) ≤ c.num * 1 := hc.1
  have h2 : ¬ c.num * 1 ≤ (0 : Int) * (c.den : Int) := hc.2
  cases hNum : c.num with
  | negSucc m =>
    rw [hNum, show (0 : Int) * (c.den : Int) = 0 by ring1, show Int.negSucc m * 1 = Int.negSucc m by ring1] at h1
    exact False.elim (by cases h1)
  | ofNat m =>
    cases m with
    | zero =>
      rw [hNum, show (0 : Int) * (c.den : Int) = 0 by ring1, show (Int.ofNat 0) * 1 = 0 by decide] at h2
      exact (h2 (Int.le_refl 0)).elim
    | succ p =>
      cases hDen : c.den with
      | zero => exact (Nat.not_lt_zero 0 (hDen ▸ c.den_pos)).elim
      | succ q =>
        have hMulRat : c * ((q + 1 : Nat) : Rational) = ((p + 1 : Nat) : Rational) := by
          apply Fraction.eq_of_equivalent
          have h1' := Fraction.mul_plain c ((q + 1 : Nat) : Rational)
          rw [Fraction.Cast.natCast_eq_fromInt (q + 1)] at h1' ⊢
          rw [Fraction.Cast.natCast_eq_fromInt (p + 1)]
          have h2' : Fraction.Equivalent
              (Fraction.plainMulRaw c.toRaw (Fraction.Cast.fromInt ((q + 1 : Nat) : Int)).toRaw)
              (Fraction.Cast.fromInt ((p + 1 : Nat) : Int)).toRaw := by
            dsimp only [Fraction.Equivalent, Fraction.plainMulRaw, Fraction.Rational.toRaw, Fraction.Cast.fromInt]
            rw [hNum, hDen, Nat.mul_one]
            change ((p + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) * 1 = ((p + 1 : Nat) : Int) * ((q + 1 : Nat) : Int)
            ring1
          exact Fraction.equivalent_trans h1' h2'
        have hMulL : φ.toFun c * ((q + 1 : Nat) : L) = ((p + 1 : Nat) : L) := by
          rw [← φ.map_natCast (q + 1), ← φ.map_mul, hMulRat, φ.map_natCast (p + 1)]
        exact ord.pos_of_pos_mul_right (ord.pos_natCast_succ q) (hMulL ▸ ord.pos_natCast_succ p)

/-- Formal zero-constant antiderivative of a dense rational polynomial. -/
def polyAntideriv (p : CoordinatePolynomial) : CoordinatePolynomial :=
  toDense (antiderivative 0 (fromDense p))

/-- The formal derivative of `polyAntideriv p` evaluates identically to `p` at every rational coordinate. -/
theorem eval_derivative_polyAntideriv (p : CoordinatePolynomial) (x : Rational) :
    (derivative (polyAntideriv p)).eval x = p.eval x := by
  unfold polyAntideriv
  rw [Purelib.Polynomial.Ascending.Rational.Dense.derivative_eval, derivative_antiderivative, fromDense_eval]

/-- The formal derivative of `polyAntideriv p` agrees with `p` in every commutative ring extension of `ℚ`. -/
theorem evalPolyRing_derivative_polyAntideriv {K : Type*} [CommRing K] (φ : RingMap Rational K)
    (p : CoordinatePolynomial) (x : K) :
    evalPolyRing φ (derivative (polyAntideriv p)) x = evalPolyRing φ p x :=
  evalPolyRing_eval_congr charZero_rational φ x (eval_derivative_polyAntideriv p)

/-- The formal antiderivative vanishes at zero. -/
theorem polyAntideriv_eval_zero (p : CoordinatePolynomial) : (polyAntideriv p).eval 0 = 0 := by
  unfold polyAntideriv
  rw [Purelib.Polynomial.Ascending.Rational.Dense.eval]
  change 0 + 0 * _ = 0
  ring1

/-- A rational polynomial whose formal derivative vanishes identically is constant. -/
private theorem eval_eq_eval_zero_of_deriv_zero {q : CoordinatePolynomial}
    (hDeriv : ∀ x : Rational, (derivative q).eval x = 0) (x : Rational) :
    q.eval x = q.eval 0 := by
  have hZero : (derivative q).isZero = true := charZero_isZero_of_eval_zero charZero_rational hDeriv
  rw [← DensePolynomial.eval_normalize q x, ← DensePolynomial.eval_normalize q 0]
  cases hc : q.normalize with
  | mk coeffs =>
    cases coeffs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        change (0 * x + a) = (0 * 0 + a)
        ring1
      | cons b tail =>
        exfalso
        have hNz : q.isZero = false := by
          change q.normalize.coeffs.isEmpty = false
          rw [hc]; rfl
        have hPos : 0 < q.natDegree := by
          have hCnt := DensePolynomial.natDegree_add_one_eq_degreeCount hNz
          change q.natDegree + 1 = q.normalize.coeffs.length at hCnt
          rw [hc] at hCnt
          change q.natDegree + 1 = tail.length + 1 + 1 at hCnt
          exact Nat.succ.inj hCnt ▸ Nat.zero_lt_succ tail.length
        have hDerivNz := Purelib.Polynomial.Dense.Rational.Derivative.Degree.derivative_isZero_false hNz hPos
        rw [hZero] at hDerivNz
        exact Bool.noConfusion hDerivNz

/-- Negating a polynomial negates its zero-constant formal antiderivative pointwise. -/
theorem polyAntideriv_eval_neg (p : CoordinatePolynomial) (x : Rational) :
    (polyAntideriv (-p)).eval x = -((polyAntideriv p).eval x) := by
  have hSum := eval_eq_eval_zero_of_deriv_zero (q := polyAntideriv (-p) + polyAntideriv p) (fun t => by
    rw [Purelib.Polynomial.Dense.Derivative.eval_derivative_add,
      eval_derivative_polyAntideriv, eval_derivative_polyAntideriv, DensePolynomial.eval_neg]
    ring1) x
  rw [DensePolynomial.eval_add, DensePolynomial.eval_add,
    polyAntideriv_eval_zero, polyAntideriv_eval_zero, add_zero] at hSum
  calc
    (polyAntideriv (-p)).eval x = ((polyAntideriv (-p)).eval x + (polyAntideriv p).eval x) -
        (polyAntideriv p).eval x := by ring1
    _ = 0 - (polyAntideriv p).eval x := by rw [hSum]
    _ = -((polyAntideriv p).eval x) := by ring1

set_option genInjectivity false in
/-- A single rational polynomial piece on a proper rational interval `[start, stop]`. -/
structure Piece where
  /-- Left rational endpoint. -/
  start : Rational
  /-- Right rational endpoint. -/
  stop : Rational
  /-- Proper ordering of the piece domain. -/
  ordered : start < stop
  /-- Defining polynomial on `[start, stop]`. -/
  poly : CoordinatePolynomial

constructive_injectivity Piece

namespace Piece

/-- The proper rational cell `[p.start, p.stop]`. -/
@[expose] def cell (p : Piece) : Interval.Proper.Cell :=
  ⟨⟨p.start, p.stop, p.ordered.le⟩, p.ordered⟩

/-- Evaluate a piece at a rational point. -/
@[expose] def eval (p : Piece) (x : Rational) : Rational := p.poly.eval x

/-- Evaluate a piece in any commutative ring extension of `ℚ`. -/
@[expose] def evalOver {K : Type*} [CommRing K] (φ : RingMap Rational K) (p : Piece) (x : K) : K :=
  evalPolyRing φ p.poly x

/-- Shift a piece vertically by a rational constant `c`: `p(x) - c`. -/
@[expose] def shift (p : Piece) (c : Rational) : Piece :=
  ⟨p.start, p.stop, p.ordered, p.poly - DensePolynomial.constant c⟩

/-- Negate a piece: `-p(x)`. -/
@[expose] def neg (p : Piece) : Piece :=
  ⟨p.start, p.stop, p.ordered, -p.poly⟩

/-- Scale a piece by a rational constant `c`: `c * p(x)`. -/
@[expose] def scale (c : Rational) (p : Piece) : Piece :=
  ⟨p.start, p.stop, p.ordered, DensePolynomial.scale c p.poly⟩

/-- Formal derivative piece on the same domain. -/
@[expose] def deriv (p : Piece) : Piece :=
  ⟨p.start, p.stop, p.ordered, derivative p.poly⟩

/-- Formal zero-constant antiderivative piece on the same domain. -/
@[expose] def antideriv (p : Piece) : Piece :=
  ⟨p.start, p.stop, p.ordered, polyAntideriv p.poly⟩

/-- Differentiating `p.antideriv` recovers `p.eval` at every rational point. -/
theorem eval_deriv_antideriv (p : Piece) (x : Rational) : p.antideriv.deriv.eval x = p.eval x :=
  eval_derivative_polyAntideriv p.poly x

/-- Evaluating a shifted piece subtracts the constant. -/
theorem eval_shift (p : Piece) (c x : Rational) : (p.shift c).eval x = p.eval x - c := by
  change (p.poly - DensePolynomial.constant c).eval x = p.poly.eval x - c
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant]

/-- Evaluating a negated piece negates its value. -/
theorem eval_neg (p : Piece) (x : Rational) : p.neg.eval x = -(p.eval x) :=
  DensePolynomial.eval_neg p.poly x

/-- Evaluating a scaled piece scales its value. -/
theorem eval_scale (c : Rational) (p : Piece) (x : Rational) : (p.scale c).eval x = c * p.eval x :=
  DensePolynomial.eval_scale c p.poly x

end Piece

/-- Adjacent pieces meet at matching rational join coordinates. -/
@[expose] def ChainJoined : List Piece → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.stop = b.start ∧ ChainJoined (b :: rest)

/-- Adjacent pieces also agree in polynomial value at every interior join. -/
@[expose] def ChainContinuous : List Piece → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.poly.eval a.stop = b.poly.eval b.start ∧ ChainContinuous (b :: rest)

/-- Last piece of a nonempty list of pieces. -/
@[expose] def lastPiece : (ps : List Piece) → ps ≠ [] → Piece
  | [], h => (h rfl).elim
  | [p], _ => p
  | _ :: q :: rest, _ => lastPiece (q :: rest) (List.cons_ne_nil _ _)

/-- First piece of a nonempty list of pieces. -/
@[expose] def firstPiece : (ps : List Piece) → ps ≠ [] → Piece
  | [], h => (h rfl).elim
  | p :: _, _ => p

/-- The first piece lies strictly before the stop of the last piece along any joined chain. -/
theorem start_lt_lastStop : ∀ (ps : List Piece) (hne : ps ≠ []), ChainJoined ps →
    (firstPiece ps hne).start < (lastPiece ps hne).stop
  | [], hne, _ => (hne rfl).elim
  | [p], _, _ => p.ordered
  | p :: q :: rest, _, ⟨hJoin, hRest⟩ =>
    (p.ordered.trans_eq hJoin).trans (start_lt_lastStop (q :: rest) (List.cons_ne_nil _ _) hRest)

/-- The last piece is a member of the list. -/
theorem lastPiece_mem : ∀ (ps : List Piece) (hne : ps ≠ []), lastPiece ps hne ∈ ps
  | [], hne => (hne rfl).elim
  | [_], _ => .head _
  | _ :: q :: rest, _ => .tail _ (lastPiece_mem (q :: rest) (List.cons_ne_nil _ _))

/-- The first piece is a member of the list. -/
theorem firstPiece_mem : ∀ (ps : List Piece) (hne : ps ≠ []), firstPiece ps hne ∈ ps
  | [], hne => (hne rfl).elim
  | _ :: _, _ => .head _

set_option genInjectivity false in
/-- A nonempty joined finite chain of rational polynomial pieces on `[start, stop]`. -/
structure PiecewisePoly where
  /-- Ordered polynomial pieces forming the chain. -/
  pieces : List Piece
  /-- At least one piece is present. -/
  nonempty : pieces ≠ []
  /-- Consecutive pieces meet at matching rational breakpoints. -/
  joined : ChainJoined pieces

constructive_injectivity PiecewisePoly

namespace PiecewisePoly

/-- Build a single-piece piecewise polynomial. -/
@[expose] def single (p : Piece) : PiecewisePoly :=
  ⟨[p], List.cons_ne_nil _ _, trivial⟩

/-- First piece of the chain. -/
@[expose] def head (f : PiecewisePoly) : Piece := firstPiece f.pieces f.nonempty

/-- Last piece of the chain. -/
@[expose] def last (f : PiecewisePoly) : Piece := lastPiece f.pieces f.nonempty

/-- Overall left rational endpoint. -/
@[expose] def start (f : PiecewisePoly) : Rational := f.head.start

/-- Overall right rational endpoint. -/
@[expose] def stop (f : PiecewisePoly) : Rational := f.last.stop

/-- The first piece belongs to `f.pieces`. -/
theorem head_mem (f : PiecewisePoly) : f.head ∈ f.pieces := firstPiece_mem f.pieces f.nonempty

/-- The last piece belongs to `f.pieces`. -/
theorem last_mem (f : PiecewisePoly) : f.last ∈ f.pieces := lastPiece_mem f.pieces f.nonempty

/-- The overall domain `[f.start, f.stop]` is proper. -/
theorem start_lt_stop (f : PiecewisePoly) : f.start < f.stop :=
  start_lt_lastStop f.pieces f.nonempty f.joined

/-- The overall domain as a proper rational cell. -/
def cell (f : PiecewisePoly) : Interval.Proper.Cell :=
  ⟨⟨f.start, f.stop, f.start_lt_stop.le⟩, f.start_lt_stop⟩

/-- Continuity predicate: consecutive pieces have matching polynomial values at every interior join. -/
@[expose] def Continuous (f : PiecewisePoly) : Prop := ChainContinuous f.pieces

private def evalList : (ps : List Piece) → ps ≠ [] → Rational → Rational
  | [], hne, _ => (hne rfl).elim
  | [p], _, x => p.eval x
  | p :: q :: rest, _, x =>
    if x ≤ p.stop then p.eval x else evalList (q :: rest) (List.cons_ne_nil _ _) x

/-- Evaluate a piecewise polynomial at a rational point, selecting the first piece containing `x`. -/
def eval (f : PiecewisePoly) (x : Rational) : Rational :=
  evalList f.pieces f.nonempty x

private theorem evalList_start : ∀ (ps : List Piece) (hne : ps ≠ []),
    evalList ps hne (firstPiece ps hne).start = (firstPiece ps hne).eval (firstPiece ps hne).start
  | [], hne => (hne rfl).elim
  | [_], _ => rfl
  | p :: _ :: _, _ => by
    change (if p.start ≤ p.stop then p.eval p.start else _) = p.eval p.start
    rw [ite_eq_left p.ordered.le]

/-- Evaluating at `f.start` reads the first piece. -/
theorem eval_start (f : PiecewisePoly) : f.eval f.start = f.head.eval f.start :=
  evalList_start f.pieces f.nonempty

private theorem evalList_stop : ∀ (ps : List Piece) (hne : ps ≠ []), ChainJoined ps →
    evalList ps hne (lastPiece ps hne).stop = (lastPiece ps hne).eval (lastPiece ps hne).stop
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => rfl
  | p :: q :: rest, _, ⟨hJoin, hRest⟩ => by
    have hGt : p.stop < (lastPiece (q :: rest) (List.cons_ne_nil _ _)).stop := by
      rw [hJoin]
      exact start_lt_lastStop (q :: rest) (List.cons_ne_nil _ _) hRest
    change (if (lastPiece (q :: rest) (List.cons_ne_nil _ _)).stop ≤ p.stop then _ else _) = _
    rw [ite_eq_right (not_le_of_gt hGt)]
    exact evalList_stop (q :: rest) (List.cons_ne_nil _ _) hRest

/-- Evaluating at `f.stop` reads the last piece. -/
theorem eval_stop (f : PiecewisePoly) : f.eval f.stop = f.last.eval f.stop :=
  evalList_stop f.pieces f.nonempty f.joined

private theorem map_domain_joined (g : Piece → Piece)
    (hStart : ∀ p, (g p).start = p.start) (hStop : ∀ p, (g p).stop = p.stop) :
    ∀ ps, ChainJoined ps → ChainJoined (ps.map g)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hJoin, hRest⟩ =>
    ⟨(hStop a).trans (hJoin.trans (hStart b).symm), map_domain_joined g hStart hStop (b :: rest) hRest⟩

private theorem map_nonempty (g : Piece → Piece) {ps : List Piece} (hne : ps ≠ []) : ps.map g ≠ [] := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons _ _ => exact List.cons_ne_nil _ _

/-- Transform every piece polynomial while keeping the breakpoints fixed. -/
def mapPoly (g : CoordinatePolynomial → CoordinatePolynomial) (f : PiecewisePoly) : PiecewisePoly :=
  let lift : Piece → Piece := fun p => ⟨p.start, p.stop, p.ordered, g p.poly⟩
  ⟨f.pieces.map lift, map_nonempty lift f.nonempty,
    map_domain_joined lift (fun _ => rfl) (fun _ => rfl) f.pieces f.joined⟩

/-- Vertical shift `f(x) - c`. -/
def shift (f : PiecewisePoly) (c : Rational) : PiecewisePoly :=
  f.mapPoly (· - DensePolynomial.constant c)

/-- Pointwise negation `-f(x)`. -/
def neg (f : PiecewisePoly) : PiecewisePoly :=
  f.mapPoly (-·)

/-- Rational scalar multiple `c * f(x)`. -/
def scale (c : Rational) (f : PiecewisePoly) : PiecewisePoly :=
  f.mapPoly (DensePolynomial.scale c)

/-- Piecewise formal derivative `f'`. -/
def deriv (f : PiecewisePoly) : PiecewisePoly :=
  f.mapPoly derivative

/-- Piecewise formal antiderivative (piecewise zero-constant primitives). -/
def antideriv (f : PiecewisePoly) : PiecewisePoly :=
  f.mapPoly polyAntideriv

private theorem concat_joined : ∀ (ps qs : List Piece) (hp : ps ≠ []) (hq : qs ≠ []),
    ChainJoined ps → ChainJoined qs → (lastPiece ps hp).stop = (firstPiece qs hq).start →
    ChainJoined (ps ++ qs)
  | [], _, hp, _, _, _, _ => (hp rfl).elim
  | [p], qs, _, hq, _, hqj, hMeet => by
    cases qs with
    | nil => exact (hq rfl).elim
    | cons q rest => exact ⟨hMeet, hqj⟩
  | p :: p' :: rest, qs, _, hq, ⟨hJoin, hRest⟩, hqj, hMeet =>
    ⟨hJoin, concat_joined (p' :: rest) qs (List.cons_ne_nil _ _) hq hRest hqj hMeet⟩

/-- Concatenate two piecewise polynomials whose outer endpoints meet (`f.stop = g.start`). -/
def concat (f g : PiecewisePoly) (meet : f.stop = g.start) : PiecewisePoly :=
  ⟨f.pieces ++ g.pieces, by
    cases h : f.pieces with
    | nil => exact (f.nonempty h).elim
    | cons _ _ => exact List.cons_ne_nil _ _,
    concat_joined f.pieces g.pieces f.nonempty g.nonempty f.joined g.joined meet⟩

/-- The pieces of a concatenation are the appended piece lists. -/
theorem concat_pieces (f g : PiecewisePoly) (meet : f.stop = g.start) :
    (f.concat g meet).pieces = f.pieces ++ g.pieces := by rfl

/-- The first piece of `f.concat g meet` is `f.head`. -/
theorem head_concat (f g : PiecewisePoly) (meet : f.stop = g.start) :
    (f.concat g meet).head = f.head := by
  rcases f with ⟨ps, hne, hj⟩
  cases ps with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

/-- The last piece of `f.concat g meet` is `g.last`. -/
theorem last_concat (f g : PiecewisePoly) (meet : f.stop = g.start) :
    (f.concat g meet).last = g.last := by
  have go : ∀ (ps qs : List Piece) (hp : ps ≠ []) (hq : qs ≠ []) (hpq : ps ++ qs ≠ []),
      lastPiece (ps ++ qs) hpq = lastPiece qs hq := by
    intro ps
    induction ps with
    | nil => intro _ hp; exact (hp rfl).elim
    | cons p rest ih =>
      intro qs _ hq hpq
      cases rest with
      | nil =>
        cases qs with
        | nil => exact (hq rfl).elim
        | cons _ _ => rfl
      | cons _ _ => exact ih qs (List.cons_ne_nil _ _) hq (List.cons_ne_nil _ _)
  exact go f.pieces g.pieces f.nonempty g.nonempty (f.concat g meet).nonempty

/-- Concatenation preserves continuity when the two chains meet continuously at their shared endpoint. -/
theorem concat_continuous {f g : PiecewisePoly} (meet : f.stop = g.start)
    (hf : f.Continuous) (hg : g.Continuous) (matchVal : f.last.eval f.stop = g.head.eval g.start) :
    (f.concat g meet).Continuous := by
  have go : ∀ (ps qs : List Piece) (hp : ps ≠ []) (hq : qs ≠ []),
      ChainContinuous ps → ChainContinuous qs →
      (lastPiece ps hp).poly.eval (lastPiece ps hp).stop =
        (firstPiece qs hq).poly.eval (firstPiece qs hq).start →
      ChainContinuous (ps ++ qs) := by
    intro ps
    induction ps with
    | nil => intro _ hp; exact (hp rfl).elim
    | cons p rest ih =>
      intro qs _ hq hc1 hc2 hVal
      cases rest with
      | nil =>
        cases qs with
        | nil => exact (hq rfl).elim
        | cons q qt => exact ⟨hVal, hc2⟩
      | cons p' rt =>
        exact ⟨hc1.1, ih qs (List.cons_ne_nil _ _) hq hc1.2 hc2 hVal⟩
  exact go f.pieces g.pieces f.nonempty g.nonempty hf hg matchVal

/-- Pointwise polynomial transforms that agree on equal rational values preserve `ChainContinuous`. -/
private theorem mapPoly_continuous (F : CoordinatePolynomial → CoordinatePolynomial)
    (compat : ∀ {p q : CoordinatePolynomial} {x y : Rational},
      p.eval x = q.eval y → (F p).eval x = (F q).eval y) :
    ∀ {ps : List Piece}, ChainContinuous ps →
      ChainContinuous (ps.map fun p : Piece => (⟨p.start, p.stop, p.ordered, F p.poly⟩ : Piece))
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hEq, hRest⟩ => ⟨compat hEq, mapPoly_continuous F compat hRest⟩

/-- Vertical shift preserves continuity. -/
theorem shift_continuous {f : PiecewisePoly} (hf : f.Continuous) (c : Rational) : (f.shift c).Continuous :=
  mapPoly_continuous (· - DensePolynomial.constant c) (fun h => by
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_sub,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant, h]) hf

/-- Negation preserves continuity. -/
theorem neg_continuous {f : PiecewisePoly} (hf : f.Continuous) : f.neg.Continuous :=
  mapPoly_continuous (-·) (fun h => by
    rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg, h]) hf

/-- Rational scaling preserves continuity. -/
theorem scale_continuous {f : PiecewisePoly} (hf : f.Continuous) (c : Rational) : (f.scale c).Continuous :=
  mapPoly_continuous (DensePolynomial.scale c) (fun h => by
    rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale, h]) hf

end PiecewisePoly

end Purelib.Polynomial.Piecewise

end
