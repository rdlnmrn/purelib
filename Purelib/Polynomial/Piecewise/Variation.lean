module

public import Purelib.Polynomial.Piecewise.Basic
import Purelib.Polynomial.Piecewise.Rolle
public import Purelib.Polynomial.Piecewise.Morse
import Purelib.LinearAlgebra.SpectralFlow.Scalar.BoundaryAlgebraic
public import Purelib.RootIsolation.Sturm.Cut.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! Exact total variation and exact L1 integral `∫ |f(t)| dt` for piecewise-polynomial functions. -/

public section

namespace Purelib.Polynomial.Piecewise

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Bounds.Abs (abs_of_nonnegative abs_of_nonpositive abs_neg_direct abs_add_le_direct)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.LinearAlgebra.SpectralFlow.Scalar
open Purelib.RootIsolation.Sturm.Cut (SingletonCut)

/-! ## 1. Rational partition variation and monotonicity telescoping -/

/-- Total variation of a rational polynomial along a finite list of rational sample points. -/
@[expose] def partitionVariation (p : CoordinatePolynomial) : List Rational → Rational
  | [] => 0
  | [_] => 0
  | a :: b :: rest => Fraction.abs (p.eval b - p.eval a) + partitionVariation p (b :: rest)

/-- Nonnegativity of rational partition variation. -/
theorem partitionVariation_nonneg (p : CoordinatePolynomial) : ∀ xs : List Rational, 0 ≤ partitionVariation p xs
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => by
    unfold partitionVariation
    have h := add_le_add_direct (abs_nonneg_direct (p.eval b - p.eval a)) (partitionVariation_nonneg p (b :: rest))
    rwa [add_zero] at h

/-- Negating a polynomial preserves its partition variation. -/
theorem partitionVariation_neg (p : CoordinatePolynomial) :
    ∀ xs : List Rational, partitionVariation (-p) xs = partitionVariation p xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold partitionVariation
    rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg,
      show -(p.eval b) - -(p.eval a) = -(p.eval b - p.eval a) by ring1,
      abs_neg_direct, partitionVariation_neg p (b :: rest)]

/-- Nondecreasing predicate for a list of rational knots. -/
@[expose] def Nondecreasing : List Rational → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ Nondecreasing (b :: rest)

/-- Last element of a nonempty rational list. -/
@[expose] def lastRat (a : Rational) : List Rational → Rational
  | [] => a
  | b :: rest => lastRat b rest

private theorem le_lastRat : ∀ (a : Rational) (rest : List Rational), Nondecreasing (a :: rest) → a ≤ lastRat a rest
  | _, [], _ => le_rfl
  | _, b :: rest, ⟨hab, hRest⟩ => hab.trans (le_lastRat b rest hRest)

/-- Unconditional lower bound: partition variation is always at least `|p(last) - p(first)|`. -/
theorem abs_sub_le_partitionVariation (p : CoordinatePolynomial) :
    ∀ (a : Rational) (rest : List Rational),
      Fraction.abs (p.eval (lastRat a rest) - p.eval a) ≤ partitionVariation p (a :: rest)
  | a, [] => by
    change Fraction.abs (p.eval a - p.eval a) ≤ 0
    rw [sub_self, abs_of_nonnegative le_rfl]
  | a, b :: rest => by
    change _ ≤ Fraction.abs (p.eval b - p.eval a) + partitionVariation p (b :: rest)
    have hTri := abs_add_le_direct (p.eval b - p.eval a) (p.eval (lastRat b rest) - p.eval b)
    rw [show (p.eval b - p.eval a) + (p.eval (lastRat b rest) - p.eval b) =
      p.eval (lastRat b rest) - p.eval a by ring1] at hTri
    exact hTri.trans (add_le_add_direct le_rfl (abs_sub_le_partitionVariation p b rest))

private theorem polyNonnegOn_deriv_neg {p : CoordinatePolynomial} {lo hi : Rational}
    (hAnti : PolyNonnegOn (-(derivative p)) lo hi) : PolyNonnegOn (derivative (-p)) lo hi :=
  fun d f o x hL hU => by
    have h := hAnti d f o x hL hU
    have eq := evalPolyRing_eval_congr charZero_rational (AlgElem.scalarRingMap f.toFinAlgebra)
      (p := derivative (-p)) (q := -(derivative p)) x (fun t => by
        rw [Purelib.Polynomial.Dense.Derivative.eval_derivative_neg, DensePolynomial.eval_neg])
    rwa [eq]

/-- On an interval where `p'` is nonnegative, every nondecreasing partition in `[lo, hi]` telescopes
to `p(last) - p(first)`. -/
theorem partitionVariation_eq_of_deriv_nonneg {p : CoordinatePolynomial} {lo hi : Rational}
    (hMono : PolyNonnegOn (derivative p) lo hi) :
    ∀ (a : Rational) (rest : List Rational),
      lo ≤ a → lastRat a rest ≤ hi → Nondecreasing (a :: rest) →
      partitionVariation p (a :: rest) = p.eval (lastRat a rest) - p.eval a
  | a, [], _, _, _ => by
    change (0 : Rational) = p.eval a - p.eval a
    ring1
  | a, b :: rest, hLoA, hLastHi, ⟨hab, hRest⟩ => by
    have hBHi : b ≤ hi := (le_lastRat b rest hRest).trans hLastHi
    have hLe : p.eval a ≤ p.eval b := rational_le_of_deriv_nonneg
      (fun d f o ξ hL hU => hMono d f o ξ (o.le_of_lt hL) (o.le_of_lt hU)) hLoA hab hBHi
    have ih := partitionVariation_eq_of_deriv_nonneg hMono b rest (hLoA.trans hab) hLastHi hRest
    change Fraction.abs (p.eval b - p.eval a) + partitionVariation p (b :: rest) = _
    rw [abs_of_nonnegative (sub_nonneg_direct hLe), ih]
    change (p.eval b - p.eval a) + (p.eval (lastRat b rest) - p.eval b) = p.eval (lastRat b rest) - p.eval a
    ring1

/-- On an interval where `p'` is nonpositive, every nondecreasing partition in `[lo, hi]` telescopes
to `p(first) - p(last)`. -/
theorem partitionVariation_eq_of_deriv_nonpos {p : CoordinatePolynomial} {lo hi : Rational}
    (hAnti : PolyNonnegOn (-(derivative p)) lo hi) (a : Rational) (rest : List Rational)
    (hLoA : lo ≤ a) (hLastHi : lastRat a rest ≤ hi) (hOrd : Nondecreasing (a :: rest)) :
    partitionVariation p (a :: rest) = p.eval a - p.eval (lastRat a rest) := by
  rw [← partitionVariation_neg p,
    partitionVariation_eq_of_deriv_nonneg (polyNonnegOn_deriv_neg hAnti) a rest hLoA hLastHi hOrd,
    DensePolynomial.eval_neg, DensePolynomial.eval_neg]
  ring1

/-- On any monotone interval (`p' ≥ 0` or `p' ≤ 0`), every nondecreasing partition in `[lo, hi]`
has variation at most `|p(hi) - p(lo)|`, with equality when the endpoints are included. -/
theorem partitionVariation_le_monotone {p : CoordinatePolynomial} {lo hi : Rational}
    (hMonotone : PolyNonnegOn (derivative p) lo hi ∨ PolyNonnegOn (-(derivative p)) lo hi)
    (a : Rational) (rest : List Rational)
    (hLoA : lo ≤ a) (hLastHi : lastRat a rest ≤ hi) (hOrd : Nondecreasing (a :: rest)) :
    partitionVariation p (a :: rest) ≤ Fraction.abs (p.eval hi - p.eval lo) := by
  have go : ∀ {q : CoordinatePolynomial}, PolyNonnegOn (derivative q) lo hi →
      partitionVariation q (a :: rest) ≤ Fraction.abs (q.eval hi - q.eval lo) := by
    intro q hInc
    have hLastGeA : a ≤ lastRat a rest := le_lastRat a rest hOrd
    rw [partitionVariation_eq_of_deriv_nonneg hInc a rest hLoA hLastHi hOrd]
    have h1 : q.eval lo ≤ q.eval a := rational_le_of_deriv_nonneg
      (fun d f o ξ hL hU => hInc d f o ξ (o.le_of_lt hL) (o.le_of_lt hU)) le_rfl hLoA (hLastGeA.trans hLastHi)
    have h2 : q.eval (lastRat a rest) ≤ q.eval hi := rational_le_of_deriv_nonneg
      (fun d f o ξ hL hU => hInc d f o ξ (o.le_of_lt hL) (o.le_of_lt hU)) (hLoA.trans hLastGeA) hLastHi le_rfl
    have hEnd : q.eval lo ≤ q.eval hi := rational_le_of_deriv_nonneg
      (fun d f o ξ hL hU => hInc d f o ξ (o.le_of_lt hL) (o.le_of_lt hU))
      le_rfl (hLoA.trans (hLastGeA.trans hLastHi)) le_rfl
    rw [abs_of_nonnegative (sub_nonneg_direct hEnd)]
    have hStep := add_le_add_direct h2 (neg_le_neg_direct h1)
    rwa [show q.eval (lastRat a rest) + -(q.eval a) = q.eval (lastRat a rest) - q.eval a by ring1,
         show q.eval hi + -(q.eval lo) = q.eval hi - q.eval lo by ring1] at hStep
  rcases hMonotone with hInc | hDec
  · exact go hInc
  · rw [← partitionVariation_neg p]
    have h := go (polyNonnegOn_deriv_neg hDec)
    rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg,
      show -(p.eval hi) - -(p.eval lo) = -(p.eval hi - p.eval lo) by ring1, abs_neg_direct] at h
    exact h

/-! ## 2. Turning cuts and certified rational / algebraic total variation -/

/-- Extract the interior sign-changing root cuts of `p` on a piece (odd-order roots where `p` flips sign). -/
def pieceSignChangeCuts (piece : Piece) (nz : piece.poly.isZero = false) : List SingletonCut :=
  let inv := fullAlgebraicInventory piece.poly nz piece.cell
  (inv.interior.events.filter fun e => decide (inv.eventJump e ≠ 0)).map AlgebraicEvent.toCut

/-- Extract the interior turning cuts (strict local minima and maxima, where `f'` changes sign)
of a nonconstant polynomial piece in increasing order. -/
def pieceTurningCuts (piece : Piece) (nz : (derivative piece.poly).isZero = false) : List SingletonCut :=
  pieceSignChangeCuts piece.deriv nz

/-- Refine a singleton cut to rational width strictly below `δ`, returning either an exact rational root
or a tightened subcell whose midpoint is within `δ` of the root. -/
def refineCutSample (c : SingletonCut) (δ : Rational) (hδ : 0 < δ) : Rational × Interval.Bounds :=
  match c.bisectTo hδ with
  | .exact r _ _ => (r, ⟨r, r, le_rfl⟩)
  | .cut sub _ _ _ => ((sub.cell.interval.lower + sub.cell.interval.upper) / 2, sub.cell.interval)

private def pieceSampledKnots (piece : Piece) (δ : Rational) (hδ : 0 < δ) : Option (List Rational) :=
  if hZero : piece.poly.isZero = true then
    none
  else
    have hNz : piece.poly.isZero = false := by
      cases hp : piece.poly.isZero with
      | false => rfl
      | true => exact (hZero hp).elim
    let mids := (pieceSignChangeCuts piece hNz).map fun c => (refineCutSample c δ hδ).1
    some (piece.start :: mids ++ [piece.stop])

/-- Sampled turning-point variation on a single polynomial piece at tolerance `δ > 0` for each turning cut.
When every turning cut is rational (detected by exact midpoint hits) or there are no interior turning cuts,
this computes the exact total variation. -/
def pieceTotalVariationSampled (piece : Piece) (δ : Rational) (hδ : 0 < δ) : Rational :=
  match pieceSampledKnots piece.deriv δ hδ with
  | none => 0
  | some knots => partitionVariation piece.poly knots

/-- Sampled total variation across a piecewise polynomial chain, including any jump discontinuities
`|p_i(stop) - p_{i+1}(start)|` at interior breakpoints. -/
def PiecewisePoly.totalVariationSampled (f : PiecewisePoly) (δ : Rational) (hδ : 0 < δ) : Rational :=
  let rec go : List Piece → Rational
    | [] => 0
    | [p] => pieceTotalVariationSampled p δ hδ
    | p :: q :: rest =>
      pieceTotalVariationSampled p δ hδ + Fraction.abs (q.eval q.start - p.eval p.stop) + go (q :: rest)
  go f.pieces

/-- On a piece with constant-sign derivative (`p' ≥ 0` or `p' ≤ 0`), the exact total variation is
`|p(stop) - p(start)|`. -/
theorem exact_totalVariation_monotone (piece : Piece)
    (hMonotone : PolyNonnegOn (derivative piece.poly) piece.start piece.stop ∨
      PolyNonnegOn (-(derivative piece.poly)) piece.start piece.stop) :
    partitionVariation piece.poly [piece.start, piece.stop] =
      Fraction.abs (piece.eval piece.stop - piece.eval piece.start) ∧
    ∀ (a : Rational) (rest : List Rational),
      piece.start ≤ a → lastRat a rest ≤ piece.stop → Nondecreasing (a :: rest) →
      partitionVariation piece.poly (a :: rest) ≤ Fraction.abs (piece.eval piece.stop - piece.eval piece.start) := by
  refine ⟨?_, fun a rest hLo hHi hOrd => partitionVariation_le_monotone hMonotone a rest hLo hHi hOrd⟩
  change Fraction.abs (piece.eval piece.stop - piece.eval piece.start) + 0 = _
  rw [add_zero]

/-! ## 3. Exact formal integral and exact `∫_a^b |f(t)| dt` via antiderivatives -/

/-- Exact signed definite integral `∫_a^b p(t) dt = F(b) - F(a)` via the formal antiderivative `F` with `F' = p`. -/
@[expose] def polyIntegral (p : CoordinatePolynomial) (a b : Rational) : Rational :=
  (polyAntideriv p).eval b - (polyAntideriv p).eval a

/-- Additivity of the exact polynomial integral across adjacent intervals. -/
theorem polyIntegral_add_adjacent (p : CoordinatePolynomial) (a c b : Rational) :
    polyIntegral p a c + polyIntegral p c b = polyIntegral p a b := by
  unfold polyIntegral
  ring1

/-- Negating the integrand negates the definite integral. -/
theorem polyIntegral_neg (p : CoordinatePolynomial) (a b : Rational) :
    polyIntegral (-p) a b = -(polyIntegral p a b) := by
  unfold polyIntegral
  rw [polyAntideriv_eval_neg, polyAntideriv_eval_neg]
  ring1

/-- **Monotonicity of the exact integral:** if `p ≥ 0` on `[a, b]` (`a ≤ b`), then `0 ≤ ∫_a^b p(t) dt`. -/
theorem polyIntegral_nonneg_of_nonneg {p : CoordinatePolynomial} {a b : Rational}
    (hab : a ≤ b) (hNn : PolyNonnegOn p a b) : 0 ≤ polyIntegral p a b := by
  have hLe : (polyAntideriv p).eval a ≤ (polyAntideriv p).eval b :=
    rational_le_of_deriv_nonneg (fun d f o ξ hL hU => by
      rw [evalPolyRing_derivative_polyAntideriv]
      exact hNn d f o ξ (o.le_of_lt hL) (o.le_of_lt hU)) le_rfl hab le_rfl
  exact sub_nonneg_direct hLe

/-- If `p ≤ 0` on `[a, b]` (`a ≤ b`), then `∫_a^b p(t) dt ≤ 0` and `∫_a^b (-p) = |∫_a^b p|`. -/
theorem polyIntegral_nonpos_of_nonpos {p : CoordinatePolynomial} {a b : Rational}
    (hab : a ≤ b) (hNp : PolyNonnegOn (-p) a b) :
    polyIntegral p a b ≤ 0 ∧ polyIntegral (-p) a b = Fraction.abs (polyIntegral p a b) := by
  have hNegNn : 0 ≤ polyIntegral (-p) a b := polyIntegral_nonneg_of_nonneg hab hNp
  rw [polyIntegral_neg] at hNegNn
  have hLe : polyIntegral p a b ≤ 0 := by
    have h := neg_le_neg_direct hNegNn
    rwa [neg_neg, neg_zero] at h
  exact ⟨hLe, (polyIntegral_neg p a b).trans (abs_of_nonpositive hLe).symm⟩

/-- Exact signed integral of a piecewise polynomial chain: sum of `polyIntegral` over all pieces. -/
def PiecewisePoly.integral (f : PiecewisePoly) : Rational :=
  (f.pieces.map fun p => polyIntegral p.poly p.start p.stop).sum

/-- Exact rational `∫ |p(t)| dt` along a certified sign-partition `a = r_0 ≤ r_1 ≤ ... ≤ r_k = b`
where `p` keeps constant sign on each subinterval `[r_i, r_{i+1}]`. -/
@[expose] def partitionL1Integral (p : CoordinatePolynomial) : List Rational → Rational
  | [] => 0
  | [_] => 0
  | a :: b :: rest => Fraction.abs (polyIntegral p a b) + partitionL1Integral p (b :: rest)

/-- `partitionL1Integral` is always nonnegative. -/
theorem partitionL1Integral_nonneg (p : CoordinatePolynomial) : ∀ xs : List Rational, 0 ≤ partitionL1Integral p xs
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => by
    unfold partitionL1Integral
    have h := add_le_add_direct (abs_nonneg_direct (polyIntegral p a b)) (partitionL1Integral_nonneg p (b :: rest))
    rwa [add_zero] at h

/-- Negating the integrand preserves `partitionL1Integral`. -/
theorem partitionL1Integral_neg (p : CoordinatePolynomial) :
    ∀ xs : List Rational, partitionL1Integral (-p) xs = partitionL1Integral p xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold partitionL1Integral
    rw [polyIntegral_neg, abs_neg_direct, partitionL1Integral_neg p (b :: rest)]

/-- Unconditional lower bound: `|∫_{a}^{last} p| ≤ partitionL1Integral p (a :: rest)`. -/
theorem abs_polyIntegral_le_partitionL1Integral (p : CoordinatePolynomial) :
    ∀ (a : Rational) (rest : List Rational),
      Fraction.abs (polyIntegral p a (lastRat a rest)) ≤ partitionL1Integral p (a :: rest)
  | a, [] => by
    change Fraction.abs ((polyAntideriv p).eval a - (polyAntideriv p).eval a) ≤ 0
    rw [sub_self, abs_of_nonnegative le_rfl]
  | a, b :: rest => by
    change _ ≤ Fraction.abs (polyIntegral p a b) + partitionL1Integral p (b :: rest)
    have hTri := abs_add_le_direct (polyIntegral p a b) (polyIntegral p b (lastRat b rest))
    rw [polyIntegral_add_adjacent] at hTri
    exact hTri.trans (add_le_add_direct le_rfl (abs_polyIntegral_le_partitionL1Integral p b rest))

private theorem polyNonnegOn_subinterval {p : CoordinatePolynomial} {lo hi u v : Rational}
    (hNn : PolyNonnegOn p lo hi) (hu : lo ≤ u) (hv : v ≤ hi) : PolyNonnegOn p u v :=
  fun d f o x hxL hxU => by
    let φ := AlgElem.scalarRingMap f.toFinAlgebra
    let emb : ArchimedeanOrderedField.OrderEmbedding
        ArchimedeanOrderedField.rationalArchimedeanOrderedField o :=
      ⟨φ, fun h => orderedField_map_rat_pos o.toOrderedExplicitField φ
        ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_pos_iff _).mp h)⟩
    exact hNn d f o x
      (o.le_trans (emb.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr hu)) hxL)
      (o.le_trans hxU (emb.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr hv)))

private theorem partitionL1Integral_eq_of_nonneg {p : CoordinatePolynomial} {lo hi : Rational}
    (hPos : PolyNonnegOn p lo hi) :
    ∀ (a : Rational) (rest : List Rational),
      lo ≤ a → lastRat a rest ≤ hi → Nondecreasing (a :: rest) →
      partitionL1Integral p (a :: rest) = Fraction.abs (polyIntegral p a (lastRat a rest))
  | a, [], _, _, _ => by
    change (0 : Rational) = Fraction.abs ((polyAntideriv p).eval a - (polyAntideriv p).eval a)
    rw [sub_self, abs_of_nonnegative le_rfl]
  | a, b :: rest, hLoA, hLastHi, ⟨hab, hRest⟩ => by
    have hBLeLast : b ≤ lastRat b rest := le_lastRat b rest hRest
    have hBHi : b ≤ hi := hBLeLast.trans hLastHi
    have ih := partitionL1Integral_eq_of_nonneg hPos b rest (hLoA.trans hab) hLastHi hRest
    change Fraction.abs (polyIntegral p a b) + partitionL1Integral p (b :: rest) =
      Fraction.abs (polyIntegral p a (lastRat b rest))
    rw [ih,
      abs_of_nonnegative (polyIntegral_nonneg_of_nonneg hab (polyNonnegOn_subinterval hPos hLoA hBHi)),
      abs_of_nonnegative (polyIntegral_nonneg_of_nonneg hBLeLast
        (polyNonnegOn_subinterval hPos (hLoA.trans hab) hLastHi)),
      abs_of_nonnegative (polyIntegral_nonneg_of_nonneg (hab.trans hBLeLast)
        (polyNonnegOn_subinterval hPos hLoA hLastHi)),
      polyIntegral_add_adjacent]

/-- On any interval where `p` has constant sign (`p ≥ 0` or `p ≤ 0`), `partitionL1Integral` is invariant
under arbitrary rational subdivision in `[lo, hi]` and equals `|∫_a^{last} p(t) dt|`. -/
theorem partitionL1Integral_eq_of_constant_sign {p : CoordinatePolynomial} {lo hi : Rational}
    (hSign : PolyNonnegOn p lo hi ∨ PolyNonnegOn (-p) lo hi)
    (a : Rational) (rest : List Rational)
    (hLoA : lo ≤ a) (hLastHi : lastRat a rest ≤ hi) (hOrd : Nondecreasing (a :: rest)) :
    partitionL1Integral p (a :: rest) = Fraction.abs (polyIntegral p a (lastRat a rest)) := by
  rcases hSign with hPos | hNeg
  · exact partitionL1Integral_eq_of_nonneg hPos a rest hLoA hLastHi hOrd
  · rw [← partitionL1Integral_neg p,
      partitionL1Integral_eq_of_nonneg hNeg a rest hLoA hLastHi hOrd,
      polyIntegral_neg, abs_neg_direct]

/-- Sampled `∫_a^b |p(t)| dt` on a polynomial piece by splitting at the refined sign-change root cuts of `p`.
When all sign-change roots are rational (or there are none), this returns the exact rational `L^1` integral. -/
def pieceL1IntegralSampled (piece : Piece) (δ : Rational) (hδ : 0 < δ) : Rational :=
  match pieceSampledKnots piece δ hδ with
  | none => 0
  | some knots => partitionL1Integral piece.poly knots

/-- Sampled `∫ |f(t)| dt` over a piecewise polynomial chain. -/
def PiecewisePoly.l1IntegralSampled (f : PiecewisePoly) (δ : Rational) (hδ : 0 < δ) : Rational :=
  (f.pieces.map fun p => pieceL1IntegralSampled p δ hδ).sum

end Purelib.Polynomial.Piecewise

end
