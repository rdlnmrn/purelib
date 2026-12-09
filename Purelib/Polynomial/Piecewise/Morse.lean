module

public import Purelib.Polynomial.Piecewise.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Scalar.BoundaryAlgebraic
public import Purelib.RootIsolation.Sturm.SignTable.Systems
import Purelib.Algebra.Galois.OrderedExtension.Taylor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact 1D polynomial nonnegativity, L-infinity bounds, Morse critical-point classification, and global extrema. -/

public section

namespace Purelib.Polynomial.Piecewise

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Data.List.Membership
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Roots
open FactorAt (negativeInertia)
open Purelib.LinearAlgebra.SpectralFlow.Scalar
open Purelib.RootIsolation.Sturm
open Cut (SingletonCut)

/-! ## 1. Exact nonnegativity and L-infinity bounds over all finite ordered extensions -/

/-- A rational polynomial is nonnegative at every point of `[a, b]` in every explicit finite ordered
field extension of `ℚ`. -/
@[expose] def PolyNonnegOn (p : CoordinatePolynomial) (a b : Rational) : Prop :=
  ∀ (dim : Nat) (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)),
    ∀ x, ord.Le (AlgElem.scalar a) x → ord.Le x (AlgElem.scalar b) →
      ord.Nonneg (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p x)

/-- Nonnegativity on `[a, b]` holds precisely when both endpoints are nonnegative and `-p` has no
strictly positive realization on `(a, b)`. -/
theorem polyNonnegOn_iff_endpoints_and_no_neg (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) :
    PolyNonnegOn p cell.interval.lower cell.interval.upper ↔
      0 ≤ p.eval cell.interval.lower ∧ 0 ≤ p.eval cell.interval.upper ∧ ¬ System [] [-p] cell := by
  let a := cell.interval.lower
  let b := cell.interval.upper
  let base := baseFieldExt Rational Purelib.Data.Rat.Fraction.Field.zero_ne_one.symm
  let φBase := AlgElem.scalarRingMap base.toFinAlgebra
  let embBase : ArchimedeanOrderedField.OrderEmbedding
      ArchimedeanOrderedField.rationalArchimedeanOrderedField baseRationalArchimedeanField :=
    ⟨φBase, fun h => baseRationalArchimedeanField_scalar_pos h⟩
  have baseLe (u v : Rational) : baseRationalArchimedeanField.Le (φBase.toFun u) (φBase.toFun v) ↔ u ≤ v :=
    (embBase.le_iff u v).trans (ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff u v)
  have baseNonneg (u : Rational) : baseRationalArchimedeanField.Nonneg (φBase.toFun u) ↔ 0 ≤ u := by
    have h := baseLe 0 u
    change baseRationalArchimedeanField.Nonneg (φBase.toFun u - φBase.toFun 0) ↔ 0 ≤ u at h
    rw [φBase.map_zero, show φBase.toFun u - 0 = φBase.toFun u by ring1] at h
    exact h
  constructor
  · intro hNn
    have hA : 0 ≤ p.eval a := by
      have ha := hNn 1 base baseRationalArchimedeanField (φBase.toFun a)
        ((baseLe a a).mpr le_rfl) ((baseLe a b).mpr cell.proper.le)
      rw [evalPolyRing_at_scalar φBase p a] at ha
      exact (baseNonneg _).mp ha
    have hB : 0 ≤ p.eval b := by
      have hb := hNn 1 base baseRationalArchimedeanField (φBase.toFun b)
        ((baseLe a b).mpr cell.proper.le) ((baseLe b b).mpr le_rfl)
      rw [evalPolyRing_at_scalar φBase p b] at hb
      exact (baseNonneg _).mp hb
    refine ⟨hA, hB, ?_⟩
    rintro ⟨r, _, hPos⟩
    have hNeg := hPos (-p) (.head _)
    have hNeg' : r.order.Pos (-(evalPolyRing (AlgElem.scalarRingMap r.field.toFinAlgebra) p r.point)) := by
      change r.order.Pos (evalPolyRing (AlgElem.scalarRingMap r.field.toFinAlgebra) (-p) r.point) at hNeg
      rwa [evalPolyRing_neg charZero_rational] at hNeg
    have hPt := hNn r.dim r.field r.order r.point
      (r.order.le_of_lt r.above) (r.order.le_of_lt r.below)
    rcases hPt with z | hp
    · rw [z, neg_zero] at hNeg'
      exact r.order.not_pos_zero hNeg'
    · have h0 := r.order.pos_add hp hNeg'
      rw [show evalPolyRing (AlgElem.scalarRingMap r.field.toFinAlgebra) p r.point +
          -(evalPolyRing (AlgElem.scalarRingMap r.field.toFinAlgebra) p r.point) = 0 by ring1] at h0
      exact r.order.not_pos_zero h0
  · rintro ⟨hA, hB, hNoNeg⟩ dim field ord x hLo hHi
    let φ := AlgElem.scalarRingMap field.toFinAlgebra
    have hPos : ∀ {c : Rational}, 0 < c → ord.Pos (AlgElem.scalar c) := fun hc =>
      orderedField_map_rat_pos ord.toOrderedExplicitField φ hc
    let emb : ArchimedeanOrderedField.OrderEmbedding
        ArchimedeanOrderedField.rationalArchimedeanOrderedField ord :=
      ⟨φ, fun h => hPos ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_pos_iff _).mp h)⟩
    have liftNn {q : Rational} (hq : 0 ≤ q) : ord.Nonneg (φ.toFun q) :=
      emb.nonneg ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_nonneg_iff q).mpr hq)
    by_cases eqA : x = φ.toFun a
    · rw [eqA]
      change ord.Nonneg (evalPolyRing φ p (φ.toFun a))
      rw [evalPolyRing_at_scalar φ p a]
      exact liftNn hA
    · by_cases eqB : x = φ.toFun b
      · rw [eqB]
        change ord.Nonneg (evalPolyRing φ p (φ.toFun b))
        rw [evalPolyRing_at_scalar φ p b]
        exact liftNn hB
      · have xGtA : ord.Lt (AlgElem.scalar a) x := by
          rcases hLo with z | hp
          · change x - φ.toFun a = 0 at z
            exact (eqA (by
              calc
                x = (x - φ.toFun a) + φ.toFun a := by ring1
                _ = 0 + φ.toFun a := by rw [z]
                _ = φ.toFun a := zero_add _)).elim
          · exact hp
        have xLtB : ord.Lt x (AlgElem.scalar b) := by
          rcases hHi with z | hp
          · change φ.toFun b - x = 0 at z
            exact (eqB (by
              calc
                x = φ.toFun b - (φ.toFun b - x) := by ring1
                _ = φ.toFun b - 0 := by rw [z]
                _ = φ.toFun b := by ring1)).elim
          · exact hp
        rcases ord.trichotomy (evalPolyRing φ p x) with z | hp | hn
        · exact Or.inl z
        · exact Or.inr hp
        · exfalso
          apply hNoNeg
          refine ⟨⟨dim, field, ord, hPos, x, evalPolyRing_zero φ x, xGtA, xLtB⟩,
            (fun _ m => nomatch m), fun q m => ?_⟩
          have eq : q = -p := mem_singleton.mp m
          rw [eq]
          change ord.Pos (evalPolyRing φ (-p) x)
          rw [evalPolyRing_neg charZero_rational]
          exact hn

/-- Helper: parity of power of a strictly negative element in an ordered field. -/
private theorem pow_sign_of_neg {K : Type*} [Purelib.Algebra.Field.ExplicitField K]
    (ord : ArchimedeanOrderedField K) {z : K} (hz : ord.Pos (-z)) (k : Nat) :
    (k % 2 = 0 → ord.Pos (z ^ k)) ∧ (k % 2 = 1 → ord.Pos (-(z ^ k))) := by
  induction k with
  | zero => exact ⟨fun _ => by rw [pow_zero]; exact ord.pos_one, fun h => nomatch h⟩
  | succ k ih =>
    constructor
    · intro hEven
      have hOdd : k % 2 = 1 := by omega0
      have hk := ih.2 hOdd
      have h := ord.pos_mul hk hz
      rw [pow_succ]
      rwa [show -(z ^ k) * -z = z ^ k * z by ring1] at h
    · intro hOdd
      have hEven : k % 2 = 0 := by omega0
      have hk := ih.1 hEven
      have h := ord.pos_mul hk hz
      rw [pow_succ]
      rwa [show z ^ k * -z = -(z ^ k * z) by ring1] at h

private theorem signedRes_eval_ne_zero (res : CoordinatePolynomial) (k : Nat) (x : Rational) (hClear : res.eval x ≠ 0) :
    (if k % 2 = 0 then -res else res).eval x ≠ 0 := by
  by_cases hEv : k % 2 = 0
  · rw [ite_eq_left hEv, DensePolynomial.eval_neg]
    intro z
    exact hClear (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero z)
  · rw [ite_eq_right hEv]
    exact hClear

/-- Exact decision procedure for `PolyNonnegOn p cell.interval.lower cell.interval.upper`, valid even when
`p` vanishes at either endpoint or is identically zero. -/
def decidePolyNonneg (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) :
    Decidable (PolyNonnegOn p cell.interval.lower cell.interval.upper) := by
  by_cases hZero : p.isZero = true
  · apply isTrue
    intro dim field ord x _ _
    have hEq : evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p x = 0 := by
      rw [← evalPolyRing_normalize _ p, DensePolynomial.normalize_eq_zero_of_isZero hZero, evalPolyRing_zero]
    rw [hEq]
    exact ord.nonneg_zero
  · have hNz : p.isZero = false := by
      cases hp : p.isZero with
      | false => rfl
      | true => exact (hZero hp).elim
    let d := deflateEndpoints p hNz cell
    let signedRes : CoordinatePolynomial := if d.upperAfterLower.order % 2 = 0 then -d.residual else d.residual
    have hLo : ∀ q ∈ ([] ++ [signedRes] : List CoordinatePolynomial), q.eval cell.interval.lower ≠ 0 := fun q m =>
      (mem_singleton.mp m) ▸ signedRes_eval_ne_zero d.residual d.upperAfterLower.order cell.interval.lower d.lowerClear
    have hHi : ∀ q ∈ ([] ++ [signedRes] : List CoordinatePolynomial), q.eval cell.interval.upper ≠ 0 := fun q m =>
      (mem_singleton.mp m) ▸ signedRes_eval_ne_zero d.residual d.upperAfterLower.order cell.interval.upper d.upperClear
    have hSysIff : System [] [-p] cell ↔ System [] [signedRes] cell := by
      have pointIff (r : RationalOrderedRoot 0 cell.interval.lower cell.interval.upper) :
          r.order.Pos (evalPolyRing r.embedding.ringMap (-p) r.point) ↔
            r.order.Pos (evalPolyRing r.embedding.ringMap signedRes r.point) := by
        let φ := r.embedding.ringMap
        have hFact : evalPolyRing φ p r.point =
            evalPolyRing φ d.residual r.point *
              (r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order *
              (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order := by
          rw [d.lowerFactor.eval_over φ r.point, d.upperAfterLower.eval_over φ r.point]
          generalize evalPolyRing φ d.residual r.point = rv
          generalize (r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order = pl
          generalize (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order = pu
          ring1
        have hLoPow : r.order.Pos ((r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order) :=
          r.order.pos_pow r.above _
        have hHiNeg : r.order.Pos (-(r.point - φ.toFun cell.interval.upper)) := by
          have h := r.below
          change r.order.Pos (φ.toFun cell.interval.upper - r.point) at h
          rwa [show -(r.point - φ.toFun cell.interval.upper) = φ.toFun cell.interval.upper - r.point by ring1]
        have posMulCancel {A B : AlgElem r.field.toFinAlgebra} (hB : r.order.Pos B) :
            r.order.Pos (A * B) ↔ r.order.Pos A :=
          ⟨r.order.pos_of_pos_mul_right hB, fun hA => r.order.pos_mul hA hB⟩
        rw [evalPolyRing_neg charZero_rational, hFact]
        dsimp only [signedRes]
        by_cases hEv : d.upperAfterLower.order % 2 = 0
        · rw [ite_eq_left hEv, evalPolyRing_neg charZero_rational]
          have hHiPow := (pow_sign_of_neg r.order hHiNeg d.upperAfterLower.order).1 hEv
          have hProdPos := r.order.pos_mul hLoPow hHiPow
          have hEq : -(evalPolyRing φ d.residual r.point *
              (r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order *
              (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order) =
              (-(evalPolyRing φ d.residual r.point)) *
                ((r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order *
                 (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order) := by
            generalize evalPolyRing φ d.residual r.point = rv
            generalize (r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order = pl
            generalize (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order = pu
            ring1
          rw [hEq]
          exact posMulCancel hProdPos
        · have hOdd : d.upperAfterLower.order % 2 = 1 := by omega0
          rw [ite_eq_right hEv]
          have hHiPow := (pow_sign_of_neg r.order hHiNeg d.upperAfterLower.order).2 hOdd
          have hProdPos := r.order.pos_mul hLoPow hHiPow
          have hEq : -(evalPolyRing φ d.residual r.point *
              (r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order *
              (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order) =
              evalPolyRing φ d.residual r.point *
                ((r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order *
                 -((r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order)) := by
            generalize evalPolyRing φ d.residual r.point = rv
            generalize (r.point - φ.toFun cell.interval.lower) ^ d.lowerFactor.order = pl
            generalize (r.point - φ.toFun cell.interval.upper) ^ d.upperAfterLower.order = pu
            ring1
          rw [hEq]
          exact posMulCancel hProdPos
      constructor
      · rintro ⟨r, _, hp⟩
        refine ⟨r, (fun _ m => nomatch m), fun q m => ?_⟩
        rw [mem_singleton.mp m]
        exact (pointIff r).mp (hp (-p) (.head _))
      · rintro ⟨r, _, hp⟩
        refine ⟨r, (fun _ m => nomatch m), fun q m => ?_⟩
        rw [mem_singleton.mp m]
        exact (pointIff r).mpr (hp signedRes (.head _))
    letI : Decidable (System [] [signedRes] cell) := decideSystem [] [signedRes] cell hLo hHi
    letI : Decidable (System [] [-p] cell) := decidable_of_iff _ hSysIff.symm
    exact decidable_of_iff
      (0 ≤ p.eval cell.interval.lower ∧ 0 ≤ p.eval cell.interval.upper ∧ ¬ System [] [-p] cell)
      (polyNonnegOn_iff_endpoints_and_no_neg p cell).symm

/-- Nonnegativity over all finite ordered extensions is equivalent to nonnegativity at every rational point
in `[a, b]`. -/
theorem polyNonnegOn_iff_rational (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) :
    PolyNonnegOn p cell.interval.lower cell.interval.upper ↔
      ∀ x : Rational, cell.interval.lower ≤ x → x ≤ cell.interval.upper → 0 ≤ p.eval x := by
  have h1 := polyNonnegOn_iff_endpoints_and_no_neg p cell
  have h2 := strict_rational_iff [-p] cell
  refine h1.trans ⟨?_, ?_⟩
  · rintro ⟨hLo, hHi, hNoNeg⟩ x hxLo hxHi
    by_cases eqA : x = cell.interval.lower
    · exact eqA ▸ hLo
    · by_cases eqB : x = cell.interval.upper
      · exact eqB ▸ hHi
      · by_cases hNn : 0 ≤ p.eval x
        · exact hNn
        · exfalso
          apply hNoNeg
          apply h2.mpr
          refine ⟨x, lt_of_le_of_ne hxLo (Ne.symm eqA), lt_of_le_of_ne hxHi eqB, fun q m => ?_⟩
          rw [mem_singleton.mp m, DensePolynomial.eval_neg]
          have hLt := lt_of_not_ge hNn
          have hNeg := neg_lt_neg_direct hLt
          rwa [neg_zero] at hNeg
  · intro hAll
    refine ⟨hAll _ le_rfl cell.proper.le, hAll _ cell.proper.le le_rfl, fun hSys => ?_⟩
    obtain ⟨x, hLo, hHi, hPos⟩ := h2.mp hSys
    have hNeg := hPos (-p) (.head _)
    rw [DensePolynomial.eval_neg] at hNeg
    have hPx : p.eval x < 0 := by
      have h := neg_lt_neg_direct hNeg
      rw [neg_neg, neg_zero] at h
      exact h
    exact not_lt_of_ge (hAll x hLo.le hHi.le) hPx

private def decidableForallMem {α : Type*} (P : α → Prop) (dec : ∀ a, Decidable (P a)) :
    (xs : List α) → Decidable (∀ a ∈ xs, P a)
  | [] => isTrue (fun _ m => nomatch m)
  | a :: rest =>
    match dec a with
    | isFalse ha => isFalse (fun all => ha (all a (.head _)))
    | isTrue ha =>
      match decidableForallMem P dec rest with
      | isFalse hr => isFalse (fun all => hr (fun q m => all q (.tail _ m)))
      | isTrue hr =>
        isTrue fun q m =>
          match mem_cons.mp m with
          | .inl eq => eq ▸ ha
          | .inr mt => hr q mt

/-- Piecewise polynomial nonnegativity on every piece in every finite ordered field extension. -/
@[expose] def PiecewisePoly.NonnegOn (f : PiecewisePoly) : Prop :=
  ∀ p ∈ f.pieces, PolyNonnegOn p.poly p.start p.stop

/-- Exact decision procedure for spline / piecewise-polynomial nonnegativity over all finite ordered extensions. -/
def PiecewisePoly.decideNonneg (f : PiecewisePoly) : Decidable f.NonnegOn :=
  decidableForallMem (fun p : Piece => PolyNonnegOn p.poly p.start p.stop)
    (fun p => decidePolyNonneg p.poly p.cell) f.pieces

/-- Exact `L^∞` bound: `|f(x)| ≤ M` holds on every piece in every finite ordered field extension. -/
@[expose] def PiecewisePoly.SupBoundedBy (f : PiecewisePoly) (M : Rational) : Prop :=
  ∀ p ∈ f.pieces,
    PolyNonnegOn (DensePolynomial.constant M - p.poly) p.start p.stop ∧
    PolyNonnegOn (DensePolynomial.constant M + p.poly) p.start p.stop

/-- Exact decision procedure for `L^∞` norm bounds `sup_{[a,b]} |f| ≤ M` on piecewise polynomials. -/
def PiecewisePoly.decideSupBound (f : PiecewisePoly) (M : Rational) : Decidable (f.SupBoundedBy M) :=
  decidableForallMem
    (fun p : Piece =>
      PolyNonnegOn (DensePolynomial.constant M - p.poly) p.start p.stop ∧
      PolyNonnegOn (DensePolynomial.constant M + p.poly) p.start p.stop)
    (fun p =>
      match decidePolyNonneg (DensePolynomial.constant M - p.poly) p.cell,
            decidePolyNonneg (DensePolynomial.constant M + p.poly) p.cell with
      | isTrue hUp, isTrue hLo => isTrue ⟨hUp, hLo⟩
      | isFalse hUp, _ => isFalse (fun h => hUp h.1)
      | _, isFalse hLo => isFalse (fun h => hLo h.2))
    f.pieces

/-- Exact bidirectional rational characterization of `SupBoundedBy`:
`|f(x)| ≤ M` over all finite ordered extensions iff `-M ≤ p.eval x ≤ M` at every rational point on every piece. -/
theorem PiecewisePoly.supBoundedBy_iff_rational {f : PiecewisePoly} {M : Rational} :
    f.SupBoundedBy M ↔
      ∀ p ∈ f.pieces, ∀ x : Rational, p.start ≤ x → x ≤ p.stop → -M ≤ p.eval x ∧ p.eval x ≤ M := by
  constructor
  · intro h p mp x hxLo hxHi
    have hPair := h p mp
    have hUp := (polyNonnegOn_iff_rational _ p.cell).mp hPair.1 x hxLo hxHi
    have hLo := (polyNonnegOn_iff_rational _ p.cell).mp hPair.2 x hxLo hxHi
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant] at hUp
    rw [DensePolynomial.eval_add, DensePolynomial.eval_constant] at hLo
    exact ⟨le_of_sub_nonneg_direct (by
      rwa [show p.eval x - -M = M + p.poly.eval x by change p.poly.eval x - -M = _; ring1]),
      le_of_sub_nonneg_direct hUp⟩
  · intro h p mp
    refine ⟨(polyNonnegOn_iff_rational _ p.cell).mpr fun x hxLo hxHi => ?_,
            (polyNonnegOn_iff_rational _ p.cell).mpr fun x hxLo hxHi => ?_⟩
    · rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant]
      exact sub_nonneg_direct (h p mp x hxLo hxHi).2
    · rw [DensePolynomial.eval_add, DensePolynomial.eval_constant]
      have h1 := sub_nonneg_direct (h p mp x hxLo hxHi).1
      rwa [show p.eval x - -M = M + p.poly.eval x by change p.poly.eval x - -M = _; ring1] at h1

/-- Pointwise rational readout of `SupBoundedBy`: `-M ≤ p.eval x ≤ M` on every piece. -/
theorem PiecewisePoly.bounds_of_supBoundedBy {f : PiecewisePoly} {M : Rational}
    (h : f.SupBoundedBy M) {p : Piece} (mp : p ∈ f.pieces) {x : Rational}
    (hxLo : p.start ≤ x) (hxHi : x ≤ p.stop) : -M ≤ p.eval x ∧ p.eval x ≤ M :=
  PiecewisePoly.supBoundedBy_iff_rational.mp h p mp x hxLo hxHi

/-! ## 2. 1D Morse critical-point classification and Morse–Euler boundary identity -/

set_option genInjectivity false in
/-- Morse classification of an interior critical point (`f' = 0`) from the sign jump of `f'`. -/
inductive CriticalKind where
  /-- Strict local minimum: `f'` crosses from negative to positive (`jump = +1`). -/
  | localMin
  /-- Strict local maximum: `f'` crosses from positive to negative (`jump = -1`). -/
  | localMax
  /-- Stationary inflection: `f'` has an even-order zero and does not change sign (`jump = 0`). -/
  | inflection
  deriving DecidableEq, Repr

constructive_injectivity CriticalKind

/-- Classify a critical point from the signed jump of `f'` (`+1`, `-1`, or `0`). -/
@[expose] def CriticalKind.ofDerivJump (j : Int) : CriticalKind :=
  if j = 1 then .localMin else if j = -1 then .localMax else .inflection

set_option genInjectivity false in
/-- One interior critical point of a polynomial piece, retaining its isolating cut, derivative order,
sign jump, and Morse type. -/
structure CriticalPoint (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- Isolating singleton cut of the deflated derivative residual. -/
  cut : SingletonCut
  /-- Vanishing order of `derivative p` at this critical point. -/
  order : Nat
  /-- Signed jump of `derivative p` (`+1` min, `-1` max, `0` inflection). -/
  jump : Int
  /-- Morse classification determined by `jump`. -/
  kind : CriticalKind
  /-- `kind` matches `CriticalKind.ofDerivJump jump`. -/
  kind_eq : kind = CriticalKind.ofDerivJump jump

constructive_injectivity CriticalPoint

/-- Extract all interior critical points of a nonconstant piece in increasing order. -/
def pieceCriticalPoints (piece : Piece) (nz : (derivative piece.poly).isZero = false) :
    List (CriticalPoint piece.poly piece.cell) :=
  let inv := fullAlgebraicInventory (derivative piece.poly) nz piece.cell
  inv.interior.events.map fun e =>
    let j := inv.eventJump e
    ⟨e.toCut, e.order, j, CriticalKind.ofDerivJump j, rfl⟩

/-- Count interior strict local minima on a nonconstant piece. -/
def pieceLocalMinCount (piece : Piece) (nz : (derivative piece.poly).isZero = false) : Nat :=
  ((pieceCriticalPoints piece nz).filter fun c => decide (c.kind = .localMin)).length

/-- Count interior strict local maxima on a nonconstant piece. -/
def pieceLocalMaxCount (piece : Piece) (nz : (derivative piece.poly).isZero = false) : Nat :=
  ((pieceCriticalPoints piece nz).filter fun c => decide (c.kind = .localMax)).length

/-- **1D Morse–Euler boundary identity on a polynomial piece:**
`(# strict local minima) - (# strict local maxima)` equals the inward boundary derivative-inertia drop
`negativeInertia(rightSign(f', a)) - negativeInertia(leftSign(f', b))`. -/
theorem morse_euler_piece (piece : Piece) (nz : (derivative piece.poly).isZero = false) :
    let inv := fullAlgebraicInventory (derivative piece.poly) nz piece.cell
    (pieceLocalMinCount piece nz : Int) - (pieceLocalMaxCount piece nz : Int) =
      negativeInertia inv.boundary.lowerFactor.rightSign - negativeInertia inv.boundary.upperFactor.leftSign := by
  intro inv
  let mkPt (e : AlgebraicEvent inv.boundary.residual) : CriticalPoint piece.poly piece.cell :=
    ⟨e.toCut, e.order, inv.eventJump e, CriticalKind.ofDerivJump (inv.eventJump e), rfl⟩
  have countEq : ∀ (es : List (AlgebraicEvent inv.boundary.residual)),
      (((es.map mkPt).filter fun c => decide (c.kind = .localMin)).length : Int) -
      (((es.map mkPt).filter fun c => decide (c.kind = .localMax)).length : Int) =
      (es.map inv.eventJump).sum := by
    intro es
    induction es with
    | nil => rfl
    | cons e rest ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons]
      have filterStep (f : CriticalPoint piece.poly piece.cell → Bool) (x : CriticalPoint piece.poly piece.cell)
          (xs : List (CriticalPoint piece.poly piece.cell)) :
          (List.filter f (x :: xs)).length = (if f x = true then 1 else 0) + (List.filter f xs).length := by
        have hDef : List.filter f (x :: xs) =
            match f x with | true => x :: List.filter f xs | false => List.filter f xs := rfl
        rw [hDef]
        cases hfx : f x with
        | false => rw [ite_eq_right (by decide), Nat.zero_add]
        | true => rw [ite_eq_left rfl, List.length_cons, Nat.add_comm]
      rw [filterStep, filterStep]
      rcases inv.eventJump_cases e with hNeg | hZero | hPos
      · have hKind : (mkPt e).kind = .localMax := by
          change CriticalKind.ofDerivJump (inv.eventJump e) = .localMax
          rw [hNeg]; decide
        have hMinF : decide ((mkPt e).kind = .localMin) = false := by rw [hKind]; decide
        have hMaxT : decide ((mkPt e).kind = .localMax) = true := by rw [hKind]; decide
        rw [hMinF, hMaxT, ite_eq_right (by decide), ite_eq_left rfl, Int.natCast_add, Int.natCast_add, hNeg]
        omega0
      · have hKind : (mkPt e).kind = .inflection := by
          change CriticalKind.ofDerivJump (inv.eventJump e) = .inflection
          rw [hZero]; decide
        have hMinF : decide ((mkPt e).kind = .localMin) = false := by rw [hKind]; decide
        have hMaxF : decide ((mkPt e).kind = .localMax) = false := by rw [hKind]; decide
        rw [hMinF, hMaxF, ite_eq_right (by decide), Int.natCast_add, Int.natCast_add, hZero]
        omega0
      · have hKind : (mkPt e).kind = .localMin := by
          change CriticalKind.ofDerivJump (inv.eventJump e) = .localMin
          rw [hPos]; decide
        have hMinT : decide ((mkPt e).kind = .localMin) = true := by rw [hKind]; decide
        have hMaxF : decide ((mkPt e).kind = .localMax) = false := by rw [hKind]; decide
        rw [hMinT, hMaxF, ite_eq_left rfl, ite_eq_right (by decide), Int.natCast_add, Int.natCast_add, hPos]
        omega0
  exact (countEq inv.interior.events).trans (inv.interiorTotal_eq_sum.symm.trans inv.interiorTotal_eq)

/-! ## 3. Global extrema via critical points and Fermat's theorem -/

/-- In an Archimedean ordered field, given positive `δ`, `d`, and any `M`, there is a positive step
`h` with `h < δ` and `M * h < d`. -/
private theorem exists_small_step {L : Type*} [Purelib.Algebra.Field.ExplicitField L]
    (ord : ArchimedeanOrderedField L) {δ d : L} (hδ : ord.Pos δ) (hd : ord.Pos d) (M : L) :
    ∃ h : L, ord.Pos h ∧ ord.Lt h δ ∧ ord.Lt (M * h) d := by
  have h1 := ord.archimedean δ⁻¹
  have h2 := ord.archimedean (M * d⁻¹)
  let N : Nat := h1.val + h2.val + 1
  have hNPos : ord.Pos (N : L) := ord.pos_natCast_succ (h1.val + h2.val)
  let h : L := (N : L)⁻¹
  have hhPos : ord.Pos h := ord.pos_inv hNPos
  have hNInv : h * (N : L) = 1 := by
    rw [mul_comm]; exact Purelib.Algebra.Field.ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hNPos)
  have hGt1 : ord.Lt δ⁻¹ (N : L) := ord.lt_of_lt_of_le h1.property (ord.le_natCast_of_le (by dsimp only [N]; omega0))
  have hGt2 : ord.Lt (M * d⁻¹) (N : L) :=
    ord.lt_of_lt_of_le h2.property (ord.le_natCast_of_le (by dsimp only [N]; omega0))
  refine ⟨h, hhPos, ?_, ?_⟩
  · have hMul := ord.pos_mul (ord.pos_mul hGt1 hhPos) hδ
    have hEq : ((N : L) - δ⁻¹) * h * δ = δ - h := by
      calc
        ((N : L) - δ⁻¹) * h * δ = (h * (N : L)) * δ - h * (δ * δ⁻¹) := by ring1
        _ = 1 * δ - h * 1 := by rw [hNInv, Purelib.Algebra.Field.ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hδ)]
        _ = δ - h := by ring1
    rwa [hEq] at hMul
  · have hMul := ord.pos_mul (ord.pos_mul hGt2 hhPos) hd
    have hEq : ((N : L) - M * d⁻¹) * h * d = d - M * h := by
      calc
        ((N : L) - M * d⁻¹) * h * d = (h * (N : L)) * d - M * h * (d * d⁻¹) := by ring1
        _ = 1 * d - M * h * 1 := by
          rw [hNInv, Purelib.Algebra.Field.ExplicitField.mul_inv_cancel _ (ord.pos_ne_zero hd)]
        _ = d - M * h := by ring1
    rwa [hEq] at hMul

/-- **Algebraic Fermat theorem for local minima:** if `x` minimizes `p` on any open ball
`{y : |y - x| < δ}` (`δ > 0`) in a finite ordered extension, then `(derivative p)(x) = 0`. -/
theorem deriv_zero_of_local_min {p : CoordinatePolynomial}
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {x δ : AlgElem field.toFinAlgebra} (hδ : ord.Pos δ)
    (isMin : ∀ y, ord.Lt (ord.abs (y - x)) δ →
      ord.Le (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p x)
        (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p y)) :
    evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) x = 0 := by
  let L := AlgElem field.toFinAlgebra
  let φ := AlgElem.scalarRingMap field.toFinAlgebra
  let emb : ArchimedeanOrderedField.OrderEmbedding
      ArchimedeanOrderedField.rationalArchimedeanOrderedField ord :=
    ⟨φ, fun h => orderedField_map_rat_pos ord.toOrderedExplicitField φ
      ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_pos_iff _).mp h)⟩
  have hArch := ord.archimedean (ord.abs x + δ)
  let rad : Rational := (hArch.val : Rational)
  have hRadEq : φ.toFun rad = (hArch.val : L) := φ.map_natCast hArch.val
  have hAbsAddLe (u v : L) : ord.Le (ord.abs (u + v)) (ord.abs u + ord.abs v) := by
    have h1 := ord.add_le_add (ord.le_abs u) (ord.le_abs v)
    have h2 := ord.add_le_add (ord.neg_le_abs u) (ord.neg_le_abs v)
    unfold ArchimedeanOrderedField.abs
    match ord.decPos (u + v) with
    | isTrue _ => exact h1
    | isFalse _ => rwa [show -(u + v) = -u + -v by ring1]
  have radBoundX : ord.Le (ord.abs x) (φ.toFun rad) := by
    rw [hRadEq]
    have hLe : ord.Le (ord.abs x) (ord.abs x + δ) := by
      change ord.Nonneg ((ord.abs x + δ) - ord.abs x)
      rw [show (ord.abs x + δ) - ord.abs x = δ by ring1]
      exact ord.nonneg_of_pos hδ
    exact ord.le_trans hLe (ord.le_of_lt hArch.property)
  have radBoundNear (y : L) (hy : ord.Lt (ord.abs (y - x)) δ) : ord.Le (ord.abs y) (φ.toFun rad) := by
    rw [hRadEq]
    have hTri : ord.Le (ord.abs y) (ord.abs x + ord.abs (y - x)) := by
      have h := hAbsAddLe x (y - x)
      rwa [show x + (y - x) = y by ring1] at h
    have hLt : ord.Lt (ord.abs x + ord.abs (y - x)) (ord.abs x + δ) := by
      change ord.Pos ((ord.abs x + δ) - (ord.abs x + ord.abs (y - x)))
      rwa [show (ord.abs x + δ) - (ord.abs x + ord.abs (y - x)) = δ - ord.abs (y - x) by ring1]
    exact ord.le_trans hTri (ord.le_of_lt (ord.lt_trans hLt hArch.property))
  let tb := ArchimedeanOrderedField.TaylorBounds.ofPolynomial
    ArchimedeanOrderedField.rationalArchimedeanOrderedField rad p
  let M : Rational := tb.remainder + 1
  have hTbLtM : tb.remainder < M := by
    have h := add_lt_add_left_direct (by decide : (0 : Rational) < 1) tb.remainder
    rwa [add_zero] at h
  have contradict_dir (s : L) (hsUnit : s = 1 ∨ s = -1)
      (hSlopePos : ord.Pos (-(evalPolyRing φ (derivative p) x * s))) : False := by
    obtain ⟨h, hhPos, hhGap, hhSlope⟩ := exists_small_step ord hδ hSlopePos (φ.toFun M)
    let y : L := x + s * h
    have hAbsDiff : ord.abs (y - x) = h := by
      rw [show y - x = s * h by dsimp only [y]; ring1]
      rcases hsUnit with rfl | rfl
      · rw [one_mul, ord.abs_of_pos hhPos]
      · rw [show (-1 : L) * h = -h by ring1, ord.abs_neg, ord.abs_of_pos hhPos]
    have hyNear : ord.Lt (ord.abs (y - x)) δ := hAbsDiff.symm ▸ hhGap
    have hTb := (ArchimedeanOrderedField.TaylorBounds.eval_bounds emb p radBoundX (radBoundNear y hyNear)).2.2
    rw [hAbsDiff] at hTb
    have hRemLe := ord.le_trans (ord.le_abs _) hTb
    have hMin := isMin y hyNear
    have hStrict : ord.Pos (-(evalPolyRing φ (derivative p) x * s) * h - φ.toFun tb.remainder * h ^ 2) := by
      have hLt : ord.Lt (φ.toFun tb.remainder * h) (φ.toFun M * h) := by
        have h1 : ord.Lt (φ.toFun tb.remainder) (φ.toFun M) :=
          emb.lt ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mpr hTbLtM)
        change ord.Pos (φ.toFun M * h - φ.toFun tb.remainder * h)
        rw [show φ.toFun M * h - φ.toFun tb.remainder * h = (φ.toFun M - φ.toFun tb.remainder) * h by ring1]
        exact ord.pos_mul h1 hhPos
      have hMul := ord.pos_mul (ord.lt_trans hLt hhSlope) hhPos
      rwa [show (-(evalPolyRing φ (derivative p) x * s) - φ.toFun tb.remainder * h) * h =
        -(evalPolyRing φ (derivative p) x * s) * h - φ.toFun tb.remainder * h ^ 2 by rw [pow_two]; ring1] at hMul
    have hComb : ord.Nonneg (-(-(evalPolyRing φ (derivative p) x * s) * h - φ.toFun tb.remainder * h ^ 2)) := by
      have hSum := ord.nonneg_add hMin hRemLe
      change ord.Nonneg ((evalPolyRing φ p y - evalPolyRing φ p x) +
        (φ.toFun tb.remainder * h ^ 2 - (evalPolyRing φ p y - evalPolyRing φ p x -
          evalPolyRing φ (derivative p) x * (y - x)))) at hSum
      rwa [show (evalPolyRing φ p y - evalPolyRing φ p x) +
          (φ.toFun tb.remainder * h ^ 2 - (evalPolyRing φ p y - evalPolyRing φ p x -
            evalPolyRing φ (derivative p) x * (y - x))) =
          -(-(evalPolyRing φ (derivative p) x * s) * h - φ.toFun tb.remainder * h ^ 2) by
        dsimp only [y]; ring1] at hSum
    rcases hComb with z | hn
    · rw [Purelib.Algebra.Group.eq_zero_of_neg_eq_zero z] at hStrict
      exact ord.not_pos_zero hStrict
    · exact ord.not_pos_neg_of_pos hStrict hn
  rcases ord.trichotomy (evalPolyRing φ (derivative p) x) with z | dPos | dNeg
  · exact z
  · exact (contradict_dir (-1) (.inr rfl)
      (by rwa [show -(evalPolyRing φ (derivative p) x * -1) = evalPolyRing φ (derivative p) x by ring1])).elim
  · exact (contradict_dir 1 (.inl rfl) (by rwa [mul_one])).elim

/-- **Algebraic Fermat theorem for local maxima:** if `x` maximizes `p` on any open ball
`{y : |y - x| < δ}` (`δ > 0`) in a finite ordered extension, then `(derivative p)(x) = 0`. -/
theorem deriv_zero_of_local_max {p : CoordinatePolynomial}
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {x δ : AlgElem field.toFinAlgebra} (hδ : ord.Pos δ)
    (isMax : ∀ y, ord.Lt (ord.abs (y - x)) δ →
      ord.Le (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p y)
        (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p x)) :
    evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) x = 0 := by
  have hNeg := deriv_zero_of_local_min (p := -p) field ord hδ (fun y hy => by
    rw [evalPolyRing_neg charZero_rational, evalPolyRing_neg charZero_rational]
    exact ord.neg_le_neg (isMax y hy))
  rw [Purelib.Polynomial.Dense.Derivative.derivative_neg, evalPolyRing_neg charZero_rational] at hNeg
  exact Purelib.Algebra.Group.eq_zero_of_neg_eq_zero hNeg

/-- **Algebraic Fermat theorem for interior global minima:** if `x ∈ (a, b)` in a finite ordered extension
is a global minimum of `p` on `[a, b]`, then `(derivative p)(x) = 0`. -/
theorem deriv_zero_of_interior_global_min {p : CoordinatePolynomial} {a b : Rational}
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {x : AlgElem field.toFinAlgebra}
    (hxLo : ord.Lt (AlgElem.scalar a) x) (hxHi : ord.Lt x (AlgElem.scalar b))
    (isMin : ∀ y, ord.Le (AlgElem.scalar a) y → ord.Le y (AlgElem.scalar b) →
      ord.Le (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p x)
        (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p y)) :
    evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) x = 0 := by
  let L := AlgElem field.toFinAlgebra
  let δL : L := x - AlgElem.scalar a
  let δR : L := AlgElem.scalar b - x
  have hIn : ∀ {δ : L}, ord.Pos δ → ord.Le δ δL → ord.Le δ δR →
      ∀ y, ord.Lt (ord.abs (y - x)) δ → ord.Le (AlgElem.scalar a) y ∧ ord.Le y (AlgElem.scalar b) := by
    intro δ _ hLeL hLeR y hy
    constructor
    · have h1 := ord.lt_of_le_of_lt (ord.neg_le_abs (y - x)) (ord.lt_of_lt_of_le hy hLeL)
      change ord.Pos (δL - -(y - x)) at h1
      exact ord.le_of_lt (by rwa [show δL - -(y - x) = y - AlgElem.scalar a by dsimp only [δL]; ring1] at h1)
    · have h2 := ord.lt_of_le_of_lt (ord.le_abs (y - x)) (ord.lt_of_lt_of_le hy hLeR)
      change ord.Pos (δR - (y - x)) at h2
      exact ord.le_of_lt (by rwa [show δR - (y - x) = AlgElem.scalar b - y by dsimp only [δR]; ring1] at h2)
  match ord.decPos (δL - δR) with
  | isTrue hp =>
    exact deriv_zero_of_local_min field ord hxHi fun y hy =>
      let ⟨hLo, hHi⟩ := hIn hxHi (ord.le_of_lt hp) (ord.le_refl δR) y hy
      isMin y hLo hHi
  | isFalse hn =>
    have hLeR : ord.Le δL δR := by
      rcases ord.trichotomy (δL - δR) with z | hp | hneg
      · exact .inl (by rw [show δR - δL = -(δL - δR) by ring1, z, neg_zero])
      · exact (hn hp).elim
      · exact .inr (by rwa [show -(δL - δR) = δR - δL by ring1] at hneg)
    exact deriv_zero_of_local_min field ord hxLo fun y hy =>
      let ⟨hLo, hHi⟩ := hIn hxLo (ord.le_refl δL) hLeR y hy
      isMin y hLo hHi

/-- **Algebraic Fermat theorem for interior global maxima:** any interior global maximum `x ∈ (a, b)` of `p`
satisfies `(derivative p)(x) = 0`. -/
theorem deriv_zero_of_interior_global_max {p : CoordinatePolynomial} {a b : Rational}
    {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    {x : AlgElem field.toFinAlgebra}
    (hxLo : ord.Lt (AlgElem.scalar a) x) (hxHi : ord.Lt x (AlgElem.scalar b))
    (isMax : ∀ y, ord.Le (AlgElem.scalar a) y → ord.Le y (AlgElem.scalar b) →
      ord.Le (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p y)
        (evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) p x)) :
    evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) (derivative p) x = 0 := by
  have hNeg := deriv_zero_of_interior_global_min (p := -p) field ord hxLo hxHi (fun y hyLo hyHi => by
    rw [evalPolyRing_neg charZero_rational, evalPolyRing_neg charZero_rational]
    exact ord.neg_le_neg (isMax y hyLo hyHi))
  rw [Purelib.Polynomial.Dense.Derivative.derivative_neg, evalPolyRing_neg charZero_rational] at hNeg
  exact Purelib.Algebra.Group.eq_zero_of_neg_eq_zero hNeg

end Purelib.Polynomial.Piecewise

end
