module

public import Purelib.RootIsolation.Sturm.Cut.Basic
import Purelib.RootIsolation.Sturm.Count.Multiplicity
public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.RootIsolation.Sturm.Count.Singleton
import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Algebra.Binomial.Parity
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Append
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise
import Purelib.Data.Nat.Division
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Reduced
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Complete signed inventories of algebraic crossings on rational polynomial intervals. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Algebra.Binomial.Parity (neg_pow_even neg_pow_odd)
open Purelib.Algebra.Galois (RationalOrderedRoot)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Sign.Basic (sign sign_of_neg sign_of_pos sign_eq_of_mul_pos)
open Bounds.AccuracyRadius (accuracyRadius accuracyRadius_pos accuracyRadius_sq_lt)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open EventPartition (Subdivision)
open Purelib.Polynomial.Dense.Rational.SignedRemainder.Reduced (reducedChain)
open Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation.Sturm (endpointVariation2)
open Purelib.RootIsolation.Sturm.Count
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2 sturmRootCount2_add)
open Purelib.Data.List.Membership (mem_append)
open Purelib.Data.List.Pairwise (pairwise_append)
open Purelib.Polynomial.Dense.Rational.Roots
open FactorAt (negativeInertia)

set_option genInjectivity false in
/-- An open rational cut with one distinct zero and its computed linear-factor multiplicity. -/
structure AlgebraicEvent (p : CoordinatePolynomial) where
  /-- Rational isolating interval. -/
  cell : Interval.Proper.Cell
  /-- The left endpoint is regular. -/
  lowerClear : p.eval cell.interval.lower ≠ 0
  /-- The right endpoint is regular. -/
  upperClear : p.eval cell.interval.upper ≠ 0
  /-- The ordinary Sturm index counts one distinct interior root. -/
  singleton : cellCount2 p cell = 2
  /-- The multiplicity computed on this cut. -/
  order : Nat
  /-- The integer is read from the original polynomial. -/
  order_eq : order = multiplicity p cell.interval

constructive_injectivity AlgebraicEvent

namespace AlgebraicEvent

variable {p : CoordinatePolynomial} (e : AlgebraicEvent p)

/-- Forget the cached multiplicity to obtain the underlying Sturm cut. -/
@[expose] def toCut : Purelib.RootIsolation.Sturm.Cut.SingletonCut :=
  ⟨p, e.cell, e.lowerClear, e.upperClear, e.singleton⟩

/-- The signed jump of this isolated root, in increasing parameter order. -/
def jump : Int := negativeInertia (sign (p.eval e.cell.interval.lower)) -
  negativeInertia (sign (p.eval e.cell.interval.upper))

/-- The isolating cut contains an exact root in a finite ordered extension. -/
theorem inhabited : Nonempty (RationalOrderedRoot p e.cell.interval.lower e.cell.interval.upper) :=
  (positive_iff_root _ e.lowerClear e.upperClear).mp (by rw [e.singleton]; decide)

/-- In any retained ordered field the cut admits only one value of the root. -/
theorem unique (root : RationalOrderedRoot p e.cell.interval.lower e.cell.interval.upper)
    (y : Purelib.Algebra.Galois.AlgElem root.field.toFinAlgebra)
    (zero : Purelib.Algebra.Galois.evalPolyRing root.embedding.ringMap p y = 0)
    (above : root.order.Le (root.embedding.ringMap.toFun e.cell.interval.lower) y)
    (below : root.order.Le y (root.embedding.ringMap.toFun e.cell.interval.upper)) : y = root.point :=
  singleton_unique e.cell e.singleton (.inl e.lowerClear) root y zero above below

/-- Every realization in this cut has the retained positive multiplicity and a regular cofactor. -/
theorem factor (root : RationalOrderedRoot p e.cell.interval.lower e.cell.interval.upper) :
    0 < e.order ∧ e.order ≤ p.natDegree ∧ HasRootOrder (Map.map root.embedding.ringMap.toFun p) root.point e.order :=
  e.order_eq ▸ multiplicity_spec e.cell.interval e.singleton (.inl e.lowerClear) root

/-- The recorded order is positive and degree-bounded without a separately supplied root. -/
theorem order_bounds : 0 < e.order ∧ e.order ≤ p.natDegree := by
  obtain ⟨root⟩ := e.inhabited
  obtain ⟨pos, bound, _⟩ := e.factor root
  exact ⟨pos, bound⟩

/-- An exponent is the recorded order exactly when division by that power leaves a regular cofactor. -/
theorem hasRootOrder_iff (root : RationalOrderedRoot p e.cell.interval.lower e.cell.interval.upper) (k : Nat) :
    HasRootOrder (Map.map root.embedding.ringMap.toFun p) root.point k ↔ k = e.order := by
  have known := (e.factor root).2.2
  exact ⟨fun claimed => claimed.unique root.order.charZero known, fun eq => eq ▸ known⟩

/-- At a rational zero in the cut, the Sturm multiplicity agrees with its rational cofactor certificate. -/
theorem order_eq_rational {r : Rational} (f : FactorAt p r) (inside : e.cell.interval.Contains r)
    (zero : p.eval r = 0) : e.order = f.order := by
  obtain ⟨root⟩ := e.inhabited
  have same := scalar_root_eq e.singleton (.inl e.lowerClear) root inside zero
  have factored := f.hasRootOrder_map root.embedding.ringMap root.embedding_injective
  rw [same] at factored
  exact ((e.hasRootOrder_iff root f.order).mp factored).symm

/-- Refine an event using the rational Sturm count of the subcut, retaining the stored order. -/
@[expose] def refine (c : Interval.Proper.Cell) (fits : c.interval.Refines e.cell.interval)
    (two : cellCount2 p c = 2) : AlgebraicEvent p := by
  have cert : p.eval c.interval.lower ≠ 0 ∧ p.eval c.interval.upper ≠ 0 ∧ e.order = multiplicity p c.interval := by
    obtain ⟨root⟩ := (singleton_subcell_iff e.singleton (.inl e.lowerClear) fits).mp two
    obtain ⟨lo, hi, _⟩ := singleton_subcell e.singleton (.inl e.lowerClear) fits root
    have original := (e.factor (root.widen fits.1 fits.2)).2.2
    exact ⟨lo, hi, original.unique root.order.charZero (multiplicity_spec c.interval two (.inl lo) root).2.2⟩
  exact ⟨c, cert.1, cert.2.1, two, e.order, cert.2.2⟩

/-- Restricting to any smaller cut around the root preserves both one-sided signs. -/
theorem signs_on_subcell (c : Interval.Proper.Cell) (refines : c.interval.Refines e.cell.interval)
    (root : RationalOrderedRoot p c.interval.lower c.interval.upper) :
    sign (p.eval e.cell.interval.lower) = sign (p.eval c.interval.lower) ∧
    sign (p.eval e.cell.interval.upper) = sign (p.eval c.interval.upper) :=
  singleton_signs_on_subcell e.singleton (.inl e.lowerClear) refines root

/-- Refinement preserves both endpoint signs as well as order and jump. -/
theorem refine_signs (c : Interval.Proper.Cell) (fits : c.interval.Refines e.cell.interval)
    (two : cellCount2 p c = 2) :
    sign (p.eval (e.refine c fits two).cell.interval.lower) = sign (p.eval e.cell.interval.lower) ∧
    sign (p.eval (e.refine c fits two).cell.interval.upper) = sign (p.eval e.cell.interval.upper) := by
  obtain ⟨root⟩ := (singleton_subcell_iff e.singleton (.inl e.lowerClear) fits).mp two
  obtain ⟨lo, hi⟩ := e.signs_on_subcell c fits root
  exact ⟨lo.symm, hi.symm⟩

/-- Refinement preserves both the exact order and the signed jump. -/
theorem refine_readback (c : Interval.Proper.Cell) (fits : c.interval.Refines e.cell.interval)
    (two : cellCount2 p c = 2) :
    (e.refine c fits two).order = e.order ∧ (e.refine c fits two).jump = e.jump := by
  obtain ⟨lo, hi⟩ := e.refine_signs c fits two
  refine ⟨rfl, ?_⟩
  unfold jump
  rw [lo, hi]

private theorem order_pos_pow {K : Type*} [Purelib.Algebra.Field.ExplicitField K]
    (ord : Purelib.Algebra.Galois.ArchimedeanOrderedField K) {x : K} (hx : ord.Pos x) :
    ∀ n : Nat, ord.Pos (x ^ n)
  | 0 => by rw [pow_zero]; exact ord.pos_one
  | n + 1 => by rw [pow_succ]; exact ord.pos_mul (order_pos_pow ord hx n) hx

private theorem sign_unit_of_ne_zero {x : Rational} (hx : x ≠ 0) : sign x = 1 ∨ sign x = -1 := by
  rcases lt_trichotomy x 0 with neg | zero | pos
  · exact .inr (sign_of_neg neg)
  · exact (hx zero).elim
  · exact .inl (sign_of_pos pos)

private theorem regroup4 {K : Type*} [CommRing K] (a b c d : K) :
    (a * b) * (c * d) = (a * c) * (b * d) := by ring1

private theorem neg_regroup4 {K : Type*} [CommRing K] (a b c d : K) :
    -((-a * b) * (c * d)) = (a * c) * (b * d) := by ring1

/-- Across any isolated algebraic root (rational or irrational), the left endpoint sign equals
the right endpoint sign multiplied by `(-1) ^ e.order`. -/
theorem lowerSign_eq :
    sign (p.eval e.cell.interval.lower) = sign (p.eval e.cell.interval.upper) * (-1 : Int) ^ e.order := by
  obtain ⟨root⟩ := e.inhabited
  obtain ⟨_, _, ⟨residual, regular, factored⟩⟩ := e.factor root
  let φ := root.embedding.ringMap
  let ord := root.order
  let l := φ.toFun e.cell.interval.lower
  let u := φ.toFun e.cell.interval.upper
  have evalL : φ.toFun (p.eval e.cell.interval.lower) = (l - root.point) ^ e.order * residual.eval l := by
    rw [← Purelib.Algebra.Galois.evalPolyRing_at_scalar φ p e.cell.interval.lower]
    exact factored l
  have evalU : φ.toFun (p.eval e.cell.interval.upper) = (u - root.point) ^ e.order * residual.eval u := by
    rw [← Purelib.Algebra.Galois.evalPolyRing_at_scalar φ p e.cell.interval.upper]
    exact factored u
  have resPos : ord.Pos (residual.eval l * residual.eval u) := by
    rcases ord.trichotomy (residual.eval l * residual.eval u) with zero | pos | neg
    · have mulZero : φ.toFun (p.eval e.cell.interval.lower * p.eval e.cell.interval.upper) = 0 := by
        rw [φ.map_mul, evalL, evalU, regroup4, zero, mul_zero]
      have ratZero : p.eval e.cell.interval.lower * p.eval e.cell.interval.upper = 0 :=
        root.embedding_injective (mulZero.trans φ.map_zero.symm)
      exact (Fraction.Field.mul_ne_zero_direct e.lowerClear e.upperClear ratZero).elim
    · exact pos
    · obtain ⟨lifted, y, yZero, yLo, yHi, yNe⟩ :=
        root.exists_distinct_root_of_cofactor_crossing regular factored neg
      exact (yNe (e.unique lifted y yZero (.inr yLo) (.inr yHi))).elim
  have aPos : ord.Pos (root.point - l) := root.above
  have bPos : ord.Pos (u - root.point) := root.below
  have div := Purelib.Data.Nat.Division.mod_add_div e.order 2
  have lt2 : e.order % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases even : e.order % 2 = 0
  · let k := e.order / 2
    have hOrd : e.order = k + k := by omega0
    have prodPos : ord.Pos (φ.toFun (p.eval e.cell.interval.lower * p.eval e.cell.interval.upper)) := by
      rw [φ.map_mul, evalL, evalU, hOrd,
        show l - root.point = -(root.point - l) by ring1,
        neg_pow_even, regroup4]
      exact ord.pos_mul (ord.pos_mul (order_pos_pow ord aPos _) (order_pos_pow ord bPos _)) resPos
    have ratPos : 0 < p.eval e.cell.interval.lower * p.eval e.cell.interval.upper :=
      (root.scalar_pos_iff _).mp prodPos
    have parity := neg_pow_even (1 : Int) k
    rw [one_pow] at parity
    rw [hOrd, parity, mul_one]
    exact sign_eq_of_mul_pos ratPos
  · let k := e.order / 2
    have hOrd : e.order = k + k + 1 := by omega0
    have prodNeg : ord.Pos (-(φ.toFun (p.eval e.cell.interval.lower * p.eval e.cell.interval.upper))) := by
      rw [φ.map_mul, evalL, evalU, hOrd,
        show l - root.point = -(root.point - l) by ring1,
        neg_pow_odd, neg_regroup4]
      exact ord.pos_mul (ord.pos_mul (order_pos_pow ord aPos _) (order_pos_pow ord bPos _)) resPos
    have ratNeg : p.eval e.cell.interval.lower * p.eval e.cell.interval.upper < 0 :=
      (root.scalar_neg_lt _).mp prodNeg
    have signMul : sign (p.eval e.cell.interval.lower) * sign (p.eval e.cell.interval.upper) = -1 := by
      rw [← Sign.Basic.sign_mul, sign_of_neg ratNeg]
    have parity := neg_pow_odd (1 : Int) k
    rw [one_pow] at parity
    rw [hOrd, parity]
    rcases sign_unit_of_ne_zero e.lowerClear with sl | sl <;>
      rcases sign_unit_of_ne_zero e.upperClear with su | su <;>
      rw [sl, su] at signMul ⊢ <;> omega0

/-- Twice the algebraic event jump equals the right endpoint sign minus the left endpoint sign. -/
theorem two_mul_jump :
    2 * e.jump = sign (p.eval e.cell.interval.upper) - sign (p.eval e.cell.interval.lower) := by
  unfold jump
  rcases sign_unit_of_ne_zero e.lowerClear with sl | sl <;>
    rcases sign_unit_of_ne_zero e.upperClear with su | su <;>
    rw [sl, su] <;> decide

/-- Every algebraic event jump lies in `{-1, 0, 1}`. -/
theorem jump_cases : e.jump = -1 ∨ e.jump = 0 ∨ e.jump = 1 := by
  unfold jump
  rcases sign_unit_of_ne_zero e.lowerClear with sl | sl <;>
    rcases sign_unit_of_ne_zero e.upperClear with su | su <;>
    rw [sl, su] <;> decide

/-- Every even-order algebraic root (tangency) contributes zero signed jump. -/
theorem jump_even {k : Nat} (ord : e.order = k + k) : e.jump = 0 := by
  have parity := neg_pow_even (1 : Int) k
  rw [one_pow] at parity
  have same := e.lowerSign_eq
  rw [ord, parity, mul_one] at same
  unfold jump
  rw [same, sub_self]

/-- Every odd-order algebraic root contributes the right endpoint sign (`±1`). -/
theorem jump_odd {k : Nat} (ord : e.order = k + k + 1) :
    e.jump = sign (p.eval e.cell.interval.upper) := by
  have parity := neg_pow_odd (1 : Int) k
  rw [one_pow] at parity
  have opp := e.lowerSign_eq
  rw [ord, parity] at opp
  have twice := e.two_mul_jump
  rw [opp] at twice
  omega0

/-- An isolated algebraic root contributes zero signed flow precisely when its multiplicity is even. -/
theorem jump_eq_zero_iff : e.jump = 0 ↔ e.order % 2 = 0 := by
  have div := Purelib.Data.Nat.Division.mod_add_div e.order 2
  have lt2 : e.order % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases even : e.order % 2 = 0
  · rw [even] at div ⊢
    exact ⟨fun _ => rfl, fun _ => e.jump_even (k := e.order / 2) (by omega0)⟩
  · have odd : e.order % 2 = 1 := by omega0
    rw [odd] at div
    have j := e.jump_odd (k := e.order / 2) (by omega0)
    refine ⟨fun zero => ?_, fun h => (even h).elim⟩
    rcases sign_unit_of_ne_zero e.upperClear with su | su <;> rw [su] at j <;> omega0

/-- At a rational zero inside the cut, both endpoint signs agree with the rational cofactor certificate. -/
theorem signs_eq_rational {r : Rational} (f : FactorAt p r) (inside : e.cell.interval.Contains r)
    (zero : p.eval r = 0) :
    sign (p.eval e.cell.interval.lower) = f.leftSign ∧
    sign (p.eval e.cell.interval.upper) = f.rightSign := by
  have rGt : e.cell.interval.lower < r :=
    lt_of_le_of_ne inside.1 fun eq => e.lowerClear (eq ▸ zero)
  have rLt : r < e.cell.interval.upper :=
    lt_of_le_of_ne inside.2 fun eq => e.upperClear (eq.symm ▸ zero)
  let margin := min (r - e.cell.interval.lower) (e.cell.interval.upper - r)
  have marginPos : 0 < margin :=
    Fraction.Order.Basic.lt_min (sub_pos_direct rGt) (sub_pos_direct rLt)
  let eps := accuracyRadius (f.radiusSq e.cell.interval)
  let d := min (margin / 2) eps
  have halfPos : 0 < margin / 2 := Fraction.Order.Field.div_pos_direct marginPos (by decide : (0 : Rational) < 2)
  have dPos : 0 < d := Fraction.Order.Basic.lt_min halfPos (accuracyRadius_pos (f.radiusSq_pos e.cell.interval))
  have dLtMargin : d < margin :=
    (Fraction.Order.Basic.min_le_left _ _).trans_lt (Fraction.Order.Field.half_lt_self marginPos)
  have dLtL : d < r - e.cell.interval.lower := dLtMargin.trans_le (Fraction.Order.Basic.min_le_left _ _)
  have dLtU : d < e.cell.interval.upper - r := dLtMargin.trans_le (Fraction.Order.Basic.min_le_right _ _)
  have loLt : e.cell.interval.lower < r - d :=
    (show e.cell.interval.lower = r - (r - e.cell.interval.lower) by ring1).trans_lt (sub_lt_sub_left_direct dLtL r)
  have rSubLt : r - d < r := (sub_lt_sub_left_direct dPos r).trans_eq (by ring1)
  have rAddGt : r < r + d := (show r = r + 0 by rw [add_zero]).trans_lt (add_lt_add_left_direct dPos r)
  have hiGt : r + d < e.cell.interval.upper :=
    (add_lt_add_left_direct dLtU r).trans_eq (by ring1)
  let sub : Interval.Proper.Cell := ⟨⟨r - d, r + d, (rSubLt.trans rAddGt).le⟩, rSubLt.trans rAddGt⟩
  have fits : sub.interval.Refines e.cell.interval := ⟨loLt.le, hiGt.le⟩
  have root := RationalOrderedRoot.of_rational p rSubLt rAddGt zero
  obtain ⟨loSame, hiSame⟩ := e.signs_on_subcell sub fits root
  have dLeEps : d ≤ eps := Fraction.Order.Basic.min_le_right _ _
  have nearL : ((r - d) - r) ^ 2 < f.radiusSq e.cell.interval := by
    rw [show ((r - d) - r) ^ 2 = d ^ 2 by ring1]
    exact (pow_le_pow_direct dPos.le dLeEps 2).trans_lt (accuracyRadius_sq_lt (f.radiusSq_pos e.cell.interval))
  have nearU : ((r + d) - r) ^ 2 < f.radiusSq e.cell.interval := by
    rw [show (r + d) - r = d by ring1]
    exact (pow_le_pow_direct dPos.le dLeEps 2).trans_lt (accuracyRadius_sq_lt (f.radiusSq_pos e.cell.interval))
  have inL : e.cell.interval.Contains (r - d) := ⟨loLt.le, (rSubLt.trans rLt).le⟩
  have inU : e.cell.interval.Contains (r + d) := ⟨(rGt.trans rAddGt).le, hiGt.le⟩
  exact ⟨loSame.trans (f.sign_before e.cell.interval inside inL nearL rSubLt),
    hiSame.trans (f.sign_after e.cell.interval inside inU nearU rAddGt)⟩

/-- At a rational zero inside the cut, the algebraic event jump agrees with its rational cofactor jump. -/
theorem jump_eq_rational {r : Rational} (f : FactorAt p r) (inside : e.cell.interval.Contains r)
    (zero : p.eval r = 0) : e.jump = f.jump := by
  obtain ⟨lo, hi⟩ := e.signs_eq_rational f inside zero
  unfold jump FactorAt.jump
  rw [lo, hi]

set_option genInjectivity false in
/-- Outcome of one midpoint bisection step on an isolated algebraic event. -/
inductive BisectStep (e : AlgebraicEvent p) where
  /-- The midpoint itself is the exact rational root inside the cut. -/
  | exact (point : Rational)
      (inside : e.cell.interval.lower < point ∧ point < e.cell.interval.upper)
      (zero : p.eval point = 0)
  /-- One half-interval isolates the exact same root with halved width, order, and jump. -/
  | narrowed (event : AlgebraicEvent p)
      (refines : event.cell.interval.Refines e.cell.interval)
      (halfWidth : event.cell.interval.width = e.cell.interval.width / 2)
      (sameOrder : event.order = e.order)
      (sameJump : event.jump = e.jump)

constructive_injectivity BisectStep

/-- Bisect at the rational midpoint, preserving the algebraic order and spectral jump. -/
def bisect : BisectStep e := by
  cases e.toCut.bisect with
  | exact t inside zero => exact .exact t inside zero
  | cut child poly fits half =>
    have two : cellCount2 p child.cell = 2 := by rw [← show child.poly = p from poly]; exact child.singleton
    have reads := e.refine_readback child.cell fits two
    exact .narrowed (e.refine child.cell fits two) fits half reads.1 reads.2

end AlgebraicEvent

set_option genInjectivity false in
/-- The complete left-to-right list of distinct interior events and its signed sum. -/
structure AlgebraicInventory (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- Each list entry retains its own isolating cut and order. -/
  events : List (AlgebraicEvent p)
  /-- All listed cuts refine the original interval. -/
  refines : ∀ e ∈ events, e.cell.interval.Refines cell.interval
  /-- Successive open event intervals are disjoint and in increasing order. -/
  ordered : events.Pairwise fun a b => a.cell.interval.upper ≤ b.cell.interval.lower
  /-- Every exact interior root lies strictly in a listed cut, in its original field. -/
  covers : ∀ root : RationalOrderedRoot p cell.interval.lower cell.interval.upper, ∃ e ∈ events,
    root.order.Lt (root.embedding.ringMap.toFun e.cell.interval.lower) root.point ∧
    root.order.Lt root.point (root.embedding.ringMap.toFun e.cell.interval.upper)
  /-- Each distinct interior root contributes exactly two to the doubled Sturm count. -/
  count : cellCount2 p cell = (events.length : Int) + events.length
  /-- The event contributions telescope to the endpoint inertia drop. -/
  total : (events.map AlgebraicEvent.jump).sum =
    negativeInertia (sign (p.eval cell.interval.lower)) - negativeInertia (sign (p.eval cell.interval.upper))

constructive_injectivity AlgebraicInventory

namespace AlgebraicInventory

private def empty {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (zero : cellCount2 p cell = 0) : AlgebraicInventory p cell where
  events := []
  refines := fun _ m => nomatch m
  ordered := .nil
  covers := fun root => ((zero_iff_no_root cell lo hi).mp zero ⟨root⟩).elim
  count := zero
  total := by
    have same := sign_eq_of_count_zero cell.proper.le lo hi zero
    rw [same, Int.sub_self]; rfl

private def single {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (full : cellCount2 p cell = 2) : AlgebraicInventory p cell :=
  let event : AlgebraicEvent p := ⟨cell, lo, hi, full, multiplicity p cell.interval, rfl⟩
  { events := [event]
    refines := fun _ m => (Purelib.Data.List.Membership.mem_singleton.mp m) ▸ ⟨le_rfl, le_rfl⟩
    ordered := .cons (fun _ m => nomatch m) .nil
    covers := fun root => ⟨event, .head _, root.above, root.below⟩
    count := full
    total := Int.add_zero _ }

private def join {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (cut : EventPartition.Cut.SafeSplit (.constant 1) p cell) (clear : p.eval cut.cut ≠ 0)
    (left : AlgebraicInventory p cut.leftCell) (right : AlgebraicInventory p cut.rightCell) :
    AlgebraicInventory p cell where
  events := left.events ++ right.events
  refines e m := by
    rcases mem_append.mp m with ml | mr
    · have h := left.refines e ml
      exact ⟨h.1, h.2.trans cut.upperLt.le⟩
    · have h := right.refines e mr
      exact ⟨cut.lowerLt.le.trans h.1, h.2⟩
  ordered := pairwise_append left.ordered right.ordered (fun a ma b mb =>
    (left.refines a ma).2.trans (right.refines b mb).1)
  covers root := by
    rcases root.side_of_clear clear with before | after
    · let next : RationalOrderedRoot p cut.leftCell.interval.lower cut.leftCell.interval.upper :=
        { root with below := before }
      obtain ⟨e, m, inside⟩ := left.covers next
      exact ⟨e, mem_append.mpr (.inl m), inside⟩
    · let next : RationalOrderedRoot p cut.rightCell.interval.lower cut.rightCell.interval.upper :=
        { root with above := after }
      obtain ⟨e, m, inside⟩ := right.covers next
      exact ⟨e, mem_append.mpr (.inr m), inside⟩
  count := by
    have add : cellCount2 p cell = cellCount2 p cut.leftCell + cellCount2 p cut.rightCell :=
      sturmRootCount2_add p cell.interval.lower cut.cut cell.interval.upper
    rw [add, left.count, right.count, Purelib.Data.List.Append.length_append, Int.natCast_add]
    omega0
  total := by
    rw [Purelib.Data.List.Map.map_append, Purelib.Data.List.Fold.sum_append Purelib.Data.Int.Arithmetic.zero_add
      Purelib.Data.Int.Arithmetic.add_assoc, left.total, right.total]
    let a := negativeInertia (sign (p.eval cell.interval.lower))
    let b := negativeInertia (sign (p.eval cut.cut))
    let c := negativeInertia (sign (p.eval cell.interval.upper))
    change (a - b) + (b - c) = a - c
    omega0

/-- The endpoint variation already evaluated on this chain at this point. -/
private abbrev Reading (chain : List CoordinatePolynomial) (x : Rational) :=
  { n : Nat // n = endpointVariation2 chain x }

/-- Subdivide using the original reduced chain and the endpoint readings inherited from the parent. -/
private def visit {p : CoordinatePolynomial} (nz : p.isZero = false)
    (chain : List CoordinatePolynomial) (chain_eq : chain = reducedChain (Derivative.derivative p) p)
    (depth : Nat) (cell : Interval.Proper.Cell) (lower : Reading chain cell.interval.lower)
    (upper : Reading chain cell.interval.upper)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (bound : ∀ c ∈ (Subdivision.build (.constant 1) p nz depth cell).leaves,
      cellCount2 p c = 0 ∨ cellCount2 p c = 2) : AlgebraicInventory p cell :=
  let count := (lower.val : Int) - upper.val
  have reads : cellCount2 p cell = count := by
    dsimp only [count]
    rw [lower.property, upper.property, chain_eq]
    rfl
  if zero : count = 0 then empty cell lo hi (reads.trans zero)
  else if full : count = 2 then single cell lo hi (reads.trans full)
  else match depth with
    | 0 => ((bound cell (.head _)).elim (fun h => zero (reads.symm.trans h)) (fun h => full (reads.symm.trans h))).elim
    | n + 1 =>
      let cut := EventPartition.Cut.safeSplit (.constant 1) p nz cell
      let middle : Reading chain cut.cut := ⟨_, rfl⟩
      let clear := query_cut_clear nz cell
      join cut clear
        (visit nz chain chain_eq n cut.leftCell lower middle lo clear (fun c m => bound c (mem_append.mpr (.inl m))))
        (visit nz chain chain_eq n cut.rightCell middle upper clear hi (fun c m => bound c (mem_append.mpr (.inr m))))

/-- Summing the changes of any integer reading over the ordered cuts gives its endpoint drop,
provided the reading agrees across regular intervals with zero Sturm count. -/
theorem sum_drops {p : CoordinatePolynomial} {cell : Interval.Proper.Cell} (inv : AlgebraicInventory p cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) (reading : Rational → Int)
    (constant : ∀ {a b}, a ≤ b → p.eval a ≠ 0 → p.eval b ≠ 0 → Basic.sturmRootCount2 p a b = 0 →
      reading a = reading b) :
    (inv.events.map (fun e => reading e.cell.interval.lower - reading e.cell.interval.upper)).sum =
      reading cell.interval.lower - reading cell.interval.upper := by
  let drop := fun (e : AlgebraicEvent p) => reading e.cell.interval.lower - reading e.cell.interval.upper
  have tally (es : List (AlgebraicEvent p))
      (ordered : es.Pairwise fun a b => a.cell.interval.upper ≤ b.cell.interval.lower)
      {a b : Rational} (ab : a ≤ b) (ca : p.eval a ≠ 0) (cb : p.eval b ≠ 0)
      (fits : ∀ e ∈ es, a ≤ e.cell.interval.lower ∧ e.cell.interval.upper ≤ b) :
      (es.length : Int) + es.length ≤ Basic.sturmRootCount2 p a b ∧
        (Basic.sturmRootCount2 p a b = (es.length : Int) + es.length →
          (es.map drop).sum = reading a - reading b) := by
    induction ordered generalizing a with
    | nil =>
      obtain ⟨k, cnt, _⟩ := count_and_sign ab ca cb
      change 0 ≤ Basic.sturmRootCount2 p a b ∧ (Basic.sturmRootCount2 p a b = 0 → 0 = reading a - reading b)
      exact ⟨by omega0, fun zero => (constant ab ca cb zero) ▸ (Int.sub_self _).symm⟩
    | @cons e rest separated _ ih =>
      have extent := fits e (.head _)
      obtain ⟨k, gap, _⟩ := count_and_sign extent.1 ca e.lowerClear
      obtain ⟨lower, read⟩ := ih extent.2 e.upperClear (fun f m => ⟨separated f m, (fits f (.tail e m)).2⟩)
      have split := sturmRootCount2_add p a e.cell.interval.lower b
      rw [sturmRootCount2_add p e.cell.interval.lower e.cell.interval.upper b] at split
      have single := e.singleton
      change Basic.sturmRootCount2 p e.cell.interval.lower e.cell.interval.upper = 2 at single
      rw [single] at split
      change ((rest.length + 1 : Nat) : Int) + (rest.length + 1 : Nat) ≤ _ ∧
        (_ = ((rest.length + 1 : Nat) : Int) + (rest.length + 1 : Nat) →
          drop e + (rest.map drop).sum = reading a - reading b)
      refine ⟨by omega0, fun tight => ?_⟩
      have left := constant extent.1 ca e.lowerClear (by omega0)
      have right := read (by omega0)
      dsimp only [drop] at *
      omega0
  exact (tally inv.events inv.ordered cell.proper.le lo hi inv.refines).2 inv.count

/-- The inventory is empty precisely when the doubled Sturm count is zero. -/
theorem events_empty_iff {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (inv : AlgebraicInventory p cell) : inv.events = [] ↔ cellCount2 p cell = 0 := by
  have cnt := inv.count
  cases eq : inv.events with
  | nil =>
    rw [eq] at cnt
    exact ⟨fun _ => cnt, fun _ => rfl⟩
  | cons _ _ =>
    rw [eq] at cnt
    constructor
    · intro h
      cases h
    · intro z
      change cellCount2 p cell = (_ + 1 : Nat) + (_ + 1 : Nat) at cnt
      exfalso
      omega0

/-- Because event cuts are strictly ordered and open-disjoint, each interior root lies in a unique listed event. -/
theorem covers_unique {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (inv : AlgebraicInventory p cell)
    (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper)
    {e₁ e₂ : AlgebraicEvent p} (m₁ : e₁ ∈ inv.events) (m₂ : e₂ ∈ inv.events)
    (in₁ : root.order.Lt (root.embedding.ringMap.toFun e₁.cell.interval.lower) root.point ∧
      root.order.Lt root.point (root.embedding.ringMap.toFun e₁.cell.interval.upper))
    (in₂ : root.order.Lt (root.embedding.ringMap.toFun e₂.cell.interval.lower) root.point ∧
      root.order.Lt root.point (root.embedding.ringMap.toFun e₂.cell.interval.upper)) :
    e₁ = e₂ := by
  have disjoint {a b : AlgebraicEvent p} (le : a.cell.interval.upper ≤ b.cell.interval.lower)
      (inA : root.order.Lt root.point (root.embedding.ringMap.toFun a.cell.interval.upper))
      (inB : root.order.Lt (root.embedding.ringMap.toFun b.cell.interval.lower) root.point) : False := by
    have leEmb := root.embedding.le
      ((Purelib.Algebra.Galois.ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr le)
    have ltSelf := root.order.lt_trans (root.order.lt_of_lt_of_le inA leEmb) inB
    change root.order.Pos (root.point - root.point) at ltSelf
    rw [sub_self] at ltSelf
    exact root.order.not_pos_zero ltSelf
  suffices go : ∀ (es : List (AlgebraicEvent p)),
      es.Pairwise (fun a b => a.cell.interval.upper ≤ b.cell.interval.lower) →
      e₁ ∈ es → e₂ ∈ es → e₁ = e₂ from go inv.events inv.ordered m₁ m₂
  intro es ord
  induction ord with
  | nil => intro h; cases h
  | @cons a rest sep _ ih =>
    intro h₁ h₂
    cases h₁ with
    | head =>
      cases h₂ with
      | head => rfl
      | tail _ m₂' => exact (disjoint (sep e₂ m₂') in₁.2 in₂.1).elim
    | tail _ m₁' =>
      cases h₂ with
      | head => exact (disjoint (sep e₁ m₁') in₂.2 in₁.1).elim
      | tail _ m₂' => exact ih m₁' m₂'

/-- If every isolated interior root has even order (tangency), the net signed jump vanishes and the
outer endpoint signs agree. -/
theorem even_orders_zero_flow {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (inv : AlgebraicInventory p cell) (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (allEven : ∀ e ∈ inv.events, e.order % 2 = 0) :
    (inv.events.map AlgebraicEvent.jump).sum = 0 ∧
      sign (p.eval cell.interval.lower) = sign (p.eval cell.interval.upper) := by
  have sumZero : (inv.events.map AlgebraicEvent.jump).sum = 0 := by
    suffices go : ∀ (es : List (AlgebraicEvent p)), (∀ e ∈ es, e.order % 2 = 0) →
        (es.map AlgebraicEvent.jump).sum = 0 from go inv.events allEven
    intro es
    induction es with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro h
      rw [List.map_cons, List.sum_cons, a.jump_eq_zero_iff.mpr (h a (.head _)),
        ih (fun e m => h e (.tail _ m))]
      rfl
  have drop := inv.total
  rw [sumZero] at drop
  refine ⟨sumZero, ?_⟩
  rcases AlgebraicEvent.sign_unit_of_ne_zero lo with sl | sl <;>
    rcases AlgebraicEvent.sign_unit_of_ne_zero hi with su | su <;>
    rw [sl, su] at drop ⊢ <;> (exfalso; revert drop; decide)

end AlgebraicInventory

/-- Isolate all scalar crossings from rational coefficients and regular endpoints.
Subdivision stops at empty and singleton cuts; the computed depth suffices even for repeated zeros. -/
def algebraicInventory (p : CoordinatePolynomial) (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) : AlgebraicInventory p cell :=
  let nz := DensePolynomial.isZero_false_of_eval_ne lo
  let chain := reducedChain (Derivative.derivative p) p
  AlgebraicInventory.visit nz chain rfl (isolationDepth p nz cell) cell ⟨_, rfl⟩ ⟨_, rfl⟩ lo hi
    fun c m => ((resolved cell lo hi (Nat.le_refl _) c m).imp And.left And.left)

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
