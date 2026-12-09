module

public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Polynomial.Dense.Rational.Linear.Translated
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Index
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Residue
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite two-sided rational isolation of a known rational polynomial root. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Algebra.Galois
open ArchimedeanOrderedField (rationalArchimedeanOrderedField_lt_iff)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex

set_option genInjectivity false in
/-- A positive rational radius isolating the center from every other root in any ordered realization. -/
structure RationalRootNeighborhood (p : CoordinatePolynomial) (center limit : Rational) where
  /-- Radius of the two-sided open isolating interval. -/
  radius : Rational
  /-- The interval is nonempty on each side. -/
  positive : 0 < radius
  /-- Its radius respects the requested margin. -/
  belowLimit : radius < limit
  /-- Every ordered realization inside the interval has precisely the given rational value. -/
  unique : ∀ root : RationalOrderedRoot p (center - radius) (center + radius),
    root.point = root.embedding.ringMap.toFun center

constructive_injectivity RationalRootNeighborhood

/-- Compute a separating radius for a rational root of any nonzero polynomial, retaining multiplicities.

The reduced logarithmic derivative has the same distinct poles as the original polynomial.
Its Bézout certificates give one explicit separation width on the surrounding rational interval. -/
def rationalRootNeighborhood (p : CoordinatePolynomial) (nz : p.isZero = false) (center limit : Rational)
    (zero : p.eval center = 0) (positive : 0 < limit) : RationalRootNeighborhood p center limit := by
  have leftOf (x : Rational) {a : Rational} (ha : 0 < a) : x - a < x :=
    (sub_lt_sub_left_direct ha x).trans_eq (by ring1)
  have rightOf (x : Rational) {a : Rational} (ha : 0 < a) : x < x + a :=
    (add_zero x).symm.trans_lt (add_lt_add_left_direct ha x)
  let ambient : Interval.Bounds := ⟨center - limit, center + limit, ((leftOf _ positive).trans (rightOf _ positive)).le⟩
  let numerator := Purelib.Polynomial.Dense.Rational.Pair.Reduction.reducedPairCoprime (Derivative.derivative p) p
  let denominator := weightedDenominatorCoprime (derivative_eval_eq_unit_query p) nz
  let width := poleWidth numerator denominator (poleRadius ambient)
  have wp : 0 < width := poleWidth_pos _ _ (poleRadius_nonneg ambient)
  let m := min width limit
  have mp : 0 < m := Fraction.Order.Basic.lt_min wp positive
  let r := (m / 2) / 2
  have halfPos := Fraction.Order.Field.div_pos_direct mp (by decide : (0 : Rational) < 2)
  have rp : 0 < r := Fraction.Order.Field.div_pos_direct halfPos (by decide)
  have halfLt := Fraction.Order.Field.half_lt_self mp
  have small : r < limit := ((Fraction.Order.Field.half_lt_self halfPos).trans halfLt).trans_le
    (Fraction.Order.Basic.min_le_right _ _)
  refine ⟨r, rp, small, fun root => ?_⟩
  let c : Interval.Bounds := ⟨center - r, center + r, ((leftOf _ rp).trans (rightOf _ rp)).le⟩
  have fits : c.Refines ambient := ⟨(sub_lt_sub_left_direct small center).le, (add_lt_add_left_direct small center).le⟩
  have narrow : c.width < width := by
    change (center + r) - (center - r) < width
    exact (show center + r - (center - r) = r * 2 by ring1).trans_lt
      ((Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)).trans_lt
        (halfLt.trans_le (Fraction.Order.Basic.min_le_left _ _)))
  let φ := root.embedding.ringMap
  have pole {x} (hx : evalPolyRing φ p x = 0) :=
    (reducedDerivative_residue_at root.order.charZero φ nz hx)
  obtain ⟨_, _, _, _, atRoot, _⟩ := pole root.is_root
  obtain ⟨_, _, _, _, atCenter, _⟩ :=
    pole ((evalPolyRing_at_scalar_zero_iff φ root.embedding_injective p center).mpr zero)
  exact (pole_unique (root.of_equation atRoot) fits numerator denominator narrow (φ.toFun center) atCenter
    (root.embedding.lt ((rationalArchimedeanOrderedField_lt_iff _ _).mpr (leftOf _ rp)))
    (root.embedding.lt ((rationalArchimedeanOrderedField_lt_iff _ _).mpr (rightOf _ rp)))).symm

namespace RationalRootNeighborhood

variable {p : CoordinatePolynomial} {c limit : Rational} (w : RationalRootNeighborhood p c limit)

/-- There are no other roots strictly to the right of the center within the computed radius. -/
theorem right_empty : ¬ Nonempty (RationalOrderedRoot p c (c + w.radius)) := by
  rintro ⟨root⟩
  have lo : c - w.radius ≤ c := ((sub_lt_sub_left_direct w.positive c).trans_eq (by ring1)).le
  have same := w.unique (root.widen lo le_rfl)
  exact root.ne_endpoints.1 same

/-- There are no other roots strictly to the left of the center within the computed radius. -/
theorem left_empty : ¬ Nonempty (RationalOrderedRoot p (c - w.radius) c) := by
  rintro ⟨root⟩
  have hi : c ≤ c + w.radius := ((add_zero c).symm.trans_lt (add_lt_add_left_direct w.positive c)).le
  have same := w.unique (root.widen le_rfl hi)
  exact root.ne_endpoints.2 same

end RationalRootNeighborhood

open Purelib.Polynomial.Dense.Rational.Linear.Translated
  (affineVariable affineVariable_eval affineVariable_isZero_false)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Every nonzero polynomial has a punctured rational neighborhood of a rational parameter
which is empty of roots in all ordered realizations, even when the parameter itself is regular. -/
theorem exists_punctured_radius (p : CoordinatePolynomial) (nz : p.isZero = false) (a : Rational) :
    ∃ d : Rational, 0 < d ∧ ¬ Nonempty (RationalOrderedRoot p (a - d) a) ∧
      ¬ Nonempty (RationalOrderedRoot p a (a + d)) := by
  let linear := affineVariable a
  let q := p * linear
  have nonzero := DensePolynomial.isZero_mul_eq_false nz (affineVariable_isZero_false a)
  have atCenter : q.eval a = 0 := by
    rw [show q = p * affineVariable a from rfl,
      DensePolynomial.eval_mul, affineVariable_eval, sub_self, mul_zero]
  let w := rationalRootNeighborhood q nonzero a 1 atCenter (by decide)
  have liftRoot {l u : Fraction.Rational} (root : RationalOrderedRoot p l u) : RationalOrderedRoot q l u :=
    root.of_equation ((evalPolyRing_mul charZero_rational root.embedding.ringMap p linear root.point).trans
      ((congrArg (· * _) root.is_root).trans (zero_mul _)))
  exact ⟨w.radius, w.positive, fun ⟨root⟩ => w.left_empty ⟨liftRoot root⟩,
    fun ⟨root⟩ => w.right_empty ⟨liftRoot root⟩⟩
set_option genInjectivity false in
/-- A regular-endpoint subcell retaining every strict interior root in its original ordered field. -/
structure RegularInterior (p : CoordinatePolynomial) (outer : Interval.Proper.Cell) where
  /-- The retained subcell. -/
  cell : Interval.Proper.Cell
  /-- The subcell lies inside the original bounds. -/
  fits : cell.interval.Refines outer.interval
  /-- Its lower endpoint is regular. -/
  lowerClear : p.eval cell.interval.lower ≠ 0
  /-- Its upper endpoint is regular. -/
  upperClear : p.eval cell.interval.upper ≠ 0
  /-- Regular original lower endpoints are retained unchanged. -/
  lower_of_regular : p.eval outer.interval.lower ≠ 0 → cell.interval.lower = outer.interval.lower
  /-- Regular original upper endpoints are retained unchanged. -/
  upper_of_regular : p.eval outer.interval.upper ≠ 0 → cell.interval.upper = outer.interval.upper
  /-- Every strict interior root remains strictly between the two new endpoints. -/
  covers : ∀ root : RationalOrderedRoot p outer.interval.lower outer.interval.upper,
    root.order.Lt (root.embedding.ringMap.toFun cell.interval.lower) root.point ∧
    root.order.Lt root.point (root.embedding.ringMap.toFun cell.interval.upper)

constructive_injectivity RegularInterior

private theorem empty_repeated (p : CoordinatePolynomial) (x : Rational) : ¬ Nonempty (RationalOrderedRoot p x x) := by
  rintro ⟨root⟩
  have impossible := root.order.lt_trans root.above root.below
  exact root.order.pos_ne_zero impossible (sub_self _)

/-- Retain regular outer endpoints and move singular ones by less than half their isolation radius.

The two inward samples lie on opposite sides of the original midpoint, even when no interior events occur. -/
def regularInterior (p : CoordinatePolynomial) (nz : p.isZero = false) (outer : Interval.Proper.Cell) :
    RegularInterior p outer := by
  let l := outer.interval.lower
  let u := outer.interval.upper
  let m := Interval.Bisection.midpoint outer.interval
  have lm : l < m := Interval.Bisection.lower_lt_midpoint _ outer.proper
  have mu : m < u := Interval.Bisection.midpoint_lt_upper _ outer.proper
  let lower : {t : Rational // l ≤ t ∧ t < m ∧ p.eval t ≠ 0 ∧ (p.eval l ≠ 0 → t = l) ∧
      ¬ Nonempty (RationalOrderedRoot p l t)} := by
    if z : p.eval l = 0 then
      let w := rationalRootNeighborhood p nz l (m - l) z (sub_pos_direct lm)
      let eps := w.radius / 2
      have ep : 0 < eps := Fraction.Order.Field.div_pos_direct w.positive (by decide)
      have ltR := Fraction.Order.Field.half_lt_self w.positive
      have ltT : l < l + eps := (add_zero l).symm.trans_lt (add_lt_add_left_direct ep l)
      have inside : l + eps < l + w.radius := add_lt_add_left_direct ltR l
      refine ⟨l + eps, ltT.le, (add_lt_add_left_direct (ltR.trans w.belowLimit) l).trans_eq (by ring1),
        fun zero => w.right_empty ⟨RationalOrderedRoot.of_rational p ltT inside zero⟩,
        fun clear => (clear z).elim, ?_⟩
      exact fun ⟨root⟩ => w.right_empty ⟨root.widen le_rfl inside.le⟩
    else exact ⟨l, le_rfl, lm, z, fun _ => rfl, empty_repeated p l⟩
  let upper : {t : Rational // m < t ∧ t ≤ u ∧ p.eval t ≠ 0 ∧ (p.eval u ≠ 0 → t = u) ∧
      ¬ Nonempty (RationalOrderedRoot p t u)} := by
    if z : p.eval u = 0 then
      let w := rationalRootNeighborhood p nz u (u - m) z (sub_pos_direct mu)
      let eps := w.radius / 2
      have ep : 0 < eps := Fraction.Order.Field.div_pos_direct w.positive (by decide)
      have ltR := Fraction.Order.Field.half_lt_self w.positive
      have ltT : u - eps < u := (sub_lt_sub_left_direct ep u).trans_eq (by ring1)
      have inside : u - w.radius < u - eps := sub_lt_sub_left_direct ltR u
      refine ⟨u - eps, (show m = u - (u - m) by ring1).trans_lt (sub_lt_sub_left_direct (ltR.trans w.belowLimit) u),
        ltT.le, fun zero => w.left_empty ⟨RationalOrderedRoot.of_rational p inside ltT zero⟩,
        fun clear => (clear z).elim, ?_⟩
      exact fun ⟨root⟩ => w.left_empty ⟨root.widen inside.le le_rfl⟩
    else exact ⟨u, mu, le_rfl, z, fun _ => rfl, empty_repeated p u⟩
  have proper := lower.property.2.1.trans upper.property.1
  refine ⟨⟨⟨lower.val, upper.val, proper.le⟩, proper⟩, ⟨lower.property.1, upper.property.2.1⟩,
    lower.property.2.2.1, upper.property.2.2.1, lower.property.2.2.2.1, upper.property.2.2.2.1, fun root => ?_⟩
  exact ⟨(root.side_of_clear lower.property.2.2.1).resolve_left (fun lt =>
    lower.property.2.2.2.2 ⟨{root with below := lt}⟩),
    (root.side_of_clear upper.property.2.2.1).resolve_right (fun lt =>
    upper.property.2.2.2.2 ⟨{root with above := lt}⟩)⟩

namespace RegularInterior

variable {p : CoordinatePolynomial} {outer : Interval.Proper.Cell} (r : RegularInterior p outer)

/-- Every point strictly inside the original lower boundary and up to the first retained endpoint
is regular, and the remaining gap to that endpoint has zero Sturm count. -/
theorem lower_gap {t : Rational} (above : outer.interval.lower < t) (below : t ≤ r.cell.interval.lower) :
    p.eval t ≠ 0 ∧ Basic.sturmRootCount2 p t r.cell.interval.lower = 0 := by
  have ltEnd := (below.trans_lt r.cell.proper).trans_le r.fits.2
  have clear (zero : p.eval t = 0) : False := by
    let root := RationalOrderedRoot.of_rational p above ltEnd zero
    have inside := (r.covers root).1
    rw [show root.point = _ from RationalOrderedRoot.of_rational_point p above ltEnd zero] at inside
    exact (not_lt_of_ge below) ((rationalArchimedeanOrderedField_lt_iff _ _).mp ((root.embedding.lt_iff _ _).mp inside))
  refine ⟨clear, ?_⟩
  by_cases same : t = r.cell.interval.lower
  · rw [same, Basic.sturmRootCount2_refl]
  · apply (zero_iff_no_root ⟨⟨t, r.cell.interval.lower, below⟩, lt_of_le_of_ne below same⟩ clear r.lowerClear).mpr
    rintro ⟨root⟩
    have ins := (r.covers (root.widen above.le (r.cell.proper.le.trans r.fits.2))).1
    exact root.order.pos_ne_zero (root.order.lt_trans root.below ins) (sub_self _)

/-- The corresponding inward gap at the original upper boundary is regular and has zero count. -/
theorem upper_gap {t : Rational} (above : r.cell.interval.upper ≤ t) (below : t < outer.interval.upper) :
    p.eval t ≠ 0 ∧ Basic.sturmRootCount2 p r.cell.interval.upper t = 0 := by
  have ltStart := (r.fits.1.trans_lt r.cell.proper).trans_le above
  have clear (zero : p.eval t = 0) : False := by
    let root := RationalOrderedRoot.of_rational p ltStart below zero
    have inside := (r.covers root).2
    rw [show root.point = _ from RationalOrderedRoot.of_rational_point p ltStart below zero] at inside
    exact (not_lt_of_ge above) ((rationalArchimedeanOrderedField_lt_iff _ _).mp ((root.embedding.lt_iff _ _).mp inside))
  refine ⟨clear, ?_⟩
  by_cases same : r.cell.interval.upper = t
  · rw [same, Basic.sturmRootCount2_refl]
  · apply (zero_iff_no_root ⟨⟨r.cell.interval.upper, t, above⟩, lt_of_le_of_ne above same⟩ r.upperClear clear).mpr
    rintro ⟨root⟩
    have ins := (r.covers (root.widen (r.fits.1.trans r.cell.proper.le) below.le)).2
    exact root.order.pos_ne_zero (root.order.lt_trans root.above ins) (sub_self _)

/-- Any regular subcut retaining all the same interior parameters counts exactly the same distinct roots. -/
theorem count_eq_of_covers (c : Interval.Proper.Cell) (fits : c.interval.Refines outer.interval)
    (lc : p.eval c.interval.lower ≠ 0) (uc : p.eval c.interval.upper ≠ 0)
    (covers : ∀ s : RationalOrderedRoot p outer.interval.lower outer.interval.upper,
      s.order.Lt (s.embedding.ringMap.toFun c.interval.lower) s.point ∧
      s.order.Lt s.point (s.embedding.ringMap.toFun c.interval.upper)) :
    Basic.cellCount2 p r.cell = Basic.cellCount2 p c := by
  have gap {a b : Rational} (ac : p.eval a ≠ 0) (bc : p.eval b ≠ 0)
      (ab : ∀ s : RationalOrderedRoot p a b, False) (ba : ∀ s : RationalOrderedRoot p b a, False) :
      Basic.sturmRootCount2 p a b = 0 := by
    rcases lt_trichotomy a b with lt | eq | gt
    · exact (zero_iff_no_root ⟨⟨a, b, lt.le⟩, lt⟩ ac bc).mpr (fun ⟨s⟩ => ab s)
    · rw [eq, Basic.sturmRootCount2_refl]
    · have empty : Basic.sturmRootCount2 p b a = 0 :=
        (zero_iff_no_root ⟨⟨b, a, gt.le⟩, gt⟩ bc ac).mpr (fun ⟨s⟩ => ba s)
      rw [Basic.sturmRootCount2_reverse, empty]
      rfl
  have low := gap r.lowerClear lc (fun s => by
    have ok := (covers (s.widen r.fits.1 (c.proper.le.trans fits.2))).1
    exact s.order.pos_ne_zero (s.order.lt_trans s.below ok) (sub_self _)) (fun s => by
    have ok := (r.covers (s.widen fits.1 (r.cell.proper.le.trans r.fits.2))).1
    exact s.order.pos_ne_zero (s.order.lt_trans s.below ok) (sub_self _))
  have high := gap uc r.upperClear (fun s => by
    have ok := (covers (s.widen (fits.1.trans c.proper.le) r.fits.2)).2
    exact s.order.pos_ne_zero (s.order.lt_trans s.above ok) (sub_self _)) (fun s => by
    have ok := (r.covers (s.widen (r.fits.1.trans r.cell.proper.le) fits.2)).2
    exact s.order.pos_ne_zero (s.order.lt_trans s.above ok) (sub_self _))
  change Basic.sturmRootCount2 p r.cell.interval.lower r.cell.interval.upper =
    Basic.sturmRootCount2 p c.interval.lower c.interval.upper
  rw [Basic.sturmRootCount2_add _ _ c.interval.lower _, low, Int.zero_add,
    Basic.sturmRootCount2_add _ c.interval.lower c.interval.upper r.cell.interval.upper, high, Int.add_zero]

end RegularInterior

end Purelib.RootIsolation.Sturm.Count

end
