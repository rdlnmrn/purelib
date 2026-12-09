module

public import Purelib.RootIsolation.Sturm.Count.Multiplicity
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski
import Purelib.RootIsolation.Sturm.Count.Localization
import Purelib.RootIsolation.Sturm.Count.Singleton
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite rational singleton cuts, exact root signs, and midpoint refinement. -/

public section

namespace Purelib.RootIsolation.Sturm.Cut

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Count.Basic (cellCount2 sturmRootCount2 sturmRootCount2_add)

set_option genInjectivity false in
/-- A polynomial and a regular rational interval containing one distinct root. -/
structure SingletonCut where
  /-- Polynomial defining the root. -/
  poly : CoordinatePolynomial
  /-- Proper isolating interval. -/
  cell : Interval.Proper.Cell
  /-- The lower endpoint is regular. -/
  lowerClear : poly.eval cell.interval.lower ≠ 0
  /-- The upper endpoint is regular. -/
  upperClear : poly.eval cell.interval.upper ≠ 0
  /-- The doubled Sturm count is two. -/
  singleton : cellCount2 poly cell = 2

constructive_injectivity SingletonCut

namespace SingletonCut

variable (c : SingletonCut)

/-- An exact realization in an explicit finite ordered extension. -/
abbrev Root := RationalOrderedRoot c.poly c.cell.interval.lower c.cell.interval.upper

/-- Every certified singleton has a realization. -/
theorem inhabited : Nonempty c.Root :=
  (Count.singleton_inhabited c.cell c.singleton (.inl c.lowerClear)).2.2

/-- Multiplicity of the isolated root of the defining polynomial. -/
def multiplicity : Nat := Count.multiplicity c.poly c.cell.interval

/-- Exact linear-factor multiplicity in each realization. -/
theorem multiplicity_spec (r : c.Root) : 0 < c.multiplicity ∧ c.multiplicity ≤ c.poly.natDegree ∧
    HasRootOrder (Map.map r.embedding.ringMap.toFun c.poly) r.point c.multiplicity :=
  Count.multiplicity_spec _ c.singleton (.inl c.lowerClear) r

/-- The isolated multiplicity is strictly positive and bounded by the defining degree. -/
theorem multiplicity_bounds : 0 < c.multiplicity ∧ c.multiplicity ≤ c.poly.natDegree := by
  obtain ⟨r⟩ := c.inhabited
  have spec := c.multiplicity_spec r
  exact ⟨spec.1, spec.2.1⟩

/-- The finite Sturm–Tarski query determines the sign at the isolated root. -/
def evalSign (q : CoordinatePolynomial) : RootSign :=
  let index := signQuery2 c.poly q c.cell.interval
  if index = 2 then .positive else if index = -2 then .negative else .zero

/-- The computed sign holds at every realization, including zeros shared with the defining polynomial. -/
theorem evalSign_spec (q : CoordinatePolynomial) (r : c.Root) : RootSign.HoldsAtRoot (c.evalSign q) q r := by
  obtain ⟨⟨w, s, cert, holds⟩, allRoots⟩ := RootSign.singleton_read (queried := q) c.cell.interval
    c.singleton (.inl c.lowerClear)
  have agrees : c.evalSign q = s := by
    unfold evalSign
    rw [cert.query_eq]
    cases s <;> decide
  rw [agrees]
  have query := cert.query_eq
  have posNeg := allRoots r
  rcases r.order.trichotomy (evalPolyRing r.embedding.ringMap q r.point) with zero | pos | neg
  · cases s with
    | zero => exact zero
    | positive => exact (Count.regular_at_other_realization c.singleton (.inl c.lowerClear) w r
        (w.order.pos_ne_zero holds) zero).elim
    | negative =>
      have regular (eq : evalPolyRing w.embedding.ringMap q w.point = 0) : False :=
        w.order.pos_ne_zero holds (by rw [eq, neg_zero])
      exact (Count.regular_at_other_realization c.singleton (.inl c.lowerClear) w r regular zero).elim
  · have eq := RootSign.doubled_injective (second := .positive) (query.symm.trans (posNeg.1 pos))
    exact eq ▸ pos
  · have eq := RootSign.doubled_injective (second := .negative) (query.symm.trans (posNeg.2 neg))
    exact eq ▸ neg

/-- The query returns zero precisely when the polynomial vanishes at the given realization. -/
theorem evalSign_eq_zero_iff (q : CoordinatePolynomial) (r : c.Root) :
    c.evalSign q = .zero ↔ evalPolyRing r.embedding.ringMap q r.point = 0 := by
  have holds := c.evalSign_spec q r
  cases h : c.evalSign q <;> rw [h] at holds
  · exact ⟨(fun e => nomatch e), fun eq => (r.order.pos_ne_zero holds (by rw [eq, neg_zero])).elim⟩
  · exact ⟨fun _ => holds, fun _ => rfl⟩
  · exact ⟨(fun e => nomatch e), fun eq => (r.order.pos_ne_zero holds eq).elim⟩

/-- A positive query is equivalent to strict positivity at any specified realization. -/
theorem evalSign_positive_iff (q : CoordinatePolynomial) (r : c.Root) :
    c.evalSign q = .positive ↔ r.order.Pos (evalPolyRing r.embedding.ringMap q r.point) := by
  have holds := c.evalSign_spec q r
  cases h : c.evalSign q <;> rw [h] at holds
  · exact ⟨(fun e => nomatch e), fun pos => (r.order.not_pos_neg_of_pos pos holds).elim⟩
  · exact ⟨(fun e => nomatch e), fun pos => (r.order.pos_ne_zero pos holds).elim⟩
  · exact ⟨fun _ => holds, fun _ => rfl⟩

/-- A negative query is equivalent to strict negativity at any specified realization. -/
theorem evalSign_negative_iff (q : CoordinatePolynomial) (r : c.Root) :
    c.evalSign q = .negative ↔ r.order.Pos (-evalPolyRing r.embedding.ringMap q r.point) := by
  have holds := c.evalSign_spec q r
  cases h : c.evalSign q <;> rw [h] at holds
  · exact ⟨fun _ => holds, fun _ => rfl⟩
  · exact ⟨(fun e => nomatch e), fun neg => (r.order.pos_ne_zero neg (by rw [holds, neg_zero])).elim⟩
  · exact ⟨(fun e => nomatch e), fun neg => (r.order.not_pos_neg_of_pos holds neg).elim⟩

/-- Compare the root with a rational coordinate, using one partial Sturm count for a regular interior probe. -/
def compareRat (t : Rational) : Ordering :=
  if t ≤ c.cell.interval.lower then .gt else if c.cell.interval.upper ≤ t then .lt
  else if c.poly.eval t = 0 then .eq
  else if sturmRootCount2 c.poly c.cell.interval.lower t = 2 then .lt else .gt

/-- Coordinate comparison gives the exact order in every realization. -/
theorem compareRat_spec (t : Rational) (r : c.Root) :
    match c.compareRat t with
    | .lt => r.order.Lt r.point (r.embedding.ringMap.toFun t)
    | .eq => r.point = r.embedding.ringMap.toFun t
    | .gt => r.order.Lt (r.embedding.ringMap.toFun t) r.point := by
  have mapLe {a b : Rational} (h : a ≤ b) := r.embedding.le
    ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr h)
  unfold compareRat
  by_cases lo : t ≤ c.cell.interval.lower
  · rw [ite_eq_left lo]
    exact r.order.lt_of_le_of_lt (mapLe lo) r.above
  · rw [ite_eq_right lo]
    by_cases hi : c.cell.interval.upper ≤ t
    · rw [ite_eq_left hi]
      exact r.order.lt_of_lt_of_le r.below (mapLe hi)
    · rw [ite_eq_right hi]
      have lower := lt_of_not_ge lo
      have upper := lt_of_not_ge hi
      by_cases zero : c.poly.eval t = 0
      · rw [ite_eq_left zero]
        exact (Count.scalar_root_eq c.singleton (.inl c.lowerClear) r ⟨lower.le, upper.le⟩ zero).symm
      · rw [ite_eq_right zero]
        let left : Interval.Proper.Cell := ⟨⟨_, t, lower.le⟩, lower⟩
        let right : Interval.Proper.Cell := ⟨⟨t, _, upper.le⟩, upper⟩
        rcases r.side_of_clear zero with before | after
        · let x : RationalOrderedRoot c.poly left.interval.lower left.interval.upper := { r with below := before }
          have full := Count.singleton_subcell (c := left) c.singleton (.inl c.lowerClear) ⟨le_rfl, upper.le⟩ x
          have two : sturmRootCount2 c.poly c.cell.interval.lower t = 2 := full.2.2.1
          rw [ite_eq_left two]
          exact before
        · let x : RationalOrderedRoot c.poly right.interval.lower right.interval.upper := { r with above := after }
          have full := Count.singleton_subcell (c := right) c.singleton (.inl c.lowerClear) ⟨lower.le, le_rfl⟩ x
          have empty : sturmRootCount2 c.poly c.cell.interval.lower t = 0 := full.2.2.2.1
          rw [empty, ite_eq_right (by decide : ¬ (0 : Int) = 2)]
          exact after

set_option genInjectivity false in
/-- A finite refinement either finds an exact rational zero or certifies a requested width property. -/
inductive Refinement (c : SingletonCut) (size : Rational → Prop) where
  /-- An exact rational zero strictly inside the original cut. -/
  | exact (point : Rational) (inside : c.cell.interval.lower < point ∧ point < c.cell.interval.upper)
      (zero : c.poly.eval point = 0)
  /-- A nested cut for the original polynomial with the required width. -/
  | cut (refined : SingletonCut) (samePoly : refined.poly = c.poly)
      (fits : refined.cell.interval.Refines c.cell.interval) (width : size refined.cell.interval.width)

constructive_injectivity Refinement

/-- Midpoint subdivision finds a rational zero or halves the isolating interval. -/
def bisect : Refinement c (· = c.cell.interval.width / 2) := by
  let m := Interval.Bisection.midpoint c.cell.interval
  have lo := Interval.Bisection.lower_lt_midpoint _ c.cell.proper
  have hi := Interval.Bisection.midpoint_lt_upper _ c.cell.proper
  if zero : c.poly.eval m = 0 then exact .exact m ⟨lo, hi⟩ zero
  else
    let left : Interval.Proper.Cell := ⟨Interval.Bisection.leftHalf c.cell.interval, lo⟩
    let right : Interval.Proper.Cell := ⟨Interval.Bisection.rightHalf c.cell.interval, hi⟩
    have fitsL : left.interval.Refines c.cell.interval := ⟨le_rfl, hi.le⟩
    have fitsR : right.interval.Refines c.cell.interval := ⟨lo.le, le_rfl⟩
    if two : cellCount2 c.poly left = 2 then
      exact .cut ⟨c.poly, left, c.lowerClear, zero, two⟩ rfl fitsL (Interval.Bisection.leftHalf_width _)
    else
      have empty := (Count.singleton_subcell_count_cases c.singleton (.inl c.lowerClear)
        fitsL c.lowerClear zero).resolve_right two
      have split : cellCount2 c.poly c.cell = cellCount2 c.poly left + cellCount2 c.poly right :=
        sturmRootCount2_add _ _ m _
      have full := c.singleton
      rw [split, empty, Int.zero_add] at full
      exact .cut ⟨c.poly, right, zero, c.upperClear, full⟩ rfl fitsR (Interval.Bisection.rightHalf_width _)

private def refineDepth (ε : Rational) : (depth : Nat) → (c : SingletonCut) →
    (2 / 3 : Rational) ^ depth * c.cell.interval.width < ε → Refinement c (· < ε)
  | 0, c, small => .cut c rfl ⟨le_rfl, le_rfl⟩ (by rwa [pow_zero, one_mul] at small)
  | depth + 1, c, small => by
    cases c.bisect with
    | exact t inside zero => exact .exact t inside zero
    | cut child poly fits half =>
      have contract : child.cell.interval.width ≤ (2 / 3 : Rational) * c.cell.interval.width := by
        rw [half]
        change c.cell.interval.width * (2 : Rational)⁻¹ ≤ _
        rw [mul_comm]
        exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) c.cell.interval.width_nonneg
      have bound := (Geometric.Depth.contracted_width_le (by decide : (0 : Rational) ≤ 2 / 3)
        depth contract).trans_lt small
      cases refineDepth ε depth child bound with
      | exact t inside zero =>
        exact .exact t ⟨fits.1.trans_lt inside.1, inside.2.trans_le fits.2⟩ (poly ▸ zero)
      | cut next eq nest narrow =>
        exact .cut next (eq.trans poly) ⟨fits.1.trans nest.1, nest.2.trans fits.2⟩ narrow

/-- Refine below any positive rational tolerance with a coefficient-independent finite depth bound. -/
def bisectTo {ε : Rational} (positive : 0 < ε) : Refinement c (· < ε) :=
  refineDepth ε (Geometric.Depth.geometricDepth c.cell.interval.width (ε / 2)) c
    ((Geometric.Depth.geometricDepth_sufficient c.cell.interval.width_nonneg
      (Fraction.Order.Field.div_pos_direct positive (by decide))).trans_lt (Fraction.Order.Field.half_lt_self positive))

end SingletonCut

end Purelib.RootIsolation.Sturm.Cut

end
