module

public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.Polynomial.Dense.Rational.Roots.Removal
public import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Polynomial.Dense.Rational.Roots.Gaps
import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Data.Nat.Division
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Certified signed scalar crossings on an interval from its rational polynomial coefficients. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Algebra.Galois (RationalOrderedRoot)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Roots
open FactorAt (negativeInertia)
open Purelib.Data.Rat.Sign.Basic (sign)
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2)
open Purelib.Data.List

set_option genInjectivity false in
/-- The original rational coordinate and its complete local linear-factor certificate. -/
structure Event (p : CoordinatePolynomial) where
  /-- The rational parameter on the original piece. -/
  point : Rational
  /-- The original polynomial's coefficient-derived order, cofactor and one-sided signs. -/
  factor : FactorAt p point

constructive_injectivity Event

private def interiorEvents (p : CoordinatePolynomial) (nz : p.isZero = false) (cell : Interval.Bounds)
    (roots : List Rational) : List (Event p) :=
  (roots.filter (fun r => decide (cell.lower < r ∧ r < cell.upper))).map
    fun r => ⟨r, factorAt p nz r⟩

/-- Read the ordered events strictly between the endpoints. Endpoint contacts are handled at joins. -/
def events (p : CoordinatePolynomial) (nz : p.isZero = false) (cell : Interval.Bounds) : List (Event p) :=
  interiorEvents p nz cell (RootCandidates.ordered p cell)

/-- Each contribution is read from its original stored factor. -/
def total {p : CoordinatePolynomial} (es : List (Event p)) : Int := (es.map fun e => e.factor.jump).sum

private theorem sum_between {p q : CoordinatePolynomial} (nz : p.isZero = false)
    {all : List Rational} (removed : Removal p all q)
    (xs : List Rational) (ordered : xs.Pairwise (· < ·))
    (a b : Rational) (ab : a < b)
    (constant : ∀ x y, a < x → x < b → a < y → y < b → sign (q.eval x) = sign (q.eval y))
    (bounds : ∀ r ∈ xs, a < r ∧ r < b) (covers : ∀ r ∈ all, a < r → r < b → r ∈ xs) :
    total (xs.map fun r => (⟨r, factorAt p nz r⟩ : Event p)) =
      negativeInertia (factorAt p nz a).rightSign - negativeInertia (factorAt p nz b).leftSign := by
  induction xs generalizing a with
  | nil =>
    have agreement := gap_agreement removed ab constant (fun r h => by
      rcases lt_or_ge a r with ar | ra
      · exact .inr (le_of_not_gt (fun rb => List.not_mem_nil (covers r h ar rb)))
      · exact .inl ra) (factorAt p nz a) (factorAt p nz b)
    change 0 = _
    rw [agreement, sub_self]
  | cons r rs ih =>
    have rr := bounds r (.head _)
    have split := List.pairwise_cons.mp ordered
    have agreement := gap_agreement removed rr.1
      (fun x y hx1 hx2 hy1 hy2 => constant x y hx1 (hx2.trans rr.2) hy1 (hy2.trans rr.2))
      (fun t h => by
        rcases lt_or_ge a t with at' | ta
        · apply Or.inr
          apply le_of_not_gt
          intro tr
          rcases Membership.mem_cons.mp (covers t h at' (tr.trans rr.2)) with eq | tail
          · exact tr.ne eq
          · exact (lt_asymm tr (split.1 t tail))
        · exact .inl ta) (factorAt p nz a) (factorAt p nz r)
    have tail := ih split.2 r rr.2
      (fun x y hx1 hx2 hy1 hy2 => constant x y (rr.1.trans hx1) hx2 (rr.1.trans hy1) hy2)
      (fun t h => ⟨split.1 t h, (bounds t (.tail _ h)).2⟩)
      (fun t h rt tb => (Membership.mem_cons.mp (covers t h (rr.1.trans rt) tb)).resolve_left (ne_of_gt rt))
    change (factorAt p nz r).jump + total (rs.map _) = _
    rw [tail, agreement, FactorAt.jump]
    omega0

/-- Constant residual sign on the open interior suffices for the signed sum, even with algebraic tangencies
or singular residual endpoints. -/
theorem total_eq_of_constant_sign {p q : CoordinatePolynomial} (nz : p.isZero = false) (cell : Interval.Proper.Cell)
    (removed : Removal p (RootCandidates.ordered p cell.interval) q)
    (constant : ∀ x y, cell.interval.lower < x → x < cell.interval.upper →
      cell.interval.lower < y → y < cell.interval.upper → sign (q.eval x) = sign (q.eval y)) :
    total (events p nz cell.interval) =
      negativeInertia (factorAt p nz cell.interval.lower).rightSign -
      negativeInertia (factorAt p nz cell.interval.upper).leftSign := by
  refine sum_between nz removed _ ?_ _ _ cell.proper constant ?_ ?_
  · exact Filter.pairwise_filter _ (RootCandidates.ordered_pairwise p cell.interval)
  · intro r member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro r member ar rb
    exact Filter.mem_filter.mpr ⟨member, decide_eq_true ⟨ar, rb⟩⟩

/-- A zero residual Sturm count forces the deflated residual to keep constant sign on the open interior. -/
theorem residual_sign_constant_of_sturm_zero {p q : CoordinatePolynomial} (nz : p.isZero = false)
    (cell : Interval.Proper.Cell) (removed : Removal p (RootCandidates.ordered p cell.interval) q)
    (clear : sturmRootCount2 q cell.interval.lower cell.interval.upper = 0) :
    ∀ x y, cell.interval.lower < x → x < cell.interval.upper →
      cell.interval.lower < y → y < cell.interval.upper → sign (q.eval x) = sign (q.eval y) := by
  have regular := fun x inside => removed.residual_regular nz (x := x) inside
  have const := fun x inside => Purelib.RootIsolation.Sturm.Count.sign_at_of_count_zero cell.interval
    (regular _ ⟨le_rfl, cell.interval.valid⟩) (regular _ ⟨cell.interval.valid, le_rfl⟩) clear (x := x) inside
  exact fun _ _ hx1 hx2 hy1 hy2 => (const _ ⟨hx1.le, hx2.le⟩).symm.trans (const _ ⟨hy1.le, hy2.le⟩)

/-- If the residual Sturm count is zero, the ordered interior contributions sum to the two inward inertias. -/
theorem total_eq {p q : CoordinatePolynomial} (nz : p.isZero = false) (cell : Interval.Proper.Cell)
    (removed : Removal p (RootCandidates.ordered p cell.interval) q)
    (clear : sturmRootCount2 q cell.interval.lower cell.interval.upper = 0) :
    total (events p nz cell.interval) =
      negativeInertia (factorAt p nz cell.interval.lower).rightSign -
      negativeInertia (factorAt p nz cell.interval.upper).leftSign :=
  total_eq_of_constant_sign nz cell removed (residual_sign_constant_of_sturm_zero nz cell removed clear)

set_option genInjectivity false in
/-- The exact distinction between a complete rational inventory and missed interior Sturm events. -/
inductive ResidualCount (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- There are zero interior residual events. -/
  | clear (zero : sturmRootCount2 p cell.interval.lower cell.interval.upper = 0)
  /-- The positive number of distinct residual events, with its doubled Sturm reading. -/
  | missed (count : Nat) (positive : 0 < count)
      (exactCount : sturmRootCount2 p cell.interval.lower cell.interval.upper = (count : Int) + count)

constructive_injectivity ResidualCount

/-- A positive residual count is witnessed by a root of the original polynomial
distinct from every rational coordinate in the computed list, and conversely. -/
theorem missed_iff {p q : CoordinatePolynomial} (nz : p.isZero = false) (cell : Interval.Proper.Cell)
    (removed : Removal p (RootCandidates.ordered p cell.interval) q) :
    0 < sturmRootCount2 q cell.interval.lower cell.interval.upper ↔
      ∃ root : RationalOrderedRoot p cell.interval.lower cell.interval.upper,
        ∀ r ∈ RootCandidates.ordered p cell.interval, root.point ≠ root.embedding.ringMap.toFun r := by
  have clear := fun x inside => removed.residual_regular nz (x := x) inside
  exact (Purelib.RootIsolation.Sturm.Count.positive_iff_root cell
    (clear _ ⟨le_rfl, cell.interval.valid⟩) (clear _ ⟨cell.interval.valid, le_rfl⟩)).trans
    (removed.orderedRoot_iff cell.interval.lower cell.interval.upper)

/-- A zero residual count is equivalent to every interior extension root of the original
polynomial equalling one of the rational coordinates in the computed list. -/
theorem complete_iff {p q : CoordinatePolynomial} (nz : p.isZero = false) (cell : Interval.Proper.Cell)
    (removed : Removal p (RootCandidates.ordered p cell.interval) q) :
    sturmRootCount2 q cell.interval.lower cell.interval.upper = 0 ↔
      ∀ root : RationalOrderedRoot p cell.interval.lower cell.interval.upper,
        ∃ r ∈ RootCandidates.ordered p cell.interval, root.point = root.embedding.ringMap.toFun r := by
  have clear := fun x inside => removed.residual_regular nz (x := x) inside
  refine (Purelib.RootIsolation.Sturm.Count.zero_iff_no_root cell
    (clear _ ⟨le_rfl, cell.interval.valid⟩) (clear _ ⟨cell.interval.valid, le_rfl⟩)).trans ?_
  have missed := removed.orderedRoot_iff cell.interval.lower cell.interval.upper
  constructor
  · intro absent root
    let φ := root.embedding.ringMap
    by_cases found : root.point ∈ (RootCandidates.ordered p cell.interval).map φ.toFun
    · obtain ⟨r, m, eq⟩ := Map.mem_map.mp found
      exact ⟨r, m, eq.symm⟩
    · exact (absent (missed.mpr ⟨root, fun r m eq => found (Map.mem_map.mpr ⟨r, m, eq.symm⟩)⟩)).elim
  · intro complete witness
    obtain ⟨root, away⟩ := missed.mp witness
    obtain ⟨r, m, eq⟩ := complete root
    exact away r m eq

/-- Read the exact number of distinct residual events using just rational endpoint variations. -/
def residualCount (q : CoordinatePolynomial) (cell : Interval.Proper.Cell)
    (lo : q.eval cell.interval.lower ≠ 0) (hi : q.eval cell.interval.upper ≠ 0) : ResidualCount q cell := by
  let doubled := sturmRootCount2 q cell.interval.lower cell.interval.upper
  if zero : doubled = 0 then exact .clear zero else
    let count := doubled.toNat / 2
    have exactCount : doubled = (count : Int) + count := by
      obtain ⟨n, h, _⟩ := Purelib.RootIsolation.Sturm.Count.count_and_sign cell.proper.le lo hi
      change doubled = _ at h
      have read : count = n := by
        change doubled.toNat / 2 = n
        rw [h]
        change (n + n) / 2 = n
        rw [← Nat.two_mul]
        exact Purelib.Data.Nat.Division.mul_div_cancel_left n (by decide)
      exact read.symm ▸ h
    exact .missed count (Nat.pos_of_ne_zero (fun h => zero (by rw [exactCount, h]; rfl))) exactCount

set_option genInjectivity false in
/-- Exact rational event analysis, retaining the actual cofactor-removal steps and residual reading. -/
inductive Analysis (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- Every rational point is singular. -/
  | identicallyZero (zero : p.isZero = true)
  /-- The exact interior events and residual census of a nonzero original polynomial. -/
  | finite (nz : p.isZero = false) (inventory : List (Event p)) (inventory_eq : inventory = events p nz cell.interval)
      (residual : CoordinatePolynomial) (removed : Removal p (RootCandidates.ordered p cell.interval) residual)
      (reading : ResidualCount residual cell)

constructive_injectivity Analysis

/-- Compute the interior crossings, remove all closed-interval rational factors, and count what remains. -/
def analyze (p : CoordinatePolynomial) (cell : Interval.Proper.Cell) : Analysis p cell := by
  cases nz : p.isZero with
  | true => exact .identicallyZero nz
  | false =>
    let roots := RootCandidates.ordered p cell.interval
    let removed := remove p nz roots
    let clear := fun x inside => removed.2.residual_regular nz (x := x) inside
    exact .finite nz (interiorEvents p nz cell.interval roots) rfl removed.1 removed.2
      (residualCount removed.1 cell (clear _ ⟨le_rfl, cell.interval.valid⟩) (clear _ ⟨cell.interval.valid, le_rfl⟩))

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
