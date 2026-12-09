module

public import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Subdivision
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Index
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Residue
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Data.Rat.Sign.Basic
import Purelib.Algebra.Group.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Uniqueness and stability of singleton rational Sturm cuts across ordered realizations. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Pair.Reduction (reducedNumerator reducedDenominator reducedPairCoprime)
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2 sturmRootCount2 sturmRootCount2_add)

/-- A regular subcut containing a root accounts for the full count of a singleton. Both gaps have count zero. -/
private theorem subcell_counts_of_root {p : CoordinatePolynomial} {cell c : Interval.Proper.Cell}
    (full : cellCount2 p cell = 2) (left : p.eval cell.interval.lower ≠ 0) (right : p.eval cell.interval.upper ≠ 0)
    (refines : c.interval.Refines cell.interval)
    (lo : p.eval c.interval.lower ≠ 0) (hi : p.eval c.interval.upper ≠ 0)
    (root : RationalOrderedRoot p c.interval.lower c.interval.upper) :
    cellCount2 p c = 2 ∧ sturmRootCount2 p cell.interval.lower c.interval.lower = 0 ∧
    sturmRootCount2 p c.interval.upper cell.interval.upper = 0 := by
  obtain ⟨l, hl, _⟩ := count_and_sign refines.1 left lo
  obtain ⟨m, hm, _⟩ := count_and_sign c.proper.le lo hi
  obtain ⟨r, hr, _⟩ := count_and_sign refines.2 hi right
  have positive := (positive_iff_root c lo hi).mpr ⟨root⟩
  change 0 < sturmRootCount2 p c.interval.lower c.interval.upper at positive
  change sturmRootCount2 p cell.interval.lower cell.interval.upper = 2 at full
  rw [sturmRootCount2_add _ _ c.interval.lower _, sturmRootCount2_add _ c.interval.lower c.interval.upper _,
    hl, hm, hr] at full
  change sturmRootCount2 p c.interval.lower c.interval.upper = 2 ∧ _
  exact ⟨by omega0, by omega0, by omega0⟩

private theorem excludes {p : CoordinatePolynomial} {a b : Fraction.Rational}
    (lo : p.eval a ≠ 0) (hi : p.eval b ≠ 0) (empty : sturmRootCount2 p a b = 0)
    (root : RationalOrderedRoot p a b) : False := by
  have proper := (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff a b).mp
    ((root.embedding.lt_iff a b).mp (root.order.lt_trans root.above root.below))
  exact (zero_iff_no_root ⟨⟨a, b, proper.le⟩, proper⟩ lo hi).mp empty ⟨root⟩

/-- A singleton cut has exactly one root value in any one ordered realization. -/
theorem singleton_unique {p : CoordinatePolynomial} (cell : Interval.Proper.Cell) (full : cellCount2 p cell = 2)
    (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper)
    (y : AlgElem root.field.toFinAlgebra) (zero : evalPolyRing root.embedding.ringMap p y = 0)
    (lower : root.order.Le (root.embedding.ringMap.toFun cell.interval.lower) y)
    (upper : root.order.Le y (root.embedding.ringMap.toFun cell.interval.upper)) : y = root.point := by
  obtain ⟨lo, hi⟩ := RootSign.endpoints_of_even cell.interval ⟨1, full⟩ clear
  let φ := root.embedding.ringMap
  have distinct {t : Fraction.Rational} (regular : p.eval t ≠ 0) : y ≠ φ.toFun t := by
    intro same
    have eq := zero
    rw [same] at eq
    exact regular ((evalPolyRing_at_scalar_zero_iff φ root.embedding_injective p t).mp eq)
  have above := lower.resolve_left (fun eq => distinct lo (Purelib.Algebra.Group.eq_of_sub_eq_zero eq))
  have below := upper.resolve_left (fun eq => distinct hi (Purelib.Algebra.Group.eq_of_sub_eq_zero eq).symm)
  let nz := DensePolynomial.isZero_false_of_eval_ne lo
  let d := isolationDepth p nz cell
  let unit : CoordinatePolynomial := DensePolynomial.constant 1
  let ordinary := Derivative.derivative p
  let coprime := reducedPairCoprime ordinary p
  let simple := weightedDenominatorCoprime (derivative_eval_eq_unit_query p) nz
  obtain ⟨c, member, a, b⟩ := leaf_with_root nz d cell root
  have fits := EventPartition.Subdivision.build_leaf_refines unit p nz d cell member
  obtain ⟨left, right⟩ := query_leaf_clear nz d cell member lo hi
  let x : RationalOrderedRoot p c.interval.lower c.interval.upper := { root with above := a, below := b }
  obtain ⟨_, emptyL, emptyR⟩ := subcell_counts_of_root full lo hi fits left right x
  let other : RationalOrderedRoot p cell.interval.lower cell.interval.upper :=
    { root with point := y, is_root := zero, above := above, below := below }
  have ya := (other.side_of_clear left).resolve_left (fun before =>
    excludes lo left emptyL { other with below := before })
  have yb := (other.side_of_clear right).resolve_right (fun after =>
    excludes right hi emptyR { other with above := after })
  have denominatorRoot (t : RationalOrderedRoot p c.interval.lower c.interval.upper) :
      evalPolyRing t.embedding.ringMap (reducedDenominator ordinary p) t.point = 0 := by
    obtain ⟨_, _, _, _, pole, _⟩ := reducedDerivative_residue_at t.order.charZero t.embedding.ringMap nz t.is_root
    exact pole
  let yy : RationalOrderedRoot p c.interval.lower c.interval.upper := { other with above := ya, below := yb }
  exact pole_unique (x.of_equation (denominatorRoot x)) fits coprime simple
    (isolation_leaf_width nz cell (Nat.le_refl _) member).1 y (denominatorRoot yy) ya yb

/-- Any rational zero in the closed singleton cut represents its unique root in the given extension. -/
theorem scalar_root_eq {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (full : cellCount2 p cell = 2) (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper) {t : Fraction.Rational}
    (inside : cell.interval.Contains t) (zero : p.eval t = 0) : root.embedding.ringMap.toFun t = root.point := by
  let φ := root.embedding.ringMap
  have scalarLe {a b : Fraction.Rational} (h : a ≤ b) : root.order.Le (φ.toFun a) (φ.toFun b) :=
    root.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr h)
  exact singleton_unique cell full clear root (φ.toFun t)
    ((evalPolyRing_at_scalar_zero_iff φ root.embedding_injective p t).mpr zero)
    (scalarLe inside.1) (scalarLe inside.2)

/-- A nested cut strictly containing the root inherits two regular endpoints and the full singleton count.
The two omitted intervals have zero count, even if an endpoint coincides with the original boundary. -/
theorem singleton_subcell {p : CoordinatePolynomial} {cell c : Interval.Proper.Cell}
    (full : cellCount2 p cell = 2) (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (fits : c.interval.Refines cell.interval) (root : RationalOrderedRoot p c.interval.lower c.interval.upper) :
    p.eval c.interval.lower ≠ 0 ∧ p.eval c.interval.upper ≠ 0 ∧ cellCount2 p c = 2 ∧
      sturmRootCount2 p cell.interval.lower c.interval.lower = 0 ∧
      sturmRootCount2 p c.interval.upper cell.interval.upper = 0 := by
  let whole := root.widen fits.1 fits.2
  have lo (zero : p.eval c.interval.lower = 0) : False := by
    have same := scalar_root_eq full clear whole ⟨fits.1, c.proper.le.trans fits.2⟩ zero
    exact root.ne_endpoints.1 same.symm
  have hi (zero : p.eval c.interval.upper = 0) : False := by
    have same := scalar_root_eq full clear whole ⟨fits.1.trans c.proper.le, fits.2⟩ zero
    exact root.ne_endpoints.2 same.symm
  obtain ⟨left, right⟩ := RootSign.endpoints_of_even cell.interval ⟨1, full⟩ clear
  exact ⟨lo, hi, subcell_counts_of_root full left right fits lo hi root⟩

/-- On a subcut of a regular singleton, the doubled count detects the same root strictly inside.

At most one subcut endpoint can vanish, since both would represent the unique root. -/
theorem singleton_subcell_iff {p : CoordinatePolynomial} {cell c : Interval.Proper.Cell}
    (full : cellCount2 p cell = 2) (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (fits : c.interval.Refines cell.interval) :
    cellCount2 p c = 2 ↔ Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper) := by
  constructor
  · intro two
    obtain ⟨lo, hi⟩ := RootSign.endpoints_of_even cell.interval ⟨1, full⟩ clear
    obtain ⟨root⟩ := (positive_iff_root cell lo hi).mp (by rw [full]; decide)
    have either : p.eval c.interval.lower ≠ 0 ∨ p.eval c.interval.upper ≠ 0 := by
      by_cases zero : p.eval c.interval.lower = 0
      · refine .inr (fun other => c.proper.ne (root.field.scalar_injective ?_))
        exact (scalar_root_eq full clear root ⟨fits.1, c.proper.le.trans fits.2⟩ zero).trans
          (scalar_root_eq full clear root ⟨fits.1.trans c.proper.le, fits.2⟩ other).symm
      · exact .inl zero
    obtain ⟨a, b⟩ := RootSign.endpoints_of_even c.interval ⟨1, two⟩ either
    exact (positive_iff_root c a b).mp (by rw [two]; decide)
  · rintro ⟨root⟩
    exact (singleton_subcell full clear fits root).2.2.1

/-- A singleton cut with at least one regular endpoint certifies both endpoints regular and contains an exact root. -/
theorem singleton_inhabited {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (full : cellCount2 p cell = 2) (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0) :
    p.eval cell.interval.lower ≠ 0 ∧ p.eval cell.interval.upper ≠ 0 ∧
      Nonempty (RationalOrderedRoot p cell.interval.lower cell.interval.upper) := by
  obtain ⟨lo, hi⟩ := RootSign.endpoints_of_even cell.interval ⟨1, full⟩ clear
  exact ⟨lo, hi, (positive_iff_root cell lo hi).mp (by rw [full]; decide)⟩

/-- Any nested cut containing the unique root of a singleton preserves both endpoint signs. -/
theorem singleton_signs_on_subcell {p : CoordinatePolynomial} {cell c : Interval.Proper.Cell}
    (full : cellCount2 p cell = 2) (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (fits : c.interval.Refines cell.interval) (root : RationalOrderedRoot p c.interval.lower c.interval.upper) :
    Purelib.Data.Rat.Sign.Basic.sign (p.eval cell.interval.lower) =
      Purelib.Data.Rat.Sign.Basic.sign (p.eval c.interval.lower) ∧
    Purelib.Data.Rat.Sign.Basic.sign (p.eval cell.interval.upper) =
      Purelib.Data.Rat.Sign.Basic.sign (p.eval c.interval.upper) := by
  obtain ⟨outerLo, outerHi⟩ := RootSign.endpoints_of_even cell.interval ⟨1, full⟩ clear
  obtain ⟨lo, hi, _, left, right⟩ := singleton_subcell full clear fits root
  exact ⟨sign_eq_of_count_zero fits.1 outerLo lo left,
    (sign_eq_of_count_zero fits.2 hi outerHi right).symm⟩

/-- Any proper regular subcut of a singleton cut has doubled Sturm count either `0` or `2`. -/
theorem singleton_subcell_count_cases {p : CoordinatePolynomial} {cell c : Interval.Proper.Cell}
    (full : cellCount2 p cell = 2) (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (fits : c.interval.Refines cell.interval)
    (lo : p.eval c.interval.lower ≠ 0) (hi : p.eval c.interval.upper ≠ 0) :
    cellCount2 p c = 0 ∨ cellCount2 p c = 2 := by
  obtain ⟨outerLo, outerHi⟩ := RootSign.endpoints_of_even cell.interval ⟨1, full⟩ clear
  obtain ⟨l, hl, _⟩ := count_and_sign fits.1 outerLo lo
  obtain ⟨m, hm, _⟩ := count_and_sign c.proper.le lo hi
  obtain ⟨r, hr, _⟩ := count_and_sign fits.2 hi outerHi
  change sturmRootCount2 p cell.interval.lower cell.interval.upper = 2 at full
  rw [sturmRootCount2_add _ _ c.interval.lower _, sturmRootCount2_add _ c.interval.lower c.interval.upper _,
    hl, hm, hr] at full
  change sturmRootCount2 p c.interval.lower c.interval.upper = 0 ∨
    sturmRootCount2 p c.interval.lower c.interval.upper = 2
  rw [hm]
  omega0

end Purelib.RootIsolation.Sturm.Count

end
