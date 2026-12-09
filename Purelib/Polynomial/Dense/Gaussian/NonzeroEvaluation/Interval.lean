module

public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation
import Purelib.Polynomial.Dense.RootBound
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Dense.Gaussian.Components.Selection
public import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Interval
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Rat.Grid.Interior
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation

/-!
# Exact nonzero Gaussian evaluations in the rational unit interval

The original normalized coefficient count supplies the finite probes k/d.
Their exact ordered list is duplicate-free and lies on the real interval
[0,1). The original first-nonzero scan returns its same result owner; the
retained readback identifies that first successful probe without another scan.

## Interior probes on general rational intervals

The original leading-coordinate selector supplies a nonzero rational
polynomial. Its existing bounded interior-grid scan computes a parameter at
which the original Gaussian polynomial is nonzero.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical re im)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.List

/-- The exact real-axis Gaussian probe at one bounded fraction of a finite count.

The actual bounded index supplies k<d, so every inhabited probe family has
a positive denominator. No positivity witness is required to define the
empty family at d=0.
-/
def unitPoint (count : Nat) (index : Fin count) : Canonical :=
  ⟨(index.val : Fraction.Rational) / (count : Fraction.Rational), 0⟩

/-- A unit probe retains exactly its original rational real coordinate. -/
theorem unitPoint_re (count : Nat) (index : Fin count) :
    (unitPoint count index).re = (index.val : Fraction.Rational) / (count : Fraction.Rational) := by
  rfl

/-- Every unit probe has exactly zero imaginary coordinate. -/
theorem unitPoint_im (count : Nat) (index : Fin count) : (unitPoint count index).im = 0 := by
  rfl

/-- Distinct bounded indices give distinct unit probes at the same actual denominator. -/
theorem unitPoint_injective (count : Nat) : Function.Injective (unitPoint count) := by
  intro first last equal
  have countPositive : 0 < count := Nat.lt_of_le_of_lt (Nat.zero_le first.val) first.isLt
  have denominatorPositive : (0 : Fraction.Rational) < (count : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_pos_direct countPositive
  have realEqual := congrArg re equal
  change (first.val : Fraction.Rational) / (count : Fraction.Rational) =
    (last.val : Fraction.Rational) / (count : Fraction.Rational) at realEqual
  have numerators : (first.val : Fraction.Rational) = (last.val : Fraction.Rational) :=
    (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne').symm.trans
      ((congrArg (fun value : Fraction.Rational => value * (count : Fraction.Rational)) realEqual).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'))
  exact Fin.ext (Fraction.Cast.Compatibility.natCast_injective_direct numerators)

/-- Every original bounded unit probe lies on the real half-open interval [0,1). -/
theorem unitPoint_bounds (count : Nat) (index : Fin count) :
    0 ≤ (unitPoint count index).re ∧ (unitPoint count index).re < 1 := by
  have countPositive : 0 < count := Nat.lt_of_le_of_lt (Nat.zero_le index.val) index.isLt
  have denominatorPositive : (0 : Fraction.Rational) < (count : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_pos_direct countPositive
  constructor
  · exact Fraction.Order.Field.div_nonneg_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := index.val) (Nat.zero_le _))
      denominatorPositive.le
  · apply (Fraction.Order.Field.div_lt_iff_pos denominatorPositive).mpr
    exact (Fraction.Cast.Order.natCast_lt_direct index.isLt).trans_eq
      (Fraction.Field.one_mul _).symm

/-- Every unit probe has squared Gaussian norm strictly below one. -/
theorem unitPoint_normSq_lt_one (count : Nat) (index : Fin count) : normSq (unitPoint count index) < 1 := by
  let coordinate := (index.val : Fraction.Rational) / (count : Fraction.Rational)
  have bounds := unitPoint_bounds count index
  have square : coordinate * coordinate ≤ coordinate :=
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2.le bounds.1).trans_eq
      (Fraction.Field.mul_one_direct coordinate)
  have norm : normSq (unitPoint count index) = coordinate * coordinate := by
    rewrite [normSq_eq_canonical]
    change coordinate * coordinate + (0 : Fraction.Rational) * 0 = coordinate * coordinate
    ring1
  exact norm.trans_lt (square.trans_lt bounds.2)

/-- Enumerate all original bounded unit probes in increasing natural-index order.

The normalized coefficient count is saved before constructing the table.
Every entry consumes that same actual count; no polynomial normalization
or coefficient-count computation occurs inside the entry callback.
-/
def unitCandidates (polynomial : CoefficientPolynomial) : List Canonical :=
  let count := polynomial.degreeCount
  List.ofFn (fun index : Fin count => unitPoint count index)

/-- The original unit candidate table has exactly the normalized coefficient count. -/
theorem unitCandidates_length (polynomial : CoefficientPolynomial) :
    (unitCandidates polynomial).length = polynomial.degreeCount :=
  OfFn.Basic.length_ofFn

/-- The same original unit candidate table has no repeated Gaussian points. -/
theorem unitCandidates_nodup (polynomial : CoefficientPolynomial) : (unitCandidates polynomial).Nodup :=
  OfFn.Nodup.nodup_ofFn_of_injective (unitPoint_injective polynomial.degreeCount)

/-- A retained member of the unit table lies on the real half-open unit interval. -/
theorem unitCandidates_bounds (polynomial : CoefficientPolynomial) {point : Canonical}
    (member : point ∈ unitCandidates polynomial) : 0 ≤ point.re ∧ point.re < 1 ∧ point.im = 0 := by
  rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, equal⟩
  have bounds := unitPoint_bounds polynomial.degreeCount index
  exact ⟨bounds.1.trans_eq (congrArg re equal),
    (congrArg re equal).symm.trans_lt bounds.2, (congrArg im equal).symm.trans (unitPoint_im _ _)⟩

/-- A retained member of the original unit table has squared Gaussian norm below one. -/
theorem unitCandidates_normSq_lt_one (polynomial : CoefficientPolynomial) {point : Canonical}
    (member : point ∈ unitCandidates polynomial) : normSq point < 1 := by
  rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, equal⟩
  exact (congrArg normSq equal).symm.trans_lt (unitPoint_normSq_lt_one polynomial.degreeCount index)

/-- An original nonzero-evaluation result retaining the first successful original unit-table scan.

The value is the existing NonzeroEvaluation owner for the unchanged
polynomial. The additional equality is erased evidence of its exact scan
position, from which interval and disk bounds are derived without rebuilding
or copying the result.
-/
abbrev UnitEvaluation (polynomial : CoefficientPolynomial) :=
  {result : NonzeroEvaluation polynomial //
    firstNonzero polynomial (unitCandidates polynomial) = some result.point}

/-- Find the first nonzero evaluation on the original finite scaled unit probes.

Exhausting the duplicate-free table contradicts the original root-count
bound at its exact normalized coefficient count. A successful branch builds
one original NonzeroEvaluation and retains that same scan equality.
-/
def findUnitEvaluation (polynomial : CoefficientPolynomial) (nonzero : polynomial.isZero = false) :
    UnitEvaluation polynomial := by
  let points := unitCandidates polynomial
  match outcome : firstNonzero polynomial points with
  | some point =>
      exact ⟨⟨point, (firstNonzero_some_spec polynomial outcome).2⟩, outcome⟩
  | none =>
      have zeros := firstNonzero_none_zeros polynomial outcome
      have tooMany := RootBound.Extensionality.nodup_zeros_length_lt_degreeCount polynomial nonzero points
        (unitCandidates_nodup polynomial) zeros
      have count : points.length = polynomial.degreeCount := unitCandidates_length polynomial
      exact (Nat.lt_irrefl _ (count.symm.trans_lt tooMany)).elim

namespace UnitEvaluation

variable {polynomial : CoefficientPolynomial}

/-- Read the original first-success equality retained with this same evaluation result. -/
theorem selected (evaluation : UnitEvaluation polynomial) :
    firstNonzero polynomial (unitCandidates polynomial) = some evaluation.val.point := evaluation.property

/-- The same saved evaluation point is an actual original unit-table member. -/
theorem member (evaluation : UnitEvaluation polynomial) : evaluation.val.point ∈ unitCandidates polynomial :=
  (firstNonzero_some_spec polynomial evaluation.property).1

/-- The original saved first-success point lies on the rational real unit interval. -/
theorem bounds (evaluation : UnitEvaluation polynomial) :
    0 ≤ evaluation.val.point.re ∧ evaluation.val.point.re < 1 ∧ evaluation.val.point.im = 0 :=
  unitCandidates_bounds polynomial evaluation.member

/-- The same original saved first-success point lies strictly inside the rational unit disk. -/
theorem normSq_lt_one (evaluation : UnitEvaluation polynomial) : normSq evaluation.val.point < 1 :=
  unitCandidates_normSq_lt_one polynomial evaluation.member

end UnitEvaluation

end Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation

namespace Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components
open Purelib.Polynomial.Dense.Rational.Nonzero

/-- Compute a nonzero evaluation parameter strictly inside the supplied proper rational interval.

The original selected coordinate table is computed once and passed to the
existing finite scan with its own natural degree as the search bound.
-/
@[expose] def parameter (p : CoefficientPolynomial) {a b : Rational}
    (nonzero : p.isZero = false) (less : a < b) : Rational :=
  let selected := Selection.selectedCoordinate p
  Search.Interval.interiorSearchValue selected selected.natDegree less
    (Selection.selectedCoordinate_nonzero p nonzero) (Nat.le_refl _)

/-- The computed parameter has nonzero original Gaussian value and lies strictly inside its supplied interval. -/
theorem parameter_spec (p : CoefficientPolynomial) {a b : Rational}
    (nonzero : p.isZero = false) (less : a < b) :
    p.eval (Gaussian.Cast.Path.ofCoordinate (parameter p nonzero less)) ≠ 0 ∧
      a < parameter p nonzero less ∧ parameter p nonzero less < b := by
  let selected := Selection.selectedCoordinate p
  have selectedNonzero := Selection.selectedCoordinate_nonzero p nonzero
  have found := Search.Interval.interiorSearchValue_spec selected selected.natDegree less
    selectedNonzero (Nat.le_refl _)
  exact ⟨Selection.eval_ne_zero_of_selectedCoordinate p _ found.1, found.2⟩

/-- The computed parameter retains membership in the original selected-coordinate interior candidate list. -/
theorem parameter_mem (p : CoefficientPolynomial) {a b : Rational}
    (nonzero : p.isZero = false) (less : a < b) :
    parameter p nonzero less ∈
      Purelib.Data.Rat.Grid.Interior.interiorCandidates a b
        (Selection.selectedCoordinate p).natDegree :=
  Search.Interval.interiorSearchValue_mem (Selection.selectedCoordinate p) _ less
    (Selection.selectedCoordinate_nonzero p nonzero) (Nat.le_refl _)

end Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
