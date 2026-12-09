module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.RootIsolation.Sturm.Cut.Degree
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski
import Purelib.RootIsolation.Sturm.Count.RationalRoot
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise
import Purelib.Tactic.QuotientFreeOmega

/-! Global coverage by a rational Sturm inventory exhausting the polynomial degree. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar.AlgebraicInventory

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Algebra.Galois
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RootIsolation.Sturm
open Purelib.RootIsolation.Sturm.Cut
open Purelib.Data.List

variable {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}

/-- Ordered singleton cuts carried by the inventory. -/
@[expose] def cuts (s : AlgebraicInventory p cell) : List SingletonCut := s.events.map AlgebraicEvent.toCut

private theorem cut_data (s : AlgebraicInventory p cell) {c : SingletonCut} (m : c ∈ s.cuts) :
    c.poly = p ∧ c.cell.interval.Refines cell.interval := by
  obtain ⟨e, em, rfl⟩ := Map.mem_map.mp m
  exact ⟨rfl, s.refines e em⟩

/-- The inventory's cuts retain the separation of the original events. -/
theorem separated (s : AlgebraicInventory p cell) :
    s.cuts.Pairwise fun c d => c.cell.interval.upper ≤ d.cell.interval.lower :=
  Pairwise.pairwise_map.mpr s.ordered

/-- The sum of the multiplicities in one inventory is bounded by the defining degree. -/
theorem sum_multiplicity_le_degree (s : AlgebraicInventory p cell) :
    (s.cuts.map SingletonCut.multiplicity).sum ≤ p.natDegree :=
  Cut.sum_multiplicity_le_degree s.cuts (fun _ m => (cut_data s m).1) s.separated

private theorem sum_positive (s : AlgebraicInventory p cell)
    (r : RationalOrderedRoot p cell.interval.lower cell.interval.upper) :
    0 < (s.cuts.map SingletonCut.multiplicity).sum := by
  obtain ⟨e, em, above, below⟩ := s.covers r
  have member : e.toCut ∈ s.cuts := Map.mem_map.mpr ⟨e, em, rfl⟩
  have pos := (e.toCut.multiplicity_spec { r with above, below }).1
  have bound (xs : List SingletonCut) (m : e.toCut ∈ xs) :
      e.toCut.multiplicity ≤ (xs.map SingletonCut.multiplicity).sum := by
    induction xs with
    | nil => cases m
    | cons c cs ih =>
      change _ ≤ c.multiplicity + (cs.map SingletonCut.multiplicity).sum
      cases m with
      | head => exact Nat.le_add_right _ _
      | tail _ t => exact (ih t).trans (Nat.le_add_left _ _)
  exact pos.trans_le (bound _ member)

private theorem combined_bound {first second : Interval.Proper.Cell}
    (s : AlgebraicInventory p first) (t : AlgebraicInventory p second)
    (apart : first.interval.upper ≤ second.interval.lower) :
    (s.cuts.map SingletonCut.multiplicity).sum + (t.cuts.map SingletonCut.multiplicity).sum ≤ p.natDegree := by
  have bound := Cut.sum_multiplicity_le_degree (s.cuts ++ t.cuts) (fun c m => by
    rcases Membership.mem_append.mp m with l | r
    · exact (cut_data s l).1
    · exact (cut_data t r).1)
    (Pairwise.pairwise_append (separated s) (separated t) (fun _ l _ r =>
      (((cut_data s l).2.2).trans apart).trans (cut_data t r).2.1))
  rwa [Map.map_append, Fold.sum_append Nat.zero_add Nat.add_assoc] at bound

/-- When the retained multiplicities exhaust the degree, every root in any finite ordered
extension lies in one of the listed cuts, even if it was supplied on an unrelated interval. -/
theorem covers_of_full_degree (s : AlgebraicInventory p cell)
    (clear : p.eval cell.interval.lower ≠ 0 ∨ p.eval cell.interval.upper ≠ 0)
    (full : p.natDegree ≤ (s.cuts.map SingletonCut.multiplicity).sum)
    {a b : Rational} (r : RationalOrderedRoot p a b) :
    ∃ c ∈ s.cuts, r.order.Lt (r.embedding.ringMap.toFun c.cell.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun c.cell.interval.upper) := by
  have reflect {a b : Rational} (lt : r.order.Lt (r.embedding.ringMap.toFun a) (r.embedding.ringMap.toFun b)) :
      a < b := (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mp ((r.embedding.lt_iff _ _).mp lt)
  obtain ⟨lo, hi⟩ := Purelib.Polynomial.Dense.Rational.CauchyIndex.RootSign.endpoints_of_even
    cell.interval ⟨_, s.count⟩ clear
  have ab := reflect (r.order.lt_trans r.above r.below)
  let other : Interval.Proper.Cell := ⟨⟨a, b, ab.le⟩, ab⟩
  let trimmed := Count.regularInterior p (DensePolynomial.isZero_false_of_eval_ne lo) other
  have inside := trimmed.covers r
  obtain before | above := r.side_of_clear lo
  · have lt := reflect (r.order.lt_trans inside.1 before)
    let gap : Interval.Proper.Cell := ⟨⟨_, _, lt.le⟩, lt⟩
    let g := algebraicInventory p gap trimmed.lowerClear lo
    have pos := sum_positive g { r with above := inside.1, below := before }
    have cap := combined_bound g s (le_refl _)
    exact False.elim (by omega0)
  obtain below | after := r.side_of_clear hi
  · obtain ⟨e, em, inner⟩ := s.covers { r with above, below }
    exact ⟨e.toCut, Map.mem_map.mpr ⟨e, em, rfl⟩, inner⟩
  · have lt := reflect (r.order.lt_trans after inside.2)
    let gap : Interval.Proper.Cell := ⟨⟨_, _, lt.le⟩, lt⟩
    let g := algebraicInventory p gap hi trimmed.upperClear
    have pos := sum_positive g { r with above := after, below := inside.2 }
    have cap := combined_bound s g (le_refl _)
    exact False.elim (by omega0)

end Purelib.LinearAlgebra.SpectralFlow.Scalar.AlgebraicInventory

end
