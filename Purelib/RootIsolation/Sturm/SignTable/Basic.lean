module

public import Purelib.RootIsolation.Sturm.Cut
public import Purelib.Polynomial.Dense.Rational.Product.List
public import Purelib.Data.Rat.Sign.Basic
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
meta import Purelib.Elab.ConstructiveInjectivity

/-! Ordered polynomial sign vectors at singleton roots and in their complementary gaps. -/

public section

namespace Purelib.RootIsolation.Sturm

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex (RootSign)
open Purelib.Polynomial.Dense.Rational.Product.List (polynomialProduct)
open Purelib.LinearAlgebra.SpectralFlow.Scalar (AlgebraicEvent algebraicInventory)

/-- If every family member is nonzero in a nontrivial explicit field extension, their ordered product is nonzero. -/
theorem eval_polynomialProduct_ne_zero {K : Type*} [Purelib.Algebra.Field.ExplicitField K]
    (one_ne_zero : (1 : K) ≠ 0) (φ : RingMap Rational K) (ps : List CoordinatePolynomial) (x : K)
    (clear : ∀ p ∈ ps, evalPolyRing φ p x ≠ 0) :
    evalPolyRing φ (polynomialProduct ps) x ≠ 0 := by
  induction ps with
  | nil =>
    change evalPolyRing φ (DensePolynomial.constant (1 : Rational)) x ≠ 0
    rw [evalPolyRing_constant, φ.map_one]
    exact one_ne_zero
  | cons p ps ih =>
    rw [polynomialProduct, evalPolyRing_mul charZero_rational]
    exact Purelib.Algebra.Field.ExplicitField.mul_ne_zero (clear p (.head _)) (ih (fun q m => clear q (.tail _ m)))

/-- A regular evaluation of every factor is a regular evaluation of the product. -/
theorem product_regular (ps : List CoordinatePolynomial) (t : Rational)
    (clear : ∀ p ∈ ps, p.eval t ≠ 0) : (polynomialProduct ps).eval t ≠ 0 := by
  induction ps with
  | nil =>
    change (DensePolynomial.constant (1 : Rational)).eval t ≠ 0
    rw [DensePolynomial.eval_constant]
    decide
  | cons p ps ih =>
    rw [polynomialProduct, DensePolynomial.eval_mul]
    exact Purelib.Algebra.Field.ExplicitField.mul_ne_zero (clear p (.head _)) (ih (fun q m => clear q (.tail _ m)))

/-- A vanishing family member forces its ordered product to vanish in any commutative ring extension. -/
theorem eval_polynomialProduct_zero_of_mem {K : Type*} [CommRing K] (φ : RingMap Rational K)
    {ps : List CoordinatePolynomial} {q : CoordinatePolynomial} (member : q ∈ ps) {x : K}
    (zero : evalPolyRing φ q x = 0) : evalPolyRing φ (polynomialProduct ps) x = 0 := by
  induction member with
  | head =>
    rw [polynomialProduct, evalPolyRing_mul charZero_rational, zero, zero_mul]
  | tail _ _ ih => rw [polynomialProduct, evalPolyRing_mul charZero_rational, ih, mul_zero]

/-- A vanishing family member forces its ordered product to vanish in the same extension. -/
theorem product_zero {ps : List CoordinatePolynomial} {q : CoordinatePolynomial} (member : q ∈ ps)
    {a b : Rational} (r : RationalOrderedRoot q a b) : evalPolyRing r.embedding.ringMap (polynomialProduct ps)
      r.point = 0 :=
  eval_polynomialProduct_zero_of_mem r.embedding.ringMap member r.is_root

/-- The signs at a regular rational probe, in the original polynomial order. -/
def probeSigns (ps : List CoordinatePolynomial) (t : Rational) : List Int :=
  ps.map (fun p => Sign.Basic.sign (p.eval t))

/-- A probe gives the all-positive sign vector exactly when all family members are strictly positive there. -/
theorem probe_eq_ones (ps : List CoordinatePolynomial) (x : Rational) :
    probeSigns ps x = ps.map (fun _ => (1 : Int)) ↔ ∀ q ∈ ps, 0 < q.eval x := by
  induction ps with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons q qs ih =>
    constructor
    · intro eq
      obtain ⟨first, tail⟩ := List.cons.inj eq
      intro p mem
      cases mem with
      | head => exact Sign.Basic.sign_eq_one_iff.mp first
      | tail _ m => exact ih.mp tail p m
    · intro pos
      exact congrArg₂ List.cons (Sign.Basic.sign_eq_one_iff.mpr (pos _ (.head _)))
        (ih.mpr (fun p m => pos p (.tail _ m)))

set_option genInjectivity false in
/-- One root row and the rational signs immediately to its right. -/
structure CutSample (ps : List CoordinatePolynomial) where
  /-- Product root cut. -/
  cut : Cut.SingletonCut
  /-- The cut uses the full family product. -/
  defining : cut.poly = polynomialProduct ps
  /-- Exact algebraic signs in the original occurrence order. -/
  signs : List RootSign
  /-- The entries were computed at this cut. -/
  signs_eq : signs = ps.map cut.evalSign
  /-- Sign vector for the following gap, sampled at the regular upper endpoint. -/
  afterSigns : List Int
  /-- The retained gap sample reads the original family. -/
  after_eq : afterSigns = probeSigns ps cut.cell.interval.upper

constructive_injectivity CutSample

set_option genInjectivity false in
/-- A finite sign table on a regular interval with one cut per distinct root of the product. -/
structure SignTable (ps : List CoordinatePolynomial) (cell : Interval.Proper.Cell) where
  /-- Ordered root rows. -/
  cuts : List (CutSample ps)
  /-- The gap preceding the first root, or the entire cell for a root-free family. -/
  firstSigns : List Int
  /-- The initial gap is sampled at the regular lower endpoint. -/
  first_eq : firstSigns = probeSigns ps cell.interval.lower
  /-- Both endpoints are regular for each input occurrence. -/
  regular : ∀ p ∈ ps, p.eval cell.interval.lower ≠ 0 ∧ p.eval cell.interval.upper ≠ 0
  /-- All root intervals are contained in the domain. -/
  refines : ∀ s ∈ cuts, s.cut.cell.interval.Refines cell.interval
  /-- Distinct root rows are separated in increasing order. -/
  ordered : cuts.Pairwise fun a b => a.cut.cell.interval.upper ≤ b.cut.cell.interval.lower
  /-- Each root of any family member occurs inside a listed cut in its original field. -/
  covers : ∀ p ∈ ps, ∀ r : RationalOrderedRoot p cell.interval.lower cell.interval.upper,
    ∃ s ∈ cuts, r.order.Lt (r.embedding.ringMap.toFun s.cut.cell.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun s.cut.cell.interval.upper)

constructive_injectivity SignTable

/-- Isolate the product once and evaluate all the input polynomials at each retained root. -/
def buildSignTable (ps : List CoordinatePolynomial) (cell : Interval.Proper.Cell)
    (lo : ∀ p ∈ ps, p.eval cell.interval.lower ≠ 0) (hi : ∀ p ∈ ps, p.eval cell.interval.upper ≠ 0) :
    SignTable ps cell := by
  let p := polynomialProduct ps
  let inv := algebraicInventory p cell (product_regular _ _ lo) (product_regular _ _ hi)
  let row (e : AlgebraicEvent p) : CutSample ps :=
    ⟨e.toCut, rfl, ps.map e.toCut.evalSign, rfl, probeSigns ps e.cell.interval.upper, rfl⟩
  refine ⟨inv.events.map row, _, rfl, fun q m => ⟨lo q m, hi q m⟩, ?_, ?_, ?_⟩
  · intro s m
    obtain ⟨e, mem, rfl⟩ := Purelib.Data.List.Map.mem_map.mp m
    exact inv.refines e mem
  · exact Purelib.Data.List.Pairwise.pairwise_map.mpr inv.ordered
  · intro q mem r
    obtain ⟨e, m, inside⟩ := inv.covers (r.of_equation (product_zero mem r))
    exact ⟨row e, Purelib.Data.List.Map.mem_map_of_mem m, inside⟩

namespace SignTable

variable {ps : List CoordinatePolynomial} {cell : Interval.Proper.Cell} (table : SignTable ps cell)

/-- Each cut lies strictly outside the closed rational segment, even if its isolating box overlaps the segment. -/
@[expose] def RootFree (a b : Rational) : Prop :=
  ∀ s ∈ table.cuts, s.cut.compareRat a = .lt ∨ s.cut.compareRat b = .gt

/-- No listed polynomial can have an ordered root between the endpoints of a root-free gap. -/
theorem excludes {q : CoordinatePolynomial} (mem : q ∈ ps)
    (r : RationalOrderedRoot q cell.interval.lower cell.interval.upper) {a b : Rational} (free : table.RootFree a b)
    (lower : r.order.Le (r.embedding.ringMap.toFun a) r.point)
    (upper : r.order.Le r.point (r.embedding.ringMap.toFun b)) : False := by
  obtain ⟨s, sm, above, below⟩ := table.covers q mem r
  have z : evalPolyRing r.embedding.ringMap s.cut.poly r.point = 0 := s.defining ▸ product_zero mem r
  let w : s.cut.Root := { r with is_root := z, above := above, below := below }
  rcases free s sm with before | after
  · exact r.order.not_lt_of_le lower ((s.cut.compareRat_lt_iff _ w).mp before)
  · exact r.order.not_lt_of_le upper ((s.cut.compareRat_gt_iff _ w).mp after)

/-- Every family member is nonzero at every rational point in a root-free segment. -/
theorem gap_regular {a b t : Rational} (lo : cell.interval.lower ≤ a) (hi : b ≤ cell.interval.upper)
    (atLo : a ≤ t) (atHi : t ≤ b) (free : table.RootFree a b) {q : CoordinatePolynomial} (mem : q ∈ ps) :
    q.eval t ≠ 0 := by
  by_cases left : t = cell.interval.lower
  · exact left ▸ (table.regular q mem).1
  by_cases right : t = cell.interval.upper
  · exact right ▸ (table.regular q mem).2
  intro zero
  have l := lt_of_le_of_ne (lo.trans atLo) (Ne.symm left)
  have u := lt_of_le_of_ne (atHi.trans hi) right
  let r := RationalOrderedRoot.of_rational q l u zero
  have point := RationalOrderedRoot.of_rational_point q l u zero
  apply table.excludes mem r free
  · rw [point]
    exact r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr atLo)
  · rw [point]
    exact r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr atHi)

/-- Every family sign is constant on a closed rational segment missing the product roots. -/
theorem sign_eq_on_gap {a b : Rational} (lo : cell.interval.lower ≤ a) (ab : a ≤ b) (hi : b ≤ cell.interval.upper)
    (free : table.RootFree a b) {q : CoordinatePolynomial} (mem : q ∈ ps) :
    Sign.Basic.sign (q.eval a) = Sign.Basic.sign (q.eval b) := by
  by_cases eq : a = b
  · rw [eq]
  have proper := lt_of_le_of_ne ab eq
  let gap : Interval.Proper.Cell := ⟨⟨a, b, ab⟩, proper⟩
  have l := table.gap_regular lo hi (le_refl a) ab free mem
  have u := table.gap_regular lo hi ab (le_refl b) free mem
  apply Count.sign_eq_of_count_zero ab l u
  apply (Count.zero_iff_no_root gap l u).mpr
  rintro ⟨r⟩
  exact table.excludes mem (r.widen lo hi) free (r.order.le_of_lt r.above) (r.order.le_of_lt r.below)

/-- Geometric disjointness from every listed interval suffices for gap sign constancy. -/
theorem gapConstant {q : CoordinatePolynomial} (mem : q ∈ ps) {a b : Rational}
    (lo : cell.interval.lower ≤ a) (ab : a ≤ b) (hi : b ≤ cell.interval.upper)
    (away : ∀ s ∈ table.cuts, s.cut.cell.interval.upper ≤ a ∨ b ≤ s.cut.cell.interval.lower) :
    Sign.Basic.sign (q.eval a) = Sign.Basic.sign (q.eval b) :=
  table.sign_eq_on_gap lo ab hi (fun s m => (away s m).imp
    (Cut.SingletonCut.lt_of_le s.cut.inside_self.2) (fun le => Cut.SingletonCut.gt_of_le le s.cut.inside_self.1)) mem

/-- Each root lies in at most one listed sign-table cut because the isolating intervals are pairwise separated. -/
theorem covers_unique {q : CoordinatePolynomial}
    (r : RationalOrderedRoot q cell.interval.lower cell.interval.upper)
    {s₁ s₂ : CutSample ps} (m₁ : s₁ ∈ table.cuts) (m₂ : s₂ ∈ table.cuts)
    (in₁ : r.order.Lt (r.embedding.ringMap.toFun s₁.cut.cell.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun s₁.cut.cell.interval.upper))
    (in₂ : r.order.Lt (r.embedding.ringMap.toFun s₂.cut.cell.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun s₂.cut.cell.interval.upper)) : s₁ = s₂ := by
  have disjoint {a b : CutSample ps} (sep : a.cut.cell.interval.upper ≤ b.cut.cell.interval.lower)
      (ha : r.order.Lt r.point (r.embedding.ringMap.toFun a.cut.cell.interval.upper))
      (hb : r.order.Lt (r.embedding.ringMap.toFun b.cut.cell.interval.lower) r.point) : False := by
    have le := r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr sep)
    exact r.order.not_lt_of_le (r.order.le_of_lt (r.order.lt_of_lt_of_le ha le)) hb
  have aux : ∀ {xs : List (CutSample ps)},
      xs.Pairwise (fun a b => a.cut.cell.interval.upper ≤ b.cut.cell.interval.lower) →
      ∀ {a b : CutSample ps}, a ∈ xs → b ∈ xs →
      (r.order.Lt (r.embedding.ringMap.toFun a.cut.cell.interval.lower) r.point ∧
        r.order.Lt r.point (r.embedding.ringMap.toFun a.cut.cell.interval.upper)) →
      (r.order.Lt (r.embedding.ringMap.toFun b.cut.cell.interval.lower) r.point ∧
        r.order.Lt r.point (r.embedding.ringMap.toFun b.cut.cell.interval.upper)) → a = b := by
    intro xs ord
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      obtain ⟨rel, tail⟩ := List.pairwise_cons.mp ord
      intro a b ma mb ha hb
      cases ma with
      | head =>
        cases mb with
        | head => rfl
        | tail _ mb => exact (disjoint (rel b mb) ha.2 hb.1).elim
      | tail _ ma =>
        cases mb with
        | head => exact (disjoint (rel a ma) hb.2 ha.1).elim
        | tail _ mb => exact ih tail ma mb ha hb
  exact aux table.ordered m₁ m₂ in₁ in₂

/-- A sign table has no cut rows precisely when no family member has a root in the cell. -/
theorem cuts_empty_iff :
    table.cuts = [] ↔ ∀ p ∈ ps, ¬ Nonempty (RationalOrderedRoot p cell.interval.lower cell.interval.upper) := by
  constructor
  · intro empty p mem ⟨r⟩
    obtain ⟨s, sm, _⟩ := table.covers p mem r
    rw [empty] at sm
    cases sm
  · intro none
    cases h : table.cuts with
    | nil => rfl
    | cons s _ =>
      have sm : s ∈ table.cuts := h ▸ .head _
      obtain ⟨r⟩ := s.cut.inhabited
      have fits := table.refines s sm
      have prodZero : evalPolyRing r.embedding.ringMap (polynomialProduct ps) r.point = 0 :=
        s.defining ▸ r.is_root
      have factor : ∀ qs : List CoordinatePolynomial,
          evalPolyRing r.embedding.ringMap (polynomialProduct qs) r.point = 0 →
          ∃ p ∈ qs, evalPolyRing r.embedding.ringMap p r.point = 0 := by
        intro qs
        induction qs with
        | nil =>
          intro eq
          change evalPolyRing r.embedding.ringMap (DensePolynomial.constant 1) r.point = 0 at eq
          rw [evalPolyRing_constant, r.embedding.ringMap.map_one] at eq
          exact (r.order.pos_ne_zero r.order.pos_one eq).elim
        | cons q qs ih =>
          intro eq
          rw [polynomialProduct, evalPolyRing_mul charZero_rational] at eq
          have neOfTrich {x} (h : r.order.Pos x ∨ r.order.Pos (-x)) : x ≠ 0 := by
            rcases h with pos | neg
            · exact r.order.pos_ne_zero pos
            · exact fun zero => r.order.pos_ne_zero neg (by rw [zero, neg_zero])
          rcases r.order.trichotomy (evalPolyRing r.embedding.ringMap q r.point) with hz | hnz
          · exact ⟨q, .head _, hz⟩
          · rcases r.order.trichotomy (evalPolyRing r.embedding.ringMap (polynomialProduct qs) r.point) with tz | tnz
            · obtain ⟨p, pm, pz⟩ := ih tz
              exact ⟨p, .tail _ pm, pz⟩
            · exact (Purelib.Algebra.Field.ExplicitField.mul_ne_zero (neOfTrich hnz) (neOfTrich tnz) eq).elim
      obtain ⟨p, pm, pz⟩ := factor ps prodZero
      exact (none p pm ⟨(r.of_equation pz).widen fits.1 fits.2⟩).elim

end SignTable

end Purelib.RootIsolation.Sturm

end
