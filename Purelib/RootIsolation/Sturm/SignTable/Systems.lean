module

public import Purelib.RootIsolation.Sturm.SignTable.Basic
import Purelib.RootIsolation.Sturm.SignTable.Gaps
import Purelib.Data.List.Membership
import Purelib.Data.List.Search
import Purelib.Data.List.Map
import Purelib.Data.Rat.Interval.Bisection

/-! Deciding simultaneous polynomial equations and strict inequalities on a rational interval. -/

public section

namespace Purelib.RootIsolation.Sturm

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex (RootSign)
open Purelib.Polynomial.Dense.Rational.Product.List (polynomialProduct)

private theorem constant_row {α : Type} (f : α → RootSign) (sign : RootSign) (ps : List α) :
    ps.map f = ps.map (fun _ => sign) ↔ ∀ p ∈ ps, f p = sign := by
  constructor
  · intro eq
    induction ps with
    | nil => intro _ h; cases h
    | cons p ps ih =>
      have pair := List.cons.inj eq
      intro x mem
      cases mem with
      | head => exact pair.1
      | tail _ m => exact ih pair.2 x m
  · exact fun h => Purelib.Data.List.Map.map_congr_left h

private theorem pattern_iff (f : CoordinatePolynomial → RootSign) (eqs pos : List CoordinatePolynomial) :
    (eqs ++ pos).map f = eqs.map (fun _ => RootSign.zero) ++ pos.map (fun _ => RootSign.positive) ↔
      (∀ p ∈ eqs, f p = .zero) ∧ (∀ p ∈ pos, f p = .positive) := by
  induction eqs with
  | nil =>
    exact ⟨fun h => ⟨(fun _ m => nomatch m), (constant_row f .positive pos).mp h⟩,
      fun h => (constant_row f .positive pos).mpr h.2⟩
  | cons p ps ih =>
    constructor
    · intro eq
      have pair := List.cons.inj eq
      obtain ⟨zs, positive⟩ := ih.mp pair.2
      refine ⟨?_, positive⟩
      intro q m
      cases m with
      | head => exact pair.1
      | tail _ mem => exact zs _ mem
    · rintro ⟨zero, positive⟩
      exact congrArg₂ List.cons (zero p (.head _)) (ih.mpr ⟨fun q m => zero q (.tail _ m), positive⟩)

/-- Feasibility at a root of the equality product in an explicit finite ordered extension. -/
@[expose] def RootSystem (eqs pos : List CoordinatePolynomial) (cell : Interval.Proper.Cell) : Prop :=
  ∃ r : RationalOrderedRoot (polynomialProduct eqs) cell.interval.lower cell.interval.upper,
    (∀ p ∈ eqs, evalPolyRing r.embedding.ringMap p r.point = 0) ∧
    (∀ q ∈ pos, r.order.Pos (evalPolyRing r.embedding.ringMap q r.point))

/-- A system with at least one equation holds precisely when a retained root row matches its entire sign pattern. -/
theorem rootSystem_iff_row (p : CoordinatePolynomial) (ps pos : List CoordinatePolynomial)
    {cell : Interval.Proper.Cell} (table : SignTable ((p :: ps) ++ pos) cell) :
    RootSystem (p :: ps) pos cell ↔ ∃ row ∈ table.cuts,
      row.signs = (p :: ps).map (fun _ => RootSign.zero) ++ pos.map (fun _ => RootSign.positive) := by
  constructor
  · rintro ⟨r, zeros, positive⟩
    let w := r.of_equation (zeros p (.head _))
    obtain ⟨row, m, l, u⟩ := table.covers p (.head _) w
    have z : evalPolyRing r.embedding.ringMap row.cut.poly r.point = 0 :=
      row.defining ▸ product_zero (ps := (p :: ps) ++ pos) (.head _) w
    let root : row.cut.Root := { r with is_root := z, above := l, below := u }
    refine ⟨row, m, row.signs_eq.trans ((pattern_iff _ _ _).mpr ⟨?_, ?_⟩)⟩
    · exact fun q mem => (row.cut.evalSign_eq_zero_iff _ root).mpr (zeros q mem)
    · exact fun q mem => (row.cut.evalSign_positive_iff _ root).mpr (positive q mem)
  · rintro ⟨row, m, same⟩
    obtain ⟨r⟩ := row.cut.inhabited
    obtain ⟨zeros, positive⟩ := (pattern_iff _ _ _).mp (row.signs_eq.symm.trans same)
    let w := r.of_equation ((row.cut.evalSign_eq_zero_iff p r).mp (zeros p (.head _)))
    let eqRoot := w.of_equation (product_zero (ps := p :: ps) (.head _) w)
    have fits := table.refines row m
    exact ⟨eqRoot.widen fits.1 fits.2,
      fun q mem => (row.cut.evalSign_eq_zero_iff _ r).mp (zeros q mem),
      fun q mem => (row.cut.evalSign_positive_iff _ r).mp (positive q mem)⟩

/-- Decide simultaneous polynomial equations and strict inequalities at roots of the equality product.
An empty equality product is the unit polynomial and has no roots. -/
def decideRootSystem (eqs pos : List CoordinatePolynomial) (cell : Interval.Proper.Cell)
    (lo : ∀ p ∈ eqs ++ pos, p.eval cell.interval.lower ≠ 0)
    (hi : ∀ p ∈ eqs ++ pos, p.eval cell.interval.upper ≠ 0) : Decidable (RootSystem eqs pos cell) := by
  cases eqs with
  | nil =>
    apply isFalse
    rintro ⟨r, _⟩
    have eq := r.is_root
    change evalPolyRing r.embedding.ringMap (DensePolynomial.constant 1) r.point = 0 at eq
    rw [evalPolyRing_constant, r.embedding.ringMap.map_one] at eq
    exact r.order.pos_ne_zero r.order.pos_one eq
  | cons p ps =>
    let table := buildSignTable ((p :: ps) ++ pos) cell lo hi
    let wanted := (p :: ps).map (fun _ => RootSign.zero) ++ pos.map (fun _ => RootSign.positive)
    let keep := fun (s : CutSample ((p :: ps) ++ pos)) => decide (s.signs = wanted)
    apply decidable_of_iff (table.cuts.any keep = true)
    apply (Purelib.Data.List.Search.any_iff _ _).trans
    apply Iff.trans _ (rootSystem_iff_row p ps pos table).symm
    exact ⟨fun ⟨s, m, h⟩ => ⟨s, m, of_decide_eq_true h⟩,
      fun ⟨s, m, h⟩ => ⟨s, m, decide_eq_true h⟩⟩

private theorem probe_in_gap {ps : List CoordinatePolynomial} (xs : List (CutSample ps)) (x a : Rational)
    (before : ∀ s ∈ xs, a ≤ s.cut.cell.interval.lower)
    (ordered : xs.Pairwise fun s t => s.cut.cell.interval.upper ≤ t.cut.cell.interval.lower)
    (reg : ∀ s ∈ xs, s.cut.compareRat x ≠ .eq) :
    ∃ t, (t = a ∨ ∃ s ∈ xs, t = s.cut.cell.interval.upper) ∧ a ≤ t ∧
      ∀ s ∈ xs, (s.cut.compareRat t = .lt ∧ s.cut.compareRat x = .lt) ∨
        (s.cut.compareRat t = .gt ∧ s.cut.compareRat x = .gt) := by
  induction xs generalizing a with
  | nil => exact ⟨a, Or.inl rfl, le_rfl, fun _ m => nomatch m⟩
  | cons s xs ih =>
    have sep := List.pairwise_cons.mp ordered
    cases h : s.cut.compareRat x with
    | eq => exact (reg _ (.head _) h).elim
    | lt =>
      obtain ⟨t, hit, bound, rest⟩ := ih _ sep.1 sep.2 (fun y m => reg y (.tail _ m))
      have path : ∃ y ∈ s :: xs, t = y.cut.cell.interval.upper := by
        rcases hit with same | ⟨y, m, same⟩
        · exact ⟨s, .head _, same⟩
        · exact ⟨y, .tail _ m, same⟩
      refine ⟨t, Or.inr path, ((before _ (.head _)).trans s.cut.cell.proper.le).trans bound, ?_⟩
      intro y m
      cases m with
      | head => exact Or.inl ⟨Cut.SingletonCut.lt_of_le s.cut.inside_self.2 bound, h⟩
      | tail _ m => exact rest _ m
    | gt =>
      have xu : x ≤ s.cut.cell.interval.upper := by
        apply Fraction.Order.Arithmetic.le_of_not_gt_direct
        intro less
        cases (Cut.SingletonCut.lt_of_le s.cut.inside_self.2 less.le).symm.trans h
      refine ⟨a, Or.inl rfl, le_rfl, ?_⟩
      intro y m
      have first := Cut.SingletonCut.gt_of_le (before y m) y.cut.inside_self.1
      cases m with
      | head => exact Or.inr ⟨first, h⟩
      | tail _ m => exact Or.inr ⟨first, Cut.SingletonCut.gt_of_le (xu.trans (sep.1 y m)) y.cut.inside_self.1⟩

private theorem interior_of_closed {ps : List CoordinatePolynomial} {cell : Interval.Proper.Cell} {x : Rational}
    (xl : cell.interval.lower ≤ x) (xu : x ≤ cell.interval.upper) (pos : ∀ q ∈ ps, 0 < q.eval x) :
    ∃ t, cell.interval.lower < t ∧ t < cell.interval.upper ∧ ∀ q ∈ ps, 0 < q.eval t := by
  obtain ⟨w⟩ := (Cut.SingletonCut.ofRational x).inhabited
  have point := Cut.SingletonCut.ofRational_point x w
  obtain ⟨c, _, l, u, positive⟩ := positive_neighborhood w ps (by
    intro q m
    rw [point, evalPolyRing_at_scalar]
    exact (w.scalar_pos_iff _).mpr (pos q m))
  rw [point] at l u
  have lc := (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mp ((w.embedding.lt_iff _ _).mp l)
  have uc := (ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff _ _).mp ((w.embedding.lt_iff _ _).mp u)
  let lo := max c.interval.lower cell.interval.lower
  let hi := min c.interval.upper cell.interval.upper
  have lt : lo < hi := Fraction.Order.Basic.max_lt
    (Fraction.Order.Basic.lt_min c.proper (lc.trans_le xu))
    (Fraction.Order.Basic.lt_min (xl.trans_lt uc) cell.proper)
  let i : Interval.Bounds := ⟨lo, hi, lt.le⟩
  have a := Interval.Bisection.lower_lt_midpoint i lt
  have b := Interval.Bisection.midpoint_lt_upper i lt
  exact ⟨_, (Fraction.Order.Basic.le_max_right _ _).trans_lt a, b.trans_le (Fraction.Order.Basic.min_le_right _ _),
    positive _ ((Fraction.Order.Basic.le_max_left _ _).trans_lt a) (b.trans_le (Fraction.Order.Basic.min_le_left _ _))⟩

/-- Simultaneous feasibility anywhere strictly inside the cell in some finite ordered extension.

The zero polynomial as the point's equation admits every element of its retained finite field. -/
@[expose] def System (eqs pos : List CoordinatePolynomial) (cell : Interval.Proper.Cell) : Prop :=
  ∃ r : RationalOrderedRoot 0 cell.interval.lower cell.interval.upper,
    (∀ p ∈ eqs, evalPolyRing r.embedding.ringMap p r.point = 0) ∧
    (∀ q ∈ pos, r.order.Pos (evalPolyRing r.embedding.ringMap q r.point))

/-- A purely strict polynomial system is feasible in some finite ordered extension on an open cell
precisely when it has a rational witness inside that cell. -/
theorem strict_rational_iff (ps : List CoordinatePolynomial) (cell : Interval.Proper.Cell) :
    System [] ps cell ↔ ∃ x, cell.interval.lower < x ∧ x < cell.interval.upper ∧ ∀ q ∈ ps, 0 < q.eval x := by
  constructor
  · rintro ⟨r, _, pos⟩
    obtain ⟨c, fits, _, _, allPos⟩ := positive_neighborhood r ps pos
    have l := Interval.Bisection.lower_lt_midpoint c.interval c.proper
    have u := Interval.Bisection.midpoint_lt_upper c.interval c.proper
    exact ⟨_, fits.1.trans_lt l, u.trans_le fits.2, allPos _ l u⟩
  · rintro ⟨x, l, u, positive⟩
    let r := RationalOrderedRoot.of_rational (0 : CoordinatePolynomial) l u (DensePolynomial.eval_zero _)
    refine ⟨r, (fun _ h => nomatch h), ?_⟩
    intro q m
    rw [show r.point = r.embedding.ringMap.toFun x from RationalOrderedRoot.of_rational_point _ l u _,
      evalPolyRing_at_scalar]
    exact (r.scalar_pos_iff _).mpr (positive q m)

/-- A strict system is feasible precisely when one of the cached rational gap rows is entirely positive. -/
theorem strictSystem_iff_gap {ps : List CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (table : SignTable ps cell) :
    System [] ps cell ↔ ps.map (fun _ => (1 : Int)) ∈ table.firstSigns :: table.cuts.map CutSample.afterSigns := by
  apply (strict_rational_iff ps cell).trans
  constructor
  · rintro ⟨x, l, u, pos⟩
    have reg (s : CutSample ps) (_ : s ∈ table.cuts) : s.cut.compareRat x ≠ .eq := by
      intro eq
      obtain ⟨w⟩ := s.cut.inhabited
      have point := (s.cut.compareRat_eq_iff x w).mp eq
      have z := w.is_root
      change evalPolyRing w.embedding.ringMap s.cut.poly w.point = 0 at z
      rw [point, evalPolyRing_at_scalar] at z
      have atX := w.embedding_injective (z.trans w.embedding.ringMap.map_zero.symm)
      apply product_regular ps x (fun q m => (pos q m).ne')
      exact (congrArg (fun p : CoordinatePolynomial => p.eval x) s.defining).symm.trans atX
    obtain ⟨t, hit, tl, sides⟩ := probe_in_gap table.cuts x cell.interval.lower
      (fun s m => (table.refines s m).1) table.ordered reg
    have tu : t ≤ cell.interval.upper := by
      rcases hit with rfl | ⟨s, m, rfl⟩
      · exact cell.proper.le
      · exact (table.refines s m).2
    have vector := (probe_eq_ones ps t).mpr (by
      intro q m
      have same : Sign.Basic.sign (q.eval t) = Sign.Basic.sign (q.eval x) := by
        rcases Fraction.Order.Basic.le_total t x with tx | xt
        · exact table.sign_eq_on_gap tl tx u.le (fun s sm => (sides s sm).imp And.left And.right) m
        · exact (table.sign_eq_on_gap l.le xt tu (fun s sm => (sides s sm).imp And.right And.left) m).symm
      exact Sign.Basic.sign_eq_one_iff.mp (same.trans (Sign.Basic.sign_of_pos (pos q m))))
    rw [← vector]
    rcases hit with rfl | ⟨s, m, rfl⟩
    · rw [table.first_eq]
      exact .head _
    · exact .tail _ ((s.after_eq) ▸ Purelib.Data.List.Map.mem_map_of_mem (f := CutSample.afterSigns) m)
  · intro member
    rcases Purelib.Data.List.Membership.mem_cons.mp member with eq | m
    · apply interior_of_closed (le_refl _) cell.proper.le
      apply (probe_eq_ones _ _).mp
      exact table.first_eq.symm.trans eq.symm
    · obtain ⟨s, sm, eq⟩ := Purelib.Data.List.Map.mem_map.mp m
      have fits := table.refines s sm
      exact interior_of_closed (fits.1.trans s.cut.cell.proper.le) fits.2
        ((probe_eq_ones _ _).mp (s.after_eq.symm.trans eq))

/-- Decide simultaneous equations and strict inequalities by scanning root rows or, for purely strict systems, gaps. -/
def decideSystem (eqs pos : List CoordinatePolynomial) (cell : Interval.Proper.Cell)
    (lo : ∀ p ∈ eqs ++ pos, p.eval cell.interval.lower ≠ 0) (hi : ∀ p ∈ eqs ++ pos, p.eval cell.interval.upper ≠ 0) :
    Decidable (System eqs pos cell) := by
  cases eqs with
  | nil =>
    let table := buildSignTable pos cell lo hi
    letI := Purelib.Data.List.Membership.decideEq (pos.map (fun _ => (1 : Int)))
      (table.firstSigns :: table.cuts.map CutSample.afterSigns)
    exact decidable_of_iff _ (strictSystem_iff_gap table).symm
  | cons p ps =>
    letI := decideRootSystem (p :: ps) pos cell lo hi
    apply decidable_of_iff (RootSystem (p :: ps) pos cell)
    constructor
    · rintro ⟨r, eq, positive⟩
      exact ⟨r.of_equation (q := 0) (by rfl), eq, positive⟩
    · rintro ⟨r, eq, positive⟩
      let w := r.of_equation (eq p (.head _))
      exact ⟨r.of_equation (product_zero (ps := p :: ps) (.head _) w), eq, positive⟩

end Purelib.RootIsolation.Sturm

end
