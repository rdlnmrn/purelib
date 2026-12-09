module

public import Purelib.RootIsolation.Sturm.Cut.Relation
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.RootIsolation.Sturm.Count.Singleton
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-! Bounded cross-polynomial comparison by following two roots through a common product subdivision. -/

public section

namespace Purelib.RootIsolation.Sturm.Cut

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Count.Basic (cellCount2)
open EventPartition (Subdivision)
open Purelib.Data.List.Membership (mem_append)

private def Reading (a b : SingletonCut) : Ordering → Prop
  | .lt => CutLt a b
  | .eq => SameCut a b ∧ ∀ q, a.evalSign q = b.evalSign q
  | .gt => CutLt b a

private abbrev Result (a b : SingletonCut) := {o : Ordering // Reading a b o}

private def coincide {a b c : SingletonCut}
    (za : a.Vanishes c.poly) (ia : a.Inside c.cell) (zb : b.Vanishes c.poly) (ib : b.Inside c.cell) : Result a b :=
  ⟨.eq, sameCut_trans (SingletonCut.sameCut_of_inside za ia) (sameCut_symm (SingletonCut.sameCut_of_inside zb ib)),
    fun q => (SingletonCut.evalSign_of_inside za ia q).trans (SingletonCut.evalSign_of_inside zb ib q).symm⟩

private theorem above_of_regular {c : SingletonCut} {p : CoordinatePolynomial} (zero : c.Vanishes p)
    {t : Rational} (clear : p.eval t ≠ 0) (notBelow : ¬ c.compareRat t = .lt) : c.compareRat t = .gt := by
  cases h : c.compareRat t with
  | lt => exact (notBelow h).elim
  | gt => rfl
  | eq =>
    obtain ⟨r⟩ := c.inhabited
    have z := zero r
    rw [(c.compareRat_eq_iff _ r).mp h] at z
    exact (clear ((evalPolyRing_at_scalar_zero_iff _ r.embedding_injective p t).mp z)).elim

private def descend {p : CoordinatePolynomial} (nz : p.isZero = false) (a b : SingletonCut)
    (za : a.Vanishes p) (zb : b.Vanishes p) (depth : Nat) (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (ia : a.Inside cell) (ib : b.Inside cell)
    (resolved : ∀ c ∈ (Subdivision.build (.constant 1) p nz depth cell).leaves,
      cellCount2 p c = 0 ∨ cellCount2 p c = 2) : Result a b :=
  if two : cellCount2 p cell = 2 then coincide (c := ⟨p, cell, lo, hi, two⟩) za ia zb ib
  else match depth with
  | 0 => by
    have empty := (resolved cell (.head _)).resolve_right two
    exact False.elim (by
      obtain ⟨r⟩ := a.inhabited
      exact (Count.zero_iff_no_root cell lo hi).mp empty ⟨SingletonCut.rootIn za ia r⟩)
  | d + 1 => by
    let split := EventPartition.Cut.safeSplit (.constant 1) p nz cell
    have clear := query_cut_clear nz cell
    if al : a.compareRat split.cut = .lt then
      if bl : b.compareRat split.cut = .lt then
        exact descend nz a b za zb d split.leftCell lo clear ⟨ia.1, al⟩ ⟨ib.1, bl⟩
          (fun c m => resolved c (mem_append.mpr (.inl m)))
      else exact ⟨.lt, split.cut, al, above_of_regular zb clear bl⟩
    else
      have ar := above_of_regular za clear al
      if bl : b.compareRat split.cut = .lt then exact ⟨.gt, split.cut, bl, ar⟩
      else
        exact descend nz a b za zb d split.rightCell clear hi ⟨ar, ia.2⟩ ⟨above_of_regular zb clear bl, ib.2⟩
          (fun c m => resolved c (mem_append.mpr (.inr m)))

private def regularBefore (p : CoordinatePolynomial) (nz : p.isZero = false) (l : Rational) :
    {x : Rational // x < l ∧ p.eval x ≠ 0} := by
  have lower : l - 1 < l := (Fraction.Order.Arithmetic.sub_lt_sub_left_direct
    (by decide : (0 : Rational) < 1) l).trans_eq (by ring1)
  let cell : Interval.Proper.Cell := ⟨⟨_, _, lower.le⟩, lower⟩
  let cut := EventPartition.Cut.safeSplit (.constant 1) p nz cell
  exact ⟨cut.cut, cut.upperLt, query_cut_clear nz cell⟩

private def regularAfter (p : CoordinatePolynomial) (nz : p.isZero = false) (u : Rational) :
    {y : Rational // u < y ∧ p.eval y ≠ 0} := by
  have upper : u < u + 1 := (add_zero u).symm.trans_lt (Fraction.Order.Arithmetic.add_lt_add_left_direct
    (by decide : (0 : Rational) < 1) u)
  let cell : Interval.Proper.Cell := ⟨⟨_, _, upper.le⟩, upper⟩
  let cut := EventPartition.Cut.safeSplit (.constant 1) p nz cell
  exact ⟨cut.cut, cut.lowerLt, query_cut_clear nz cell⟩

private def runOnCell {p : CoordinatePolynomial} (nz : p.isZero = false) (a b : SingletonCut)
    (za : a.Vanishes p) (zb : b.Vanishes p) (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    (ia : a.Inside cell) (ib : b.Inside cell) : Result a b :=
  descend nz a b za zb (Count.isolationDepth p nz cell) cell lo hi ia ib
    (fun c m => ((Count.resolved cell lo hi (Nat.le_refl _) c m).imp And.left And.left))

private def onEnclosure (a b : SingletonCut) (p : CoordinatePolynomial) (nz : p.isZero = false)
    (za : a.Vanishes p) (zb : b.Vanishes p) : Result a b := by
  let lower := min a.cell.interval.lower b.cell.interval.lower
  let upper := max a.cell.interval.upper b.cell.interval.upper
  let x := regularBefore p nz lower
  let y := regularAfter p nz upper
  have al : x.val ≤ a.cell.interval.lower := x.property.1.le.trans (Fraction.Order.Basic.min_le_left _ _)
  have bl : x.val ≤ b.cell.interval.lower := x.property.1.le.trans (Fraction.Order.Basic.min_le_right _ _)
  have au : a.cell.interval.upper ≤ y.val := (Fraction.Order.Basic.le_max_left _ _).trans y.property.1.le
  have bu : b.cell.interval.upper ≤ y.val := (Fraction.Order.Basic.le_max_right _ _).trans y.property.1.le
  have xy := (al.trans_lt a.cell.proper).trans_le au
  let cell : Interval.Proper.Cell := ⟨⟨x.val, y.val, xy.le⟩, xy⟩
  exact runOnCell nz a b za zb cell x.property.2 y.property.2
    ⟨SingletonCut.gt_of_le (c := a) al a.inside_self.1, SingletonCut.lt_of_le (c := a) a.inside_self.2 au⟩
    ⟨SingletonCut.gt_of_le (c := b) bl b.inside_self.1, SingletonCut.lt_of_le (c := b) b.inside_self.2 bu⟩

private def compareRoots (a b : SingletonCut) : Result a b := by
  if before : a.cell.interval.upper ≤ b.cell.interval.lower then
    exact ⟨.lt, a.cell.interval.upper, a.inside_self.2, SingletonCut.gt_of_le (c := b) before b.inside_self.1⟩
  else if after : b.cell.interval.upper ≤ a.cell.interval.lower then
    exact ⟨.gt, b.cell.interval.upper, b.inside_self.2, SingletonCut.gt_of_le (c := a) after a.inside_self.1⟩
  else if shared : a.compareRat b.cell.interval.lower = .gt ∧ a.compareRat b.cell.interval.upper = .lt ∧
      a.evalSign b.poly = .zero then
    exact coincide (c := b) (fun r => (a.evalSign_eq_zero_iff _ r).mp shared.2.2) ⟨shared.1, shared.2.1⟩
      (fun r => r.is_root) b.inside_self
  else
    let p := a.poly * b.poly
    have nz : p.isZero = false := DensePolynomial.isZero_mul_eq_false
      (DensePolynomial.isZero_false_of_eval_ne a.lowerClear) (DensePolynomial.isZero_false_of_eval_ne b.lowerClear)
    have za : a.Vanishes p := by
      intro r
      change evalPolyRing r.embedding.ringMap (a.poly * b.poly) r.point = 0
      rw [evalPolyRing_mul charZero_rational,
        show evalPolyRing r.embedding.ringMap a.poly r.point = 0 from r.is_root, zero_mul]
    have zb : b.Vanishes p := by
      intro r
      change evalPolyRing r.embedding.ringMap (a.poly * b.poly) r.point = 0
      rw [evalPolyRing_mul charZero_rational,
        show evalPolyRing r.embedding.ringMap b.poly r.point = 0 from r.is_root, mul_zero]
    exact onEnclosure a b p nz za zb

/-- Compare two cuts of arbitrary polynomials using a coefficient-bounded rational subdivision. -/
def compare (a b : SingletonCut) : Ordering := (compareRoots a b).val

/-- Strict outcomes provide rational separators; equality gives agreement at every rational probe. -/
theorem compare_spec (a b : SingletonCut) :
    match compare a b with
    | .lt => CutLt a b
    | .eq => SameCut a b
    | .gt => CutLt b a := by
  have spec := (compareRoots a b).property
  change Reading a b (compare a b) at spec
  cases h : compare a b <;> rw [h] at spec
  · exact spec
  · exact spec.1
  · exact spec

/-- Equality of the decidable comparison is precisely extensional equality. -/
theorem compare_eq_iff (a b : SingletonCut) : compare a b = .eq ↔ SameCut a b := by
  have spec := compare_spec a b
  cases h : compare a b <;> rw [h] at spec
  · exact ⟨(fun e => nomatch e), fun same => (same.not_lt spec).elim⟩
  · exact ⟨fun _ => spec, fun _ => rfl⟩
  · exact ⟨(fun e => nomatch e), fun same => ((sameCut_symm same).not_lt spec).elim⟩

instance (a b : SingletonCut) : Decidable (SameCut a b) :=
  decidable_of_iff (compare a b = .eq) (compare_eq_iff a b)

/-- A strictly smaller result is equivalent to a rational separator in increasing order. -/
theorem compare_lt_iff (a b : SingletonCut) : compare a b = .lt ↔ CutLt a b := by
  have spec := compare_spec a b
  cases h : compare a b <;> rw [h] at spec
  · exact ⟨fun _ => spec, fun _ => rfl⟩
  · exact ⟨(fun e => nomatch e), fun lt => (spec.not_lt lt).elim⟩
  · exact ⟨(fun e => nomatch e), fun lt => (cutLt_irrefl a (cutLt_trans lt spec)).elim⟩

/-- A strictly greater result is equivalent to a rational separator in decreasing order. -/
theorem compare_gt_iff (a b : SingletonCut) : compare a b = .gt ↔ CutLt b a := by
  have spec := compare_spec a b
  cases h : compare a b <;> rw [h] at spec
  · exact ⟨(fun e => nomatch e), fun lt => (cutLt_irrefl a (cutLt_trans spec lt)).elim⟩
  · exact ⟨(fun e => nomatch e), fun lt => ((sameCut_symm spec).not_lt lt).elim⟩
  · exact ⟨fun _ => spec, fun _ => rfl⟩

instance (a b : SingletonCut) : Decidable (CutLt a b) :=
  decidable_of_iff (compare a b = .lt) (compare_lt_iff a b)

/-- Comparing a cut with itself always yields equality. -/
theorem compare_refl (c : SingletonCut) : compare c c = .eq :=
  (compare_eq_iff c c).mpr (sameCut_refl c)

/-- Reversing the arguments reverses the comparison outcome. -/
theorem compare_swap (a b : SingletonCut) : compare b a = (compare a b).swap := by
  cases h : compare a b
  · exact (compare_gt_iff b a).mpr ((compare_lt_iff a b).mp h)
  · exact (compare_eq_iff b a).mpr (sameCut_symm ((compare_eq_iff a b).mp h))
  · exact (compare_lt_iff b a).mpr ((compare_gt_iff a b).mp h)

/-- Coinciding cuts of the same defining polynomial have identical multiplicities. -/
theorem multiplicity_eq_of_sameCut {a b : SingletonCut} (same : SameCut a b) (samePoly : a.poly = b.poly) :
    a.multiplicity = b.multiplicity :=
  SingletonCut.multiplicity_of_inside samePoly ⟨(same _).trans b.inside_self.1, (same _).trans b.inside_self.2⟩

/-- Coinciding cuts give the same sign for every rational polynomial. -/
theorem evalSign_congr {a b : SingletonCut} (same : SameCut a b) (q : CoordinatePolynomial) :
    a.evalSign q = b.evalSign q := by
  have spec := (compareRoots a b).property
  change Reading a b (compare a b) at spec
  rw [(compare_eq_iff a b).mpr same] at spec
  exact spec.2 q

/-- Coinciding cuts identify equal points whenever both are realized in a common explicit ordered field. -/
theorem sameCut_eq_in_extension {a b : SingletonCut} (same : SameCut a b) {dim : Nat}
    {field : FinFieldExt Rational dim} (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (positive : ∀ {q : Rational}, 0 < q → ord.Pos (AlgElem.scalar q)) {x y : AlgElem field.toFinAlgebra}
    (zx : evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) a.poly x = 0)
    (ix : ord.Lt (AlgElem.scalar a.cell.interval.lower) x ∧ ord.Lt x (AlgElem.scalar a.cell.interval.upper))
    (zy : evalPolyRing (AlgElem.scalarRingMap field.toFinAlgebra) b.poly y = 0)
    (iy : ord.Lt (AlgElem.scalar b.cell.interval.lower) y ∧ ord.Lt y (AlgElem.scalar b.cell.interval.upper)) :
    x = y := by
  let rx : a.Root := ⟨dim, field, ord, positive, x, zx, ix.1, ix.2⟩
  let ry : b.Root := ⟨dim, field, ord, positive, y, zy, iy.1, iy.2⟩
  have zero := (evalSign_congr same b.poly).trans ((b.evalSign_eq_zero_iff _ ry).mpr zy)
  exact Count.singleton_unique b.cell b.singleton (.inl b.lowerClear) ry x ((a.evalSign_eq_zero_iff _ rx).mp zero)
    (ord.le_of_lt ((a.compareRat_gt_iff _ rx).mp ((same _).trans b.inside_self.1)))
    (ord.le_of_lt ((a.compareRat_lt_iff _ rx).mp ((same _).trans b.inside_self.2)))

/-- Non-strict order on singleton cuts: either separated strictly or coinciding at every rational probe. -/
@[expose] def CutLe (a b : SingletonCut) : Prop := CutLt a b ∨ SameCut a b

/-- Every cut is less than or equal to itself. -/
theorem cutLe_refl (c : SingletonCut) : CutLe c c := .inr (sameCut_refl c)

/-- Non-strict cut order is transitive. -/
theorem cutLe_trans {a b c : SingletonCut} (ab : CutLe a b) (bc : CutLe b c) : CutLe a c := by
  rcases ab with lt | eq
  · rcases bc with lt' | eq'
    · exact .inl (cutLt_trans lt lt')
    · exact .inl (eq'.cutLt_congr_right lt)
  · rcases bc with lt' | eq'
    · exact .inl ((sameCut_symm eq).cutLt_congr_left lt')
    · exact .inr (sameCut_trans eq eq')

/-- Antisymmetry of `CutLe` up to extensional cut equality. -/
theorem cutLe_antisymm {a b : SingletonCut} (ab : CutLe a b) (ba : CutLe b a) : SameCut a b := by
  rcases ab with lt | eq
  · rcases ba with lt' | eq'
    · exact (cutLt_asymm lt lt').elim
    · exact sameCut_symm eq'
  · exact eq

/-- `CutLe a b` holds if and only if `compare a b ≠ .gt`. -/
theorem compare_ne_gt_iff (a b : SingletonCut) : compare a b ≠ .gt ↔ CutLe a b := by
  have spec := compare_spec a b
  cases h : compare a b <;> rw [h] at spec
  · exact ⟨fun _ => .inl spec, fun _ => by decide⟩
  · exact ⟨fun _ => .inr spec, fun _ => by decide⟩
  · refine ⟨fun ne => (ne rfl).elim, fun le => ?_⟩
    rcases le with lt | eq
    · exact (cutLt_asymm lt spec).elim
    · exact ((sameCut_symm eq).not_lt spec).elim

instance (a b : SingletonCut) : Decidable (CutLe a b) :=
  decidable_of_iff (compare a b ≠ .gt) (compare_ne_gt_iff a b)

/-- Totality of `CutLe`. -/
theorem cutLe_total (a b : SingletonCut) : CutLe a b ∨ CutLe b a := by
  have spec := compare_spec a b
  cases h : compare a b <;> rw [h] at spec
  · exact .inl (.inl spec)
  · exact .inl (.inr spec)
  · exact .inr (.inl spec)

/-- If `CutLe a b` and `b < t`, then `a < t`. -/
theorem CutLe.compareRat_lt {a b : SingletonCut} (le : CutLe a b) {t : Rational}
    (hb : b.compareRat t = .lt) : a.compareRat t = .lt := by
  rcases le with ⟨s, as', bs⟩ | eq
  · obtain ⟨r⟩ := b.inhabited
    have st := r.order.lt_trans ((b.compareRat_gt_iff s r).mp bs) ((b.compareRat_lt_iff t r).mp hb)
    have sle := ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff s t).mp
      ((r.embedding.lt_iff s t).mp st)).le
    exact SingletonCut.lt_of_le as' sle
  · exact (eq t).trans hb

/-- If `CutLt a b` and `a` is not strictly below `t`, then `t < b`. -/
theorem CutLt.compareRat_gt_of_not_lt {a b : SingletonCut} (ab : CutLt a b) {t : Rational}
    (hNotLt : a.compareRat t ≠ .lt) : b.compareRat t = .gt := by
  obtain ⟨s, as', bs⟩ := ab
  obtain ⟨r⟩ := a.inhabited
  have hSr := (a.compareRat_lt_iff s r).mp as'
  have hTr : r.order.Le (r.embedding.ringMap.toFun t) r.point := by
    cases hc : a.compareRat t with
    | lt => exact (hNotLt hc).elim
    | eq => rw [(a.compareRat_eq_iff t r).mp hc]; exact r.order.le_refl _
    | gt => exact r.order.le_of_lt ((a.compareRat_gt_iff t r).mp hc)
  have hTs := ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff t s).mp
    ((r.embedding.lt_iff t s).mp (r.order.lt_of_le_of_lt hTr hSr))).le
  exact SingletonCut.gt_of_le hTs bs

/-- If `CutLe a b` and `t < a`, then `t < b`. -/
theorem CutLe.compareRat_gt {a b : SingletonCut} (le : CutLe a b) {t : Rational}
    (ha : a.compareRat t = .gt) : b.compareRat t = .gt := by
  rcases le with lt | eq
  · exact lt.compareRat_gt_of_not_lt (by rw [ha]; decide)
  · exact (eq t).symm.trans ha

/-- Rational-threshold characterization of `CutLe`: if every rational strictly above `b` is strictly above `a`,
then `CutLe a b`. -/
theorem cutLe_of_compareRat_lt_imp {a b : SingletonCut}
    (h : ∀ t : Rational, b.compareRat t = .lt → a.compareRat t = .lt) : CutLe a b := by
  have spec := compare_spec a b
  cases hc : compare a b <;> rw [hc] at spec
  · exact .inl spec
  · exact .inr spec
  · obtain ⟨t, bt, at'⟩ := spec
    cases (h t bt).symm.trans at'

end Purelib.RootIsolation.Sturm.Cut

end
