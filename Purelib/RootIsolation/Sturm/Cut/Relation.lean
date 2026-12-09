module

public import Purelib.RootIsolation.Sturm.Cut.Rational

/-! Extensional equality, rational separators and transport between singleton cuts. -/

public section

namespace Purelib.RootIsolation.Sturm.Cut

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Algebra.Galois
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex

/-- Two cuts agree at every rational probe. -/
@[expose] def SameCut (a b : SingletonCut) : Prop := ∀ t, a.compareRat t = b.compareRat t

/-- A rational coordinate lies strictly between the two cuts. -/
@[expose] def CutLt (a b : SingletonCut) : Prop := ∃ t, a.compareRat t = .lt ∧ b.compareRat t = .gt

/-- Each cut agrees with itself. -/
theorem sameCut_refl (c : SingletonCut) : SameCut c c := fun _ => rfl

/-- Agreement on rational probes is symmetric. -/
theorem sameCut_symm {a b : SingletonCut} (h : SameCut a b) : SameCut b a := fun t => (h t).symm

/-- Agreement on rational probes is transitive. -/
theorem sameCut_trans {a b c : SingletonCut} (ab : SameCut a b) (bc : SameCut b c) : SameCut a c :=
  fun t => (ab t).trans (bc t)

/-- No rational coordinate separates a cut from itself. -/
theorem cutLt_irrefl (c : SingletonCut) : ¬ CutLt c c := by
  rintro ⟨_, l, g⟩
  cases l.symm.trans g

namespace SingletonCut

/-- A smaller rational probe remains below the cut. -/
theorem gt_of_le {c : SingletonCut} {s t : Rational} (le : s ≤ t) (gt : c.compareRat t = .gt) :
    c.compareRat s = .gt := by
  obtain ⟨r⟩ := c.inhabited
  exact (c.compareRat_gt_iff s r).mpr (r.order.lt_of_le_of_lt
    (r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr le))
    ((c.compareRat_gt_iff t r).mp gt))

/-- A larger rational probe remains above the cut. -/
theorem lt_of_le {c : SingletonCut} {s t : Rational} (lt : c.compareRat s = .lt) (le : s ≤ t) :
    c.compareRat t = .lt := by
  obtain ⟨r⟩ := c.inhabited
  exact (c.compareRat_lt_iff t r).mpr (r.order.lt_of_lt_of_le ((c.compareRat_lt_iff s r).mp lt)
    (r.embedding.le ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_le_iff _ _).mpr le)))

/-- Strict containment of the root described by a cut, tested at the two rational endpoints. -/
@[expose] def Inside (c : SingletonCut) (cell : Interval.Proper.Cell) : Prop :=
  c.compareRat cell.interval.lower = .gt ∧ c.compareRat cell.interval.upper = .lt

/-- The root lies inside its defining cell. -/
theorem inside_self (c : SingletonCut) : c.Inside c.cell := by
  obtain ⟨r⟩ := c.inhabited
  exact ⟨(c.compareRat_gt_iff _ r).mpr r.above, (c.compareRat_lt_iff _ r).mpr r.below⟩

/-- Every realization of the cut is a root of the indicated polynomial. -/
abbrev Vanishes (c : SingletonCut) (p : CoordinatePolynomial) :=
  ∀ r : c.Root, evalPolyRing r.embedding.ringMap p r.point = 0

/-- Use the same field, order, and point inside another cell where a different polynomial vanishes. -/
@[expose] def rootIn {c : SingletonCut} {p : CoordinatePolynomial} {cell : Interval.Proper.Cell}
    (vanishes : c.Vanishes p) (inside : c.Inside cell) (r : c.Root) :
    RationalOrderedRoot p cell.interval.lower cell.interval.upper :=
  { r with is_root := vanishes r, above := (c.compareRat_gt_iff _ r).mp inside.1,
           below := (c.compareRat_lt_iff _ r).mp inside.2 }

/-- Changing the defining polynomial and cell around the same realization preserves every coordinate comparison. -/
theorem sameCut_of_inside {c d : SingletonCut} (vanishes : c.Vanishes d.poly) (inside : c.Inside d.cell) :
    SameCut c d := by
  obtain ⟨r⟩ := c.inhabited
  let w := rootIn vanishes inside r
  intro t
  cases h : c.compareRat t with
  | lt => exact ((d.compareRat_lt_iff t w).mpr ((c.compareRat_lt_iff t r).mp h)).symm
  | eq => exact ((d.compareRat_eq_iff t w).mpr ((c.compareRat_eq_iff t r).mp h)).symm
  | gt => exact ((d.compareRat_gt_iff t w).mpr ((c.compareRat_gt_iff t r).mp h)).symm

/-- Reinterpreting a realization in a singleton of another polynomial preserves its polynomial signs. -/
theorem evalSign_of_inside {c d : SingletonCut} (vanishes : c.Vanishes d.poly) (inside : c.Inside d.cell)
    (q : CoordinatePolynomial) : c.evalSign q = d.evalSign q := by
  obtain ⟨r⟩ := c.inhabited
  let w := rootIn vanishes inside r
  have z := (c.evalSign_eq_zero_iff q r).trans (d.evalSign_eq_zero_iff q w).symm
  have p := (c.evalSign_positive_iff q r).trans (d.evalSign_positive_iff q w).symm
  cases h : c.evalSign q with
  | positive => exact (p.mp h).symm
  | zero => exact (z.mp h).symm
  | negative =>
    cases k : d.evalSign q with
    | negative => rfl
    | zero => cases h.symm.trans (z.mpr k)
    | positive => cases h.symm.trans (p.mpr k)

/-- A realization shared between two cells of the same polynomial has the same multiplicity. -/
theorem multiplicity_of_inside {c d : SingletonCut} (samePoly : c.poly = d.poly) (inside : c.Inside d.cell) :
    c.multiplicity = d.multiplicity := by
  obtain ⟨r⟩ := c.inhabited
  let w := rootIn (fun x => (congrArg (fun p => evalPolyRing x.embedding.ringMap p x.point) samePoly.symm).trans
    x.is_root) inside r
  have h2 : Purelib.Polynomial.Dense.HasRootOrder
      (Purelib.Polynomial.Dense.Map.map r.embedding.ringMap.toFun d.poly) r.point d.multiplicity :=
    (d.multiplicity_spec w).2.2
  rw [← samePoly] at h2
  exact (c.multiplicity_spec r).2.2.unique r.order.charZero h2

/-- Refining a singleton cut's isolating interval preserves its rational probes, signs, and multiplicity. -/
theorem sameCut_of_refines {c d : SingletonCut} (samePoly : d.poly = c.poly)
    (fits : d.cell.interval.Refines c.cell.interval) :
    SameCut d c ∧ d.multiplicity = c.multiplicity ∧ ∀ q, d.evalSign q = c.evalSign q := by
  have vanishes : d.Vanishes c.poly := fun r =>
    (congrArg (fun p => evalPolyRing r.embedding.ringMap p r.point) samePoly.symm).trans r.is_root
  have inside : d.Inside c.cell := ⟨gt_of_le fits.1 d.inside_self.1, lt_of_le d.inside_self.2 fits.2⟩
  exact ⟨sameCut_of_inside vanishes inside, multiplicity_of_inside samePoly inside, evalSign_of_inside vanishes inside⟩

end SingletonCut

/-- Strict separation is transitive even when the roots are realized in different fields. -/
theorem cutLt_trans {a b c : SingletonCut} (ab : CutLt a b) (bc : CutLt b c) : CutLt a c := by
  obtain ⟨s, as', bs⟩ := ab
  obtain ⟨t, bt, ct⟩ := bc
  obtain ⟨r⟩ := b.inhabited
  have st := r.order.lt_trans ((b.compareRat_gt_iff s r).mp bs) ((b.compareRat_lt_iff t r).mp bt)
  have le := ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_lt_iff s t).mp
    ((r.embedding.lt_iff s t).mp st)).le
  exact ⟨s, as', SingletonCut.gt_of_le le ct⟩

/-- Strict separation is asymmetric. -/
theorem cutLt_asymm {a b : SingletonCut} (ab : CutLt a b) : ¬ CutLt b a :=
  fun ba => cutLt_irrefl a (cutLt_trans ab ba)

/-- Coinciding cuts cannot have a strict rational separator. -/
theorem SameCut.not_lt {a b : SingletonCut} (same : SameCut a b) : ¬ CutLt a b := by
  rintro ⟨t, lt, gt⟩
  cases lt.symm.trans ((same t).trans gt)

/-- Coinciding cuts respect strict separation on the left. -/
theorem SameCut.cutLt_congr_left {a b c : SingletonCut} (same : SameCut a b) (h : CutLt a c) : CutLt b c := by
  obtain ⟨t, lt, gt⟩ := h
  exact ⟨t, (same t).symm.trans lt, gt⟩

/-- Coinciding cuts respect strict separation on the right. -/
theorem SameCut.cutLt_congr_right {a b c : SingletonCut} (same : SameCut b c) (h : CutLt a b) : CutLt a c := by
  obtain ⟨t, lt, gt⟩ := h
  exact ⟨t, lt, (same t).symm.trans gt⟩

end Purelib.RootIsolation.Sturm.Cut

end
