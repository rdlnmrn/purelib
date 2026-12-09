module

public import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! The union of the two coordinate axes in the Gaussian rationals. -/

public section
namespace Purelib.Data.Gaussian.Basic.Canonical

/-- At least one coordinate vanishes. -/
@[expose] def OnAxis (z : Canonical) : Prop := z.im = 0 ∨ z.re = 0

/-- Conjugation preserves the union of the coordinate axes in both directions. -/
theorem OnAxis.conj_iff {z : Canonical} : z.conj.OnAxis ↔ z.OnAxis := by
  constructor
  · intro h
    cases h with
    | inl hi =>
      left
      change -z.im = 0 at hi
      exact (neg_neg z.im).symm.trans ((congrArg (- ·) hi).trans neg_zero)
    | inr hr => exact Or.inr hr
  · intro axis
    cases axis with
    | inl hi =>
      left
      change -z.im = 0
      rw [hi, neg_zero]
    | inr hr => exact Or.inr hr

/-- Conjugation preserves the union of the coordinate axes. -/
theorem OnAxis.conj {z : Canonical} (axis : z.OnAxis) : z.conj.OnAxis :=
  OnAxis.conj_iff.mpr axis

/-- Negation preserves the union of the coordinate axes in both directions. -/
theorem OnAxis.neg_iff {z : Canonical} : (-z).OnAxis ↔ z.OnAxis := by
  constructor
  · intro h
    cases h with
    | inl hi =>
      left
      change -z.im = 0 at hi
      exact (neg_neg z.im).symm.trans ((congrArg (- ·) hi).trans neg_zero)
    | inr hr =>
      right
      change -z.re = 0 at hr
      exact (neg_neg z.re).symm.trans ((congrArg (- ·) hr).trans neg_zero)
  · intro h
    cases h with
    | inl hi => left; change -z.im = 0; rw [hi, neg_zero]
    | inr hr => right; change -z.re = 0; rw [hr, neg_zero]

/-- Products of axis-aligned Gaussian rationals are axis-aligned. -/
theorem OnAxis.mul {u v : Canonical} (left : u.OnAxis) (right : v.OnAxis) : (u * v).OnAxis := by
  rcases left with ui | ur <;> rcases right with vi | vr
  · left; rw [mul_im, ui, vi]; ring1
  · right; rw [mul_re, ui, vr]; ring1
  · right; rw [mul_re, ur, vi]; ring1
  · left; rw [mul_im, ur, vr]; ring1

end Purelib.Data.Gaussian.Basic.Canonical
