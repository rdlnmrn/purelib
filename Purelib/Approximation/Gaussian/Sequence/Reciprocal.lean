module

public import Purelib.Approximation.Gaussian.Sequence
public import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Projective.Chordal.Separation
import Purelib.Geometry.Projective.Line.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite affine preparation of a sampled reciprocal from its homogeneous reading and geometric tail. -/

public section
namespace Purelib.Approximation.Gaussian.Sequence.ApproximationData

open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Projective
open Line (GaussianLine Proj)
open Chordal.Basic (chordalSq)

/-- A positive lower quadrance shared by all samples from the displayed index onward. -/
structure SampleFloor (source : ApproximationData) (start : Nat) where
  /-- Lower bound for the squared norms. -/
  lower : Rational
  /-- The bound excludes zero. -/
  positive : 0 < lower
  /-- Every retained sample at or beyond the start satisfies the bound. -/
  bounded : ∀ i, start ≤ i → lower ≤ normSq (source.sample i)

constructive_injectivity SampleFloor

/-- Outcome of inspecting one homogeneous reciprocal and the earlier samples on its original schedule. -/
inductive ReciprocalCheck (source : ApproximationData) (index : Nat) (point : GaussianLine) where
  /-- The entire original sample sequence admits affine reciprocal evaluation. -/
  | separated (floor : SampleFloor source 0)
  /-- The original schedule contains an exact pole at the displayed finite index. -/
  | pole (atIndex : Fin (index + 1)) (zero : source.sample atIndex.val = 0)
  /-- The observed distance from infinity does not pay for the remaining squared radius. -/
  | unresolved (unpaid : chordalSq point Proj.omega / 2 - source.radiusSq index ≤ 0)

constructive_injectivity ReciprocalCheck

/-- Extend a paid tail floor to index zero by testing each of the earlier rational samples. -/
@[expose] def coverEarlier (source : ApproximationData) : (n : Nat) → SampleFloor source n →
    Except {i : Fin n // source.sample i.val = 0} (SampleFloor source 0)
  | 0, tail => .ok tail
  | n + 1, tail =>
    let z := source.sample n
    if zero : z = 0 then .error ⟨⟨n, Nat.lt_succ_self n⟩, zero⟩
    else
      let q := normSq z
      let extended : SampleFloor source n := ⟨min q tail.lower, Basic.lt_min (normSq_pos zero) tail.positive, by
        intro i order
        cases Nat.eq_or_lt_of_le order with
        | inl eq => exact eq ▸ Basic.min_le_left q tail.lower
        | inr lt => exact (Basic.min_le_right q tail.lower).trans (tail.bounded i lt)⟩
      match coverEarlier source n extended with
      | .ok floor => .ok floor
      | .error hit => .error ⟨⟨hit.val.val, Nat.lt_succ_of_lt hit.val.isLt⟩, hit.property⟩

/-- The distance from infinity of a homogeneous reciprocal gives a squared-norm floor on its original tail. -/
theorem reciprocal_tail (source : ApproximationData) (index : Nat) (point : GaussianLine)
    (reading : point = ⟨1, source.sample index⟩) (i : Nat) (later : index ≤ i) :
    chordalSq point Proj.omega / 2 - source.radiusSq index ≤ normSq (source.sample i) := by
  let center := Proj.affine (source.sample index)
  have distance := Chordal.Basic.chordalSq_invert_one center (Proj.affine 0)
  rw [Line.Matrix.act_invert_one, Line.Matrix.act_invert_one] at distance
  have gap : chordalSq point Proj.omega = chordalSq center (Proj.affine 0) := reading ▸ distance
  rw [gap]
  apply Chordal.normSq_lower_of_chordalSq_zero (radiusSq := source.radiusSq index)
    (Line.Gaussian.Proj.affine_hasNonzeroCoordinate (source.sample index))
  · rw [Chordal.Basic.chordalSq_comm]
    exact (Chordal.Affine.chordalSq_affine_le_normSq _ _).trans (source.later_close later)
  · exact (Chordal.zeroFloor_budget center (source.radiusSq index)).le

/-- Prepare all affine samples from one displayed homogeneous reciprocal reading.

A paid distance to infinity covers the entire tail by the original geometric radius. Earlier samples are checked
individually and retain their original indices, including an exact zero encountered before the paid tail. -/
@[expose] def checkReciprocal (source : ApproximationData) (index : Nat) (point : GaussianLine)
    (reading : point = ⟨1, source.sample index⟩) : ReciprocalCheck source index point := by
  if zero : point.q = 0 then
    exact .pole ⟨index, Nat.lt_succ_self index⟩ ((congrArg Proj.q reading).symm.trans zero)
  else
    let lower := chordalSq point Proj.omega / 2 - source.radiusSq index
    if paid : 0 < lower then
      match coverEarlier source index ⟨lower, paid, reciprocal_tail source index point reading⟩ with
      | .ok floor => exact .separated floor
      | .error hit => exact .pole ⟨hit.val.val, Nat.lt_succ_of_lt hit.val.isLt⟩ hit.property
    else exact .unresolved (le_of_not_gt paid)

/-- A pole at the inspected stage is reported at that exact original index, independently of the tail radius. -/
theorem checkReciprocal_zero (source : ApproximationData) (index : Nat) (point : GaussianLine)
    (reading : point = ⟨1, source.sample index⟩) (zero : source.sample index = 0) :
    source.checkReciprocal index point reading = .pole ⟨index, Nat.lt_succ_self index⟩ zero := by
  unfold checkReciprocal
  rw [dite_eq_left ((congrArg Proj.q reading).trans zero)]

/-- A paid chordal reading and a pole-free strict prefix suffice for a uniform floor at every original index.
The inspected stage itself is already nonzero from the positive tail floor. -/
theorem checkReciprocal_separated (source : ApproximationData) (index : Nat) (point : GaussianLine)
    (reading : point = ⟨1, source.sample index⟩)
    (paid : 0 < chordalSq point Proj.omega / 2 - source.radiusSq index)
    (earlier : ∀ i : Fin index, source.sample i.val ≠ 0) :
    ∃ floor, source.checkReciprocal index point reading = .separated floor := by
  have nonzeroAtIndex : source.sample index ≠ 0 := fun zero =>
    (paid.trans_le (reciprocal_tail source index point reading index (Nat.le_refl _))).ne'
      (by rw [zero, normSq_zero])
  cases result : source.checkReciprocal index point reading with
  | separated floor => exact ⟨floor, rfl⟩
  | pole i zero =>
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with
    | inl lt => exact (earlier ⟨i.val, lt⟩ zero).elim
    | inr eq => exact (nonzeroAtIndex (eq ▸ zero)).elim
  | unresolved unpaid => exact (not_le_of_gt paid unpaid).elim

end Purelib.Approximation.Gaussian.Sequence.ApproximationData
