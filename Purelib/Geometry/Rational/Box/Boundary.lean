module

public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! Exact boundary predicate and interior-or-boundary trichotomy for rational boxes. -/

namespace Purelib.Geometry.Rational.Box.Boundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)

/-- Exact coordinate predicate for the boundary of a constructive box. -/
@[expose] public def OnBoxBoundary (box : Box) (z : Canonical) : Prop :=
  box.Contains z ∧
    (z.re = box.xLower ∨ z.re = box.xUpper ∨
      z.im = box.yLower ∨ z.im = box.yUpper)

/-- Decide whether a Gaussian point lies in the box and on at least one of its four sides. -/
public instance onBoxBoundaryDecidable (box : Box) (z : Canonical) :
    Decidable (OnBoxBoundary box z) := by
  unfold OnBoxBoundary
  infer_instance

/-- Closed box membership is equivalent to lying in the strict interior or on an actual boundary side. -/
public theorem strict_or_boundary (box : Box) (point : Canonical) :
    box.Contains point ↔ box.StrictContains point ∨ OnBoxBoundary box point := by
  constructor
  · intro inside
    have strict {a b : Rational} (order : a ≤ b) (unequal : a ≠ b) : a < b :=
      ⟨order, fun reverse => unequal (Purelib.Data.Rat.Fraction.Order.Basic.le_antisymm a b order reverse)⟩
    by_cases left : point.re = box.xLower
    · exact Or.inr ⟨inside, Or.inl left⟩
    by_cases right : point.re = box.xUpper
    · exact Or.inr ⟨inside, Or.inr (Or.inl right)⟩
    by_cases bottom : point.im = box.yLower
    · exact Or.inr ⟨inside, Or.inr (Or.inr (Or.inl bottom))⟩
    by_cases top : point.im = box.yUpper
    · exact Or.inr ⟨inside, Or.inr (Or.inr (Or.inr top))⟩
    exact Or.inl ⟨strict inside.1 (fun same => left same.symm), strict inside.2.1 right,
      strict inside.2.2.1 (fun same => bottom same.symm), strict inside.2.2.2 top⟩
  · rintro (strict | boundary)
    · exact ⟨strict.1.le, strict.2.1.le, strict.2.2.1.le, strict.2.2.2.le⟩
    · exact boundary.1

end Purelib.Geometry.Rational.Box.Boundary
