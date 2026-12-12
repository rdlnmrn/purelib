module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Rational.Box.Basic

/-! The condition that two points share a coordinate side of a rational box. -/

public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)

/-- Both original endpoints share one selected coordinate boundary of the retained box.

This condition records a common lower or upper real or imaginary coordinate; containment is supplied separately where
required. -/
@[expose] def SameSide (box : Box) (first last : Canonical) : Prop :=
  (first.re = box.xLower ∧ last.re = box.xLower) ∨
  (first.re = box.xUpper ∧ last.re = box.xUpper) ∨
  (first.im = box.yLower ∧ last.im = box.yLower) ∨
  (first.im = box.yUpper ∧ last.im = box.yUpper)

/-- Decide whether the original endpoints share a coordinate side of the retained rational box. -/
instance sameSideDecidable (box : Box) (first last : Canonical) : Decidable (SameSide box first last) := by
  unfold SameSide
  infer_instance

namespace SameSide

/-- Exchanging two endpoints preserves their membership on a common box side. -/
theorem reverse
    {box : Box} {first last : Canonical}
    (side : SameSide box first last) :
      SameSide box last first := by
  rcases side with side | side | side | side
  · exact Or.inl side.symm
  · exact Or.inr (Or.inl side.symm)
  · exact Or.inr (Or.inr (Or.inl side.symm))
  · exact Or.inr (Or.inr (Or.inr side.symm))

end SameSide

end Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments
