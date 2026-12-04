module

public import Purelib.Polynomial.Geometry.ClearPath

/-! # Exact point containment on finite clear paths

Path membership follows the original ordered axis segments, retaining the
vertex of an empty path. Vertex enclosure in a box then encloses every
unit-parameter sample of the original path.
-/

public section

namespace Purelib.Polynomial.Geometry.ClearPath

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)

variable {polynomial : GaussianPolynomial} {ambient : Box}

/-- Exact point membership in the ordered path, retaining the sole vertex of an empty path.

Each nonempty branch uses the affine samples of its original edge and the
original tail, so no reconstructed polygon or edge enumeration is needed.
-/
@[expose] def ContainsPoint (point : Canonical) :
    {start finish : Canonical} → ClearPath polynomial ambient start finish → Prop
  | _, _, .nil vertex => point = vertex
  | _, _, .cons edge tail =>
      (∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧ point = edge.pointAt time) ∨ ContainsPoint point tail

/-- An exact path point belongs to any box containing the path's retained vertices. -/
theorem InBox.containsPoint {box : Box} {point start finish : Canonical}
    {path : ClearPath polynomial ambient start finish} (inside : path.InBox box)
    (sample : path.ContainsPoint point) : box.Contains point := by
  induction path with
  | nil vertex => exact Eq.mpr (congrArg box.Contains sample) inside
  | cons edge tail ih =>
      cases sample with
      | inl current =>
          obtain ⟨time, valid, same⟩ := current
          exact Eq.mpr (congrArg box.Contains same)
            (edge.pointAt_contains_of_endpoints inside.1 inside.2.start time valid)
      | inr later => exact ih inside.2 later

/-- Inspect whether the whole clear path lies in the supplied box.

The scan uses the original path vertices. Outside the box it returns an
actual path point with a proof of exclusion. Inside the box its vertex
certificate also encloses every original affine edge sample.
-/
def inspectInBox (box : Box) :
    {start finish : Canonical} → (path : ClearPath polynomial ambient start finish) →
      {point : Canonical // path.ContainsPoint point ∧ ¬ box.Contains point} ⊕ PLift (path.InBox box)
  | _, _, .nil point =>
    if within : box.Contains point then .inr ⟨within⟩ else .inl ⟨point, rfl, within⟩
  | start, _, .cons edge tail =>
    if within : box.Contains start then
      match inspectInBox box tail with
      | .inl outside => .inl ⟨outside.val, .inr outside.property.1, outside.property.2⟩
      | .inr contained => .inr ⟨within, contained.down⟩
    else
      .inl ⟨start, .inl ⟨0, ⟨by decide +kernel, by decide +kernel⟩, edge.pointAt_zero.symm⟩, within⟩

end Purelib.Polynomial.Geometry.ClearPath

end
