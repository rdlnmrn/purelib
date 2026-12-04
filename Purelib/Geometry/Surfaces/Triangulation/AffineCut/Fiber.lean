module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep
public import Purelib.Geometry.Space.Box.Tetrahedra.FiberPlanes
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Transport the closed side of an exact mesh cut along original tetrahedral fibers -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.OnSide

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Fiber)

/-- The original affine-cut endpoint's side persists at another interior crossing on each corner's same fiber.

The three corners use their actual original tetrahedron and selected
normalized coordinate plane. Both tested mesh sections can set their
own interior root clocks, while each corner keeps its own original
oriented fiber.
-/
public theorem alongFiberCoordinates (box : Box) (proper : box.Proper) (index : Fin 6)
    {labels : Fin 4 → Bool} (side : Bool) (slot : Fin 4) (belongs : labels slot = side)
    (threshold : Rational) (fibers : Fin 3 → Fiber labels) (first last : Fin 3 → Rational)
    (firstPositive : ∀ corner, 0 < first corner) (firstBelow : ∀ corner, first corner < 1)
    (lastPositive : ∀ corner, 0 < last corner) (lastBelow : ∀ corner, last corner < 1)
    (saved : OnSide (box.tetrahedronFiberPlane index labels side slot threshold)
      (fun corner => ((fibers corner).atTime (first corner) (firstPositive corner).le (firstBelow corner).le).position
        (box.tetrahedronVertices index))) :
    OnSide (box.tetrahedronFiberPlane index labels side slot threshold)
      (fun corner => ((fibers corner).atTime (last corner) (lastPositive corner).le (lastBelow corner).le).position
        (box.tetrahedronVertices index)) := by
  let plane := box.tetrahedronFiberPlane index labels side slot threshold
  let before := fun corner => ((fibers corner).atTime (first corner)
    (firstPositive corner).le (firstBelow corner).le).position (box.tetrahedronVertices index)
  let after := fun corner => ((fibers corner).atTime (last corner)
    (lastPositive corner).le (lastBelow corner).le).position (box.tetrahedronVertices index)
  have scales (corner : Fin 3) : ∃ scale : Rational, 0 < scale ∧
      level plane (after corner) = scale * level plane (before corner) :=
    box.tetrahedronFiberPlane_levelScale proper index (fibers corner) side slot belongs threshold
      (firstPositive corner) (firstBelow corner) (lastPositive corner) (lastBelow corner)
  change OnSide plane before at saved
  change OnSide plane after
  rcases saved with above | below
  · refine Or.inl (fun corner => ?_)
    obtain ⟨scale, positive, read⟩ := scales corner
    rw [read]
    exact Arithmetic.mul_nonneg_direct positive.le (above corner)
  · refine Or.inr (fun corner => ?_)
    obtain ⟨scale, positive, read⟩ := scales corner
    rw [read]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (below corner) positive.le).trans_eq (mul_zero scale)

end Purelib.Geometry.Surfaces.Triangulation.AffineCut.OnSide
