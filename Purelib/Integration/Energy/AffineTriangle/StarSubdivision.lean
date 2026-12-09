module

public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-!
# Signed energy of successive interior stars

The original three boundary edges remain whole. Each new radial edge
occurs in opposite directions in the two neighboring faces, independently
of how the retained primitive values were computed.
-/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Purelib.Topology.Polygon
open Stokes (PrimitivePoint)

section

/-- A cyclic change of the first corner preserves the oriented primitive energy. -/
public theorem primitiveTriangleEnergy_rotate (first second third : PrimitivePoint) :
    primitiveTriangleEnergy second third first = primitiveTriangleEnergy first second third := by
  have wedge :
      Stokes.triangleWedgeArea second third first = Stokes.triangleWedgeArea first second third := by
    simp only [← Stokes.triangleBoundaryArea_eq_wedgeArea, Stokes.triangleBoundaryArea]
    ring1
  exact congrArg (fun value : Gaussian.Basic.Canonical => value.im / 4) wedge

/-- An interior star preserves the signed energy of the three original boundary edges. -/
private theorem primitiveTriangleEnergy_star (first second third interior : PrimitivePoint) :
    primitiveTriangleEnergy first second third =
      primitiveTriangleEnergy first second interior + primitiveTriangleEnergy second third interior +
        primitiveTriangleEnergy third first interior := by
  have wedge :
      Stokes.triangleWedgeArea first second third =
        Stokes.triangleWedgeArea first second interior + Stokes.triangleWedgeArea second third interior +
          Stokes.triangleWedgeArea third first interior := by
    simp only [← Stokes.triangleBoundaryArea_eq_wedgeArea, Stokes.triangleBoundaryArea, Stokes.edgeArea]
    ring1
  unfold primitiveTriangleEnergy
  calc
    _ = ((Stokes.triangleWedgeArea first second interior +
          Stokes.triangleWedgeArea second third interior +
          Stokes.triangleWedgeArea third first interior)).im / 4 :=
      congrArg (fun value : Gaussian.Basic.Canonical => value.im / 4) wedge
    _ = _ := by
      simp only [Gaussian.Basic.add_im, Fraction.Field.div_eq_mul_inv_direct]
      ring1

end

/-- The six other signed face energies in the order of the nested stars' remaining leaves. -/
@[expose] public def complementaryStarsEnergy (first second third center east north : PrimitivePoint) :
    Fraction.Rational :=
  primitiveTriangleEnergy first second east + primitiveTriangleEnergy second third east +
    primitiveTriangleEnergy third first north + primitiveTriangleEnergy first east center +
    primitiveTriangleEnergy north first center + primitiveTriangleEnergy east third north

/-- Read the energy of a face after three nested interior stars as its retained inner triangle and six other faces.

Insert east at the original face, north at the third child, then center
at that child's second face. The inner triangle is read in center, east,
north order by the original oriented cyclic law. The remaining six terms
retain their order in the resulting face list.
-/
public theorem primitiveTriangleEnergy_nestedStars
    (first second third center east north : PrimitivePoint) :
    primitiveTriangleEnergy first second third =
      primitiveTriangleEnergy center east north + complementaryStarsEnergy first second third center east north := by
  unfold complementaryStarsEnergy
  rw [primitiveTriangleEnergy_star first second third east,
    primitiveTriangleEnergy_star third first east north,
    primitiveTriangleEnergy_star first east north center,
    primitiveTriangleEnergy_rotate center east north]
  ring1

/-- Split one original face out of the signed energy sum using its same three retained inner primitive points.

Only the selected face's remaining six signed terms replace one summand.
Each other face keeps its original three readings and its original value;
no nonnegativity assumption is made about those retained energies.
-/
public theorem primitiveTriangleEnergy_sum_nestedStars {faceCount : Nat}
    (readings : Fin faceCount → Fin 3 → PrimitivePoint) (selected : Fin faceCount)
    (center east north : PrimitivePoint) :
    let contribution := fun face =>
      primitiveTriangleEnergy (readings face 0) (readings face 1) (readings face 2)
    let complement := complementaryStarsEnergy (readings selected 0) (readings selected 1)
      (readings selected 2) center east north
    sumFin contribution = primitiveTriangleEnergy center east north +
      sumFin (fun face => if face = selected then complement else contribution face) := by
  dsimp only
  let contribution := fun face : Fin faceCount =>
    primitiveTriangleEnergy (readings face 0) (readings face 1) (readings face 2)
  let inner := primitiveTriangleEnergy center east north
  let complement := complementaryStarsEnergy (readings selected 0) (readings selected 1)
    (readings selected 2) center east north
  let residual := fun face => if face = selected then complement else contribution face
  let included := fun face => if face = selected then inner else 0
  have splitting : sumFin contribution = sumFin (fun face => included face + residual face) := by
    apply sumFin_congr
    intro face
    by_cases same : face = selected
    · cases same
      dsimp only [included, residual]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact primitiveTriangleEnergy_nestedStars (readings selected 0) (readings selected 1) (readings selected 2)
        center east north
    · dsimp only [included, residual]
      rw [ite_eq_right same, ite_eq_right same]
      ring1
  calc
    sumFin contribution = sumFin (fun face => included face + residual face) := splitting
    _ = sumFin included + sumFin residual := sumFin_add included residual
    _ = inner + sumFin residual :=
      congrArg (fun value : Fraction.Rational => value + sumFin residual) (sumFin_ite_eq selected fun _ => inner)

end Purelib.Integration.Energy.AffineTriangle
