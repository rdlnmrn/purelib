module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
public import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Partition

/-!
# Original triangle and cap interior partition

The original maps retain their own preparations and inverse coordinates.
The claims concern strict parameter interiors on a single face. Collapsed
parameter edges remain boundary images, and no cross-face or integral claim
is made here.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (CellDisjoint CellInjective CellImages)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
open Purelib.RationalFunctions.Curve.RationalCurve

/-- Select the original triangle or cap map at each retained face occurrence. -/
@[expose] def cellMaps (triangles caps : Fin 8 → RationalMap) (cell : Fin 8 × Fin 2) : RationalMap :=
  if cell.2 = 0 then triangles cell.1 else caps cell.1

section

variable {boundaries : Boundaries} (prepared : ∀ face : Fin 8,
  Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
variable (triangles caps : Fin 8 → RationalMap)
variable (triangleOriginal : ∀ face, triangles face = Radial.Map.ofQuadrant (quadrant face))
variable (capOriginal : ∀ face, caps face = Sector.Cap.Map.ofPrepared (prepared face))
variable (word : List (Fin 8 × Fin 2))

include prepared triangleOriginal capOriginal

/-- Every original closed cell image lies in its original chart domain. -/
private theorem nativeImages : CellImages (fun _ point => point) Contains
    (fun cell : Fin 8 × Fin 2 => cell.1) (fun _ => Box.unit) (cellMaps triangles caps) word := by
  intro cell _ point inside
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) cell.2 with h | h
  · have map : cellMaps triangles caps cell = Radial.Map.ofQuadrant (quadrant cell.1) := by
      unfold cellMaps
      rewrite [ite_eq_left h]
      exact triangleOriginal _
    rewrite [map]
    exact ⟨Radial.Map.defined _ _,
      (Radial.Map.contains _ point inside.1 inside.2.1 inside.2.2.1 inside.2.2.2).1⟩
  · have map : cellMaps triangles caps cell = Sector.Cap.Map.ofPrepared (prepared cell.1) := by
      have ne : cell.2 ≠ 0 := h ▸ (by decide : (1 : Fin 2) ≠ 0)
      unfold cellMaps
      rewrite [ite_eq_right ne]
      exact capOriginal _
    rewrite [map]
    exact ⟨Sector.Cap.Map.defined _ _,
      (Sector.Cap.Map.contains _ point inside.1 inside.2.1 inside.2.2.1 inside.2.2.2).1⟩

/-- The original triangle's strict scale is separated from the entire original cap. -/
private theorem native_separation (face : Fin 8) (first last : Point Rational)
    (firstInside : Box.unit.Contains ⟨first.x, first.y⟩)
    (lastInside : Box.unit.Contains ⟨last.x, last.y⟩) (upper : first.x < 1) :
    (triangles face).eval first ≠ (caps face).eval last := by
  rewrite [triangleOriginal face, capOriginal face]
  exact Sector.Dissection.interiors_disjoint (prepared face) first last firstInside lastInside upper

/-- The original triangle and cap open-box images are disjoint within each face. -/
theorem cells_disjoint : CellDisjoint position (fun cell : Fin 8 × Fin 2 => cell.1)
    (fun _ => Box.unit) (cellMaps triangles caps) word := by
  apply Surfaces.Atlas.Chart.cellDisjoint chart
    (nativeImages prepared triangles caps triangleOriginal capOriginal word)
  intro first _ last _ different sameFace
  rcases first with ⟨face, firstCell⟩
  rcases last with ⟨lastFace, lastCell⟩
  change face = lastFace at sameFace
  cases sameFace
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) firstCell with rfl | rfl
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) lastCell with rfl | rfl
    · exact False.elim (different rfl)
    · intro firstPoint firstInside _ lastPoint lastInside _ same
      apply native_separation prepared triangles caps triangleOriginal capOriginal face firstPoint lastPoint
        firstInside.contains lastInside.contains firstInside.2.1
      change (triangles face).eval firstPoint = (caps face).eval lastPoint at same
      exact same
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) lastCell with rfl | rfl
    · intro firstPoint firstInside _ lastPoint lastInside _ same
      apply native_separation prepared triangles caps triangleOriginal capOriginal face lastPoint firstPoint
        lastInside.contains firstInside.contains lastInside.2.1
      change (caps face).eval firstPoint = (triangles face).eval lastPoint at same
      exact same.symm
    · exact False.elim (different rfl)

/-- Each original cell has unique parameters in its strict open box on its physical face. -/
theorem cells_injective : CellInjective position (fun cell : Fin 8 × Fin 2 => cell.1)
    (fun _ => Box.unit) (cellMaps triangles caps) word := by
  apply Surfaces.Atlas.Chart.cellInjective chart
    (nativeImages prepared triangles caps triangleOriginal capOriginal word)
  intro cell _ first last firstInside _ lastInside _ same
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) cell.2 with h | h
  · have map : cellMaps triangles caps cell = Radial.Map.ofQuadrant (quadrant cell.1) := by
      unfold cellMaps
      rewrite [ite_eq_left h]
      exact triangleOriginal _
    rewrite [map] at same
    exact (Radial.Map.coordinates_eval _ first firstInside.1.ne').symm.trans
      ((congrArg (Radial.coordinates (quadrant cell.1)) same).trans
        (Radial.Map.coordinates_eval _ last lastInside.1.ne'))
  · have map : cellMaps triangles caps cell = Sector.Cap.Map.ofPrepared (prepared cell.1) := by
      have ne : cell.2 ≠ 0 := h ▸ (by decide : (1 : Fin 2) ≠ 0)
      unfold cellMaps
      rewrite [ite_eq_right ne]
      exact capOriginal _
    rewrite [map] at same
    exact (Sector.Cap.Map.coordinates_eval (prepared cell.1) first firstInside.1 firstInside.2.1.le
      firstInside.2.2.1 firstInside.2.2.2.le).symm.trans
      ((congrArg (Sector.Cap.coordinates (quadrant cell.1)) same).trans
        (Sector.Cap.Map.coordinates_eval (prepared cell.1) last lastInside.1 lastInside.2.1.le
          lastInside.2.2.1 lastInside.2.2.2.le))

end

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
