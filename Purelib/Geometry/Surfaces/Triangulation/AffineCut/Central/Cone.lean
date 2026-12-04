module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central
public import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Triangle
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Tactic.Ring

/-! # Centered cones of original triangular faces -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra
  (triangleBarycenter triangleBarycenter_eq triangleCorners_above_of_side)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Use the original opposite edge's first vertex and the center to span its cone facet. -/
public def coneDirection (center : Vector3 Rational) (corners : Fin 3 → Vector3 Rational)
    (facet : Fin 3) : Vector3 Rational :=
  Vector3.displacement (corners (Corner.nextPosition facet)) center

/-- The exact determinant for the original plane through the center and the opposite edge. -/
public def coneDeterminant (center : Vector3 Rational) (corners : Fin 3 → Vector3 Rational)
    (facet : Fin 3) : Rational :=
  Vector3.determinant (triangleEdge corners 1) (triangleEdge corners 2) (coneDirection center corners facet)

set_option genInjectivity false in
/-- The finite, normalized inward cone facets of an original triangle from a given center.

Each facet contains the center and the original opposite edge. Its
level at the remaining original triangle corner is one. The geometry
keeps the actual nonzero normalizing determinants and cached planes.
-/
public structure Cone (center : Vector3 Rational) (corners : Fin 3 → Vector3 Rational) where
  /-- The actual normalized facet planes through the center. -/
  planes : VectorData (Plane3 Rational) 3
  /-- Each plane uses the original corner coordinates and the given center. -/
  plane_eq : ∀ facet, planes facet = facetPlane corners facet (coneDirection center corners facet)
  /-- All the original normalizing determinants are nonzero. -/
  transverse : ∀ facet, coneDeterminant center corners facet ≠ 0

namespace Cone

variable {center : Vector3 Rational} {corners points : Fin 3 → Vector3 Rational}

/-- Materialize the normalized planes after checking their original determinants. -/
public def ofTransverse (center : Vector3 Rational) (corners : Fin 3 → Vector3 Rational)
    (transverse : ∀ facet, coneDeterminant center corners facet ≠ 0) : Cone center corners :=
  ⟨vectorOfFn (fun facet => facetPlane corners facet (coneDirection center corners facet)),
    vectorOfFn_apply _, transverse⟩

/-- The actual original cone facet whose normalizing determinant vanishes. -/
public abbrev Refusal (center : Vector3 Rational) (corners : Fin 3 → Vector3 Rational) :=
  { facet : Fin 3 // coneDeterminant center corners facet = 0 }

/-- Check the three original determinants before constructing their cached planes. -/
public def inspect (center : Vector3 Rational) (corners : Fin 3 → Vector3 Rational) :
    Except (Refusal center corners) (Cone center corners) :=
  match Check.check (fun facet => coneDeterminant center corners facet ≠ 0) with
  | .valid transverse => .ok (ofTransverse center corners transverse)
  | .invalid facet failed =>
    if zero : coneDeterminant center corners facet = 0 then .error ⟨facet, zero⟩
    else False.elim (failed zero)

/-- Each original triangle vertex has its exact coordinate in every normalized cone facet. -/
public theorem atCorner (saved : Cone center corners) (facet corner : Fin 3) :
    level (saved.planes facet) (corners corner) = if corner = facet then 1 else 0 :=
  (congrArg (fun plane => level plane (corners corner)) (saved.plane_eq facet)).trans
    (facetPlane_at_corner _ _ _ (saved.transverse facet) corner)

/-- Every cached cone facet passes through the actual center. -/
public theorem atCenter (saved : Cone center corners) (facet : Fin 3) :
    level (saved.planes facet) center = 0 := by
  let base := corners (Corner.nextPosition facet)
  let direction := coneDirection center corners facet
  have different : ∀ slot : Fin 3, Corner.nextPosition slot ≠ slot := by decide +kernel
  have atBase : level (saved.planes facet) base = 0 :=
    (saved.atCorner facet (Corner.nextPosition facet)).trans (ite_eq_right (different facet))
  have endpoint : base.add (direction.scale 1) = center := by
    apply Vector3.ext <;>
      unfold base direction coneDirection Vector3.displacement Vector3.add Vector3.scale <;> ring1
  have stays : level (saved.planes facet) (base.add (direction.scale 1)) =
      level (saved.planes facet) base := by
    rw [saved.plane_eq]
    exact facetPlane_slide corners facet direction base 1
  exact (congrArg (level (saved.planes facet)) endpoint).symm.trans (stays.trans atBase)

/-- A cone facet level scales by the exact signed step along the original center ray. -/
public theorem level_scale (saved : Cone center corners) (facet : Fin 3) (point : Vector3 Rational)
    (step : Rational) :
    level (saved.planes facet) (center.add ((Vector3.displacement center point).scale step)) =
      step * level (saved.planes facet) point := by
  let plane := saved.planes facet
  have atOne : center.add ((Vector3.displacement center point).scale 1) = point := by
    apply Vector3.ext <;> unfold Vector3.displacement Vector3.add Vector3.scale <;> ring1
  have slope : centralSlope plane center point = level plane point := by
    have first := level_onRay plane center point 1
    rw [atOne, saved.atCenter facet, zero_add, one_mul] at first
    exact first.symm
  rw [level_onRay, saved.atCenter facet, slope, zero_add]

/-- A point satisfies the original normalized cone facets when all their levels are nonnegative. -/
@[expose] public def Contains (saved : Cone center corners) (point : Vector3 Rational) : Prop :=
  ∀ facet, 0 ≤ level (saved.planes facet) point

/-- The cone admits exact finite sign testing. -/
public instance (saved : Cone center corners) (point : Vector3 Rational) : Decidable (saved.Contains point) := by
  unfold Contains
  infer_instance

/-- For an affine target point, the cone reads exactly its original signed triangle weights. -/
public theorem weight (saved : Cone center corners) {point : Vector3 Rational}
    (row : AffineCoordinates corners point) (facet : Fin 3) :
    level (saved.planes facet) point = row.val.val facet :=
  (congrArg (fun plane => level plane point) (saved.plane_eq facet)).trans
    (facetPlane_weight _ _ _ (saved.transverse facet) row)

/-- Positive radial displacement preserves all the exact cone tests. -/
public theorem contains_scale_iff (saved : Cone center corners) (point : Vector3 Rational)
    (step : Rational) (positive : 0 < step) :
    saved.Contains (center.add ((Vector3.displacement center point).scale step)) ↔ saved.Contains point := by
  constructor
  · intro accepted facet
    have known := accepted facet
    rw [saved.level_scale] at known
    if negative : level (saved.planes facet) point < 0 then
      exact ((mul_neg_of_pos_of_neg_direct positive negative).not_ge known).elim
    else
      exact le_of_not_gt_direct negative
  · intro accepted facet
    rw [saved.level_scale]
    exact mul_nonneg_direct positive.le (accepted facet)

/-- A negative source corner outside an admitted barycenter cone gives a genuine source-plane cut. -/
public theorem straddles (saved : Cone center corners)
    (barycenter : saved.Contains (trianglePosition points (fun _ => 1 / 3))) (facet corner : Fin 3)
    (negative : level (saved.planes facet) (points corner) < 0) :
    ¬ ((∀ slot, 0 ≤ level (saved.planes facet) (points slot)) ∨
      (∀ slot, level (saved.planes facet) (points slot) ≤ 0)) := by
  intro side
  let plane := saved.planes facet
  let levels := fun slot (_ : Fin 3) => level plane (points slot)
  have total : sumFin (fun _ : Fin 3 => (1 : Rational) / 3) = 1 := by decide +kernel
  have member : 0 ≤ triangleBarycenter levels 0 := by
    rw [triangleBarycenter_eq]
    exact (barycenter facet).trans_eq (level_trianglePosition plane points (fun _ => 1 / 3) total)
  exact negative.not_ge (triangleCorners_above_of_side 0 member side corner)

end Cone
end Purelib.Geometry.Surfaces.Triangulation.AffineCut
