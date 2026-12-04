module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideDivergence
public import Purelib.Geometry.Polygons.SignedArea.IntervalFlux
import Purelib.Tactic.Ring

/-! # Scalar divergence of the original side bank

The scalar bank reads the original corner indices in the original position order.
Its source-minus-target divergence is the negative of endpoint conservation.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Polygons.SignedArea

/-- Read the coordinate varying along a box side. -/
@[expose] def sideScalar (boundary : Fin 4) (point : Canonical) : Rational :=
  if boundary.val = 0 ∨ boundary.val = 2 then point.re else point.im

/-- The point on a box side with the supplied varying coordinate. -/
@[expose] def sidePoint (box : Box) (boundary : Fin 4) (scalar : Rational) : Canonical :=
  if boundary.val = 0 then ⟨scalar, box.yLower⟩
  else if boundary.val = 1 then ⟨box.xUpper, scalar⟩
  else if boundary.val = 2 then ⟨scalar, box.yUpper⟩
  else ⟨box.xLower, scalar⟩

/-- Strict bounds for the varying coordinate of a box side. -/
@[expose] def SideScalarInterior (box : Box) (boundary : Fin 4) (scalar : Rational) : Prop :=
  if boundary.val = 0 ∨ boundary.val = 2 then box.xLower < scalar ∧ scalar < box.xUpper
  else box.yLower < scalar ∧ scalar < box.yUpper

/-- A strictly bounded side scalar constructs the corresponding strict side point. -/
theorem sidePoint_interior (box : Box) (boundary : Fin 4) (scalar : Rational)
    (bounds : SideScalarInterior box boundary scalar) : SideInterior box boundary (sidePoint box boundary scalar) := by
  revert bounds
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro bounds
    constructor
    · rw [sideDistance_bottom]
      change box.yLower - box.yLower = 0
      ring1
    · exact bounds
  · intro bounds
    constructor
    · change sideDistance box 1 (sidePoint box 1 scalar) = 0
      rw [sideDistance_right]
      change box.xUpper - box.xUpper = 0
      ring1
    · exact bounds
  · intro bounds
    constructor
    · change sideDistance box 2 (sidePoint box 2 scalar) = 0
      rw [sideDistance_top]
      change box.yUpper - box.yUpper = 0
      ring1
    · exact bounds
  · intro bounds
    constructor
    · change sideDistance box 3 (sidePoint box 3 scalar) = 0
      rw [sideDistance_left]
      change box.xLower - box.xLower = 0
      ring1
    · exact bounds

/-- Reading the varying coordinate of the constructed side point returns its scalar. -/
theorem sideScalar_sidePoint (box : Box) (boundary : Fin 4) (scalar : Rational) :
    sideScalar boundary (sidePoint box boundary scalar) = scalar := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary <;> rfl

/-- The original side positions mapped to their original corner-coordinate pairs. -/
@[expose] def FilteredIncidence.sideScalarBank {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) : List (Rational × Rational) :=
  (work.sidePositions boundary).map fun position =>
    let e := edge cornerIndex (work.exposedAt position)
    let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves
    (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
      sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))

private theorem eq_of_sub_zero (a b : Rational) (h : a - b = 0) : a = b := by
  calc
    a = (a - b) + b := by ring1
    _ = b := by rw [h]; ring1

/-- Points supported on the same box side are equal exactly when their side scalars agree.

Both points must have zero signed distance from the specified side; no strict
interior or proper-box assumption is required. -/
theorem supported_scalar_eq {box : Box} (boundary : Fin 4) (a b : Canonical)
    (ha : sideDistance box boundary a = 0) (hb : sideDistance box boundary b = 0) :
    a = b ↔ sideScalar boundary a = sideScalar boundary b := by
  constructor
  · intro h; exact congrArg (sideScalar boundary) h
  · intro h
    revert ha hb h
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
    · intro ha hb h
      apply Canonical.ext h
      exact (eq_of_sub_zero _ _ ((sideDistance_bottom box a).symm.trans ha)).trans
        (eq_of_sub_zero _ _ ((sideDistance_bottom box b).symm.trans hb)).symm
    · intro ha hb h
      apply Canonical.ext _ h
      exact (eq_of_sub_zero _ _ ((sideDistance_right box a).symm.trans ha)).symm.trans
        (eq_of_sub_zero _ _ ((sideDistance_right box b).symm.trans hb))
    · intro ha hb h
      apply Canonical.ext h
      exact (eq_of_sub_zero _ _ ((sideDistance_top box a).symm.trans ha)).symm.trans
        (eq_of_sub_zero _ _ ((sideDistance_top box b).symm.trans hb))
    · intro ha hb h
      apply Canonical.ext _ h
      exact (eq_of_sub_zero _ _ ((sideDistance_left box a).symm.trans ha)).trans
        (eq_of_sub_zero _ _ ((sideDistance_left box b).symm.trans hb)).symm

/-- Scalar endpoint readings of the supplied original indexed occurrences. -/
@[expose] def occurrenceScalarBank {box : Box} {face : CoordinateTriangle}
    (boundary : Fin 4) (sides : List (IndexedSide (boxLineSequence box face).leaves)) :
    List (Rational × Rational) :=
  sides.map fun side =>
    let e := edge cornerIndex side
    let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves
    (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
      sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))

/-- Scalar divergence is the negative original-corner endpoint sum.

Both endpoints of every supplied occurrence must be supported by the same
box side. Repeated and collapsed occurrences remain in the original list.
-/
theorem occurrenceScalarBank_divergence {box : Box} {face : CoordinateTriangle}
    (boundary : Fin 4) (point : Canonical) (onSide : sideDistance box boundary point = 0)
    (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (supported : ∀ side ∈ sides, sideSupport side boundary) :
    IntervalFlux.divergence (occurrenceScalarBank boundary sides) (sideScalar boundary point) =
      - endpointSum (coordinateIndicator (boxLineSequence box face).leaves point)
        (sides.map (edge cornerIndex)) := by
  induction sides with
  | nil => change (0 : Rational) = -0; ring1
  | cons side rest ih =>
    let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves
    let e := edge cornerIndex side
    have support := supported side (List.Mem.head _)
    have coords := edge_coordinates cornerIndex _ cornerIndex_coordinates side
    have first : sideDistance box boundary (CoordinateTriangulation.vertexAt vertices e.start) = 0 :=
      (congrArg (sideDistance box boundary) (congrArg Prod.fst coords)).trans support.1
    have last : sideDistance box boundary (CoordinateTriangulation.vertexAt vertices e.finish) = 0 :=
      (congrArg (sideDistance box boundary) (congrArg Prod.snd coords)).trans support.2
    have hs := supported_scalar_eq boundary _ point first onSide
    have ht := supported_scalar_eq boundary _ point last onSide
    have tail := ih (fun s member => supported s (List.Mem.tail side member))
    change (if sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start) =
        sideScalar boundary point then 1 else 0) -
      (if sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish) =
        sideScalar boundary point then 1 else 0) +
      IntervalFlux.divergence (occurrenceScalarBank boundary rest) (sideScalar boundary point) =
      - ((if CoordinateTriangulation.vertexAt vertices e.finish = point then 1 else 0) -
        (if CoordinateTriangulation.vertexAt vertices e.start = point then 1 else 0) + _)
    rw [tail]
    by_cases hstart : CoordinateTriangulation.vertexAt vertices e.start = point
    · by_cases hfinish : CoordinateTriangulation.vertexAt vertices e.finish = point
      · rw [ite_eq_left hstart, ite_eq_left hfinish, ite_eq_left (hs.mp hstart), ite_eq_left (ht.mp hfinish)]; ring1
      · rw [ite_eq_left hstart, ite_eq_right hfinish, ite_eq_left (hs.mp hstart),
        ite_eq_right (fun h => hfinish (ht.mpr h))]; ring1
    · by_cases hfinish : CoordinateTriangulation.vertexAt vertices e.finish = point
      · rw [ite_eq_right hstart, ite_eq_left hfinish, ite_eq_right (fun h => hstart (hs.mpr h)),
        ite_eq_left (ht.mp hfinish)]; ring1
      · rw [ite_eq_right hstart, ite_eq_right hfinish, ite_eq_right (fun h => hstart (hs.mpr h)),
          ite_eq_right (fun h => hfinish (ht.mpr h))]; ring1

private theorem map_map_apply {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change g (f x) :: (xs.map f).map g = g (f x) :: xs.map (fun x => g (f x))
    rw [ih]

private theorem bank_sign {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper) (boundary : Fin 4)
    (point : Canonical) (onSide : sideDistance box boundary point = 0)
    (positions : List (Fin work.exposedSides.length))
    (supported : ∀ position ∈ positions, position ∈ work.sidePositions boundary) :
    IntervalFlux.divergence (positions.map fun position =>
      let e := edge cornerIndex (work.exposedAt position)
      let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves
      (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
        sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))) (sideScalar boundary point) =
      - endpointSum (coordinateIndicator (boxLineSequence box face).leaves point)
        (positions.map fun position => edge cornerIndex (work.exposedAt position)) := by
  have supportMapped : ∀ (xs : List (Fin work.exposedSides.length)),
      (∀ p ∈ xs, p ∈ work.sidePositions boundary) →
      ∀ s ∈ xs.map work.exposedAt, sideSupport s boundary := by
    intro xs
    induction xs with
    | nil =>
      intro _ s member
      cases member
    | cons position rest ih =>
      intro h s member
      cases member with
      | head => exact work.sidePositions_support proper boundary position (h position (List.Mem.head _))
      | tail _ member =>
        exact ih (fun p hp => h p (List.Mem.tail position hp)) s member
  have result := occurrenceScalarBank_divergence boundary point onSide
    (positions.map work.exposedAt) (supportMapped positions supported)
  unfold occurrenceScalarBank at result
  rw [map_map_apply, map_map_apply] at result
  exact result

/-- An empty original boundary gives zero scalar divergence at each strict side-interior point.

The scalar bank retains the same incidence positions and direction as the
endpoint balance for the proper original box.
-/
theorem FilteredIncidence.side_scalar_divergence_zero_of_boundary_empty
    {box : Box} {face : CoordinateTriangle} (work : FilteredIncidence box face)
    (proper : box.Proper) (boundaryEmpty : work.boundarySides = [])
    (boundary : Fin 4) (point : Canonical) (inside : SideInterior box boundary point) :
    IntervalFlux.divergence (work.sideScalarBank boundary) (sideScalar boundary point) = 0 := by
  have sign := bank_sign work proper boundary point inside.1
    (work.sidePositions boundary) (fun _ member => member)
  change IntervalFlux.divergence (work.sideScalarBank boundary) (sideScalar boundary point) = _ at sign
  rw [work.side_endpoint_zero_of_boundary_empty proper boundaryEmpty boundary point inside] at sign
  calc
    _ = -0 := sign
    _ = 0 := by ring1

/-- An empty original boundary gives zero scalar divergence at each strict interior scalar. -/
theorem FilteredIncidence.side_scalar_interior_zero_of_boundary_empty
    {box : Box} {face : CoordinateTriangle} (work : FilteredIncidence box face)
    (proper : box.Proper) (boundaryEmpty : work.boundarySides = [])
    (boundary : Fin 4) (scalar : Rational) (bounds : SideScalarInterior box boundary scalar) :
    IntervalFlux.divergence (work.sideScalarBank boundary) scalar = 0 := by
  have result := work.side_scalar_divergence_zero_of_boundary_empty proper boundaryEmpty
    boundary (sidePoint box boundary scalar) (sidePoint_interior box boundary scalar bounds)
  rw [sideScalar_sidePoint] at result
  exact result

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
