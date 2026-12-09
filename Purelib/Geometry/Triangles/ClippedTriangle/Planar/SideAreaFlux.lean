module
import Purelib.Data.List.OfFn.Basic

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideArea
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideFlux
import Purelib.Data.List.Map

/-! # Original side-bank flux and area

The interval-flux converse applies to the very same ordered indexed occurrences
used by the side-area fold. Signed crossings remain explicit hypotheses.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The lower varying coordinate of a box side. -/
@[expose] def sideLower (box : Box) (boundary : Fin 4) : Rational :=
  if boundary.val = 0 ∨ boundary.val = 2 then box.xLower else box.yLower

/-- The upper varying coordinate of a box side. -/
@[expose] def sideUpper (box : Box) (boundary : Fin 4) : Rational :=
  if boundary.val = 0 ∨ boundary.val = 2 then box.xUpper else box.yUpper

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The scalar bank is the coordinate map of the same indexed side edges, in order. -/
theorem FilteredIncidence.sideScalarBank_eq_sideEdges {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :
    work.sideScalarBank boundary = (work.sideEdges boundary).map (fun e =>
      let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves
      (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
        sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))) := by
  unfold FilteredIncidence.sideScalarBank FilteredIncidence.sideEdges
  exact (Map.map_map (fun e =>
    let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves
    (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
      sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish)))
    (fun position => edge cornerIndex (work.exposedAt position)) (work.sidePositions boundary)).symm

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The original exposed-side endpoint containment bounds every scalar occurrence. -/
theorem FilteredIncidence.sideScalarBank_bounds {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :
    ∀ e ∈ work.sideScalarBank boundary,
      sideLower box boundary ≤ e.1 ∧ e.1 ≤ sideUpper box boundary ∧
      sideLower box boundary ≤ e.2 ∧ e.2 ≤ sideUpper box boundary := by
  intro e member
  obtain ⟨position, _, equal⟩ := Map.mem_map.mp member
  cases equal
  have exposedMember : work.exposedAt position ∈ work.exposedSides := by
    rw [← work.exposedAt_readback]
    exact OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩
  have inside := work.exposedSide_endpoints_inside (work.exposedAt position) exposedMember
  have readback := edge_coordinates cornerIndex _ cornerIndex_coordinates (work.exposedAt position)
  have first := congrArg Prod.fst readback
  have last := congrArg Prod.snd readback
  change box.Contains _ ∧ box.Contains _ at inside
  rw [← first, ← last] at inside
  revert inside
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary <;>
    intro inside
  · exact ⟨inside.1.1, inside.1.2.1, inside.2.1, inside.2.2.1⟩
  · exact ⟨inside.1.2.2.1, inside.1.2.2.2, inside.2.2.2.1, inside.2.2.2.2⟩
  · exact ⟨inside.1.1, inside.1.2.1, inside.2.1, inside.2.2.1⟩
  · exact ⟨inside.1.2.2.1, inside.1.2.2.2, inside.2.2.2.1, inside.2.2.2.2⟩

/-- Strict interval bounds are exactly the side-scalar interior condition. -/
theorem sideScalarInterior_of_bounds (box : Box) (boundary : Fin 4) (scalar : Rational)
    (lower : sideLower box boundary < scalar) (upper : scalar < sideUpper box boundary) :
    SideScalarInterior box boundary scalar := by
  revert lower upper
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary <;>
    intro lower upper <;> exact ⟨lower, upper⟩

/-- A positive crossing determines the boundary of an original side bank.

The proper box and empty original boundary supply conservation on the same
retained incidence; the crossing belongs to that incidence's ordered bank.
-/
theorem FilteredIncidence.side_boundary_of_crossing {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper) (empty : work.boundarySides = [])
    (boundary : Fin 4) (cut : Rational) (lower : sideLower box boundary < cut)
    (upper : cut < sideUpper box boundary)
    (crossing : IntervalFlux.crossings (work.sideScalarBank boundary) cut = 1) :
    IntervalFlux.Boundary (work.sideScalarBank boundary) (sideLower box boundary) (sideUpper box boundary) := by
  apply IntervalFlux.boundary_of_crossings_one _ _ _ cut lower upper (work.sideScalarBank_bounds boundary)
  · intro _ _ scalar _ lo hi
    exact work.side_scalar_interior_zero_of_boundary_empty proper empty boundary scalar
      (sideScalarInterior_of_bounds _ _ _ lo hi)
  · exact crossing

/-- A negative crossing determines the reversed boundary of an original side bank.

The signed crossing and the zero interior divergence concern the same ordered
occurrences of the supplied incidence.
-/
theorem FilteredIncidence.side_reverse_boundary_of_crossing {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper) (empty : work.boundarySides = [])
    (boundary : Fin 4) (cut : Rational) (lower : sideLower box boundary < cut)
    (upper : cut < sideUpper box boundary)
    (crossing : IntervalFlux.crossings (work.sideScalarBank boundary) cut = -1) :
    IntervalFlux.Boundary (work.sideScalarBank boundary) (sideUpper box boundary) (sideLower box boundary) := by
  apply IntervalFlux.boundary_of_crossings_neg_one _ _ _ cut lower upper (work.sideScalarBank_bounds boundary)
  · intro _ _ scalar _ lo hi
    exact work.side_scalar_interior_zero_of_boundary_empty proper empty boundary scalar
      (sideScalarInterior_of_bounds _ _ _ lo hi)
  · exact crossing

/-- A positive crossing gives the displacement of the original side bank. -/
theorem FilteredIncidence.side_displacement_of_crossing {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper) (empty : work.boundarySides = [])
    (boundary : Fin 4) (cut : Rational) (lower : sideLower box boundary < cut)
    (upper : cut < sideUpper box boundary)
    (crossing : IntervalFlux.crossings (work.sideScalarBank boundary) cut = 1) :
    IntervalFlux.displacement (work.sideScalarBank boundary) = sideUpper box boundary - sideLower box boundary := by
  have different : sideLower box boundary ≠ sideUpper box boundary := by
    intro equal
    rw [equal] at lower
    exact upper.2 lower.1
  exact IntervalFlux.displacement_eq _ _ _ different
    (work.side_boundary_of_crossing proper empty boundary cut lower upper crossing)

/-- A negative crossing gives the reversed displacement of the original side bank. -/
theorem FilteredIncidence.side_reverse_displacement_of_crossing {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper) (empty : work.boundarySides = [])
    (boundary : Fin 4) (cut : Rational) (lower : sideLower box boundary < cut)
    (upper : cut < sideUpper box boundary)
    (crossing : IntervalFlux.crossings (work.sideScalarBank boundary) cut = -1) :
    IntervalFlux.displacement (work.sideScalarBank boundary) = sideLower box boundary - sideUpper box boundary := by
  have different : sideLower box boundary ≠ sideUpper box boundary := by
    intro equal
    rw [equal] at lower
    exact upper.2 lower.1
  exact IntervalFlux.displacement_eq_reverse _ _ _ different
    (work.side_reverse_boundary_of_crossing proper empty boundary cut lower upper crossing)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
