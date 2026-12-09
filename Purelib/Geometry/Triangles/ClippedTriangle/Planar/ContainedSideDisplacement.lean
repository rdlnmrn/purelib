module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideCrossing
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideDivergence
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideBounds
import Purelib.Geometry.Triangles.SignedArea

/-! # Displacements of the contained original boundary banks

The signed crossing and interior conservation apply to the same ordered original
boundary and exposed occurrences. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A bounded conserved interval bank with unit crossing has forward displacement. -/
private theorem displacement_of_crossing (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b)
    (bounds : ∀ e ∈ edges, a ≤ e.1 ∧ e.1 ≤ b ∧ a ≤ e.2 ∧ e.2 ≤ b)
    (interior : ∀ x, a < x → x < b → IntervalFlux.divergence edges x = 0)
    (crossing : IntervalFlux.crossings edges cut = 1) :
    IntervalFlux.displacement edges = b - a := by
  have different : a ≠ b := by
    intro equal
    rw [equal] at lower
    exact upper.2 lower.1
  apply IntervalFlux.displacement_eq edges a b different
  apply IntervalFlux.boundary_of_crossings_one edges a b cut lower upper bounds
  · intro _ _ x _ lo hi
    exact interior x lo hi
  · exact crossing

/-- A bounded conserved interval bank with negative unit crossing has reverse displacement. -/
private theorem reverse_displacement_of_crossing (edges : List (Rational × Rational)) (a b cut : Rational)
    (lower : a < cut) (upper : cut < b)
    (bounds : ∀ e ∈ edges, a ≤ e.1 ∧ e.1 ≤ b ∧ a ≤ e.2 ∧ e.2 ≤ b)
    (interior : ∀ x, a < x → x < b → IntervalFlux.divergence edges x = 0)
    (crossing : IntervalFlux.crossings edges cut = -1) :
    IntervalFlux.displacement edges = a - b := by
  have different : a ≠ b := by
    intro equal
    rw [equal] at lower
    exact upper.2 lower.1
  apply IntervalFlux.displacement_eq_reverse edges a b different
  apply IntervalFlux.boundary_of_crossings_neg_one edges a b cut lower upper bounds
  · intro _ _ x _ lo hi
    exact interior x lo hi
  · exact crossing

/-- The actual contained banks have the four positive-face signed displacements.

The original signed face, proper box and corner containment select the same
combined boundary and exposed occurrences used by the crossing and divergence
laws. The accuracy is the finite input required by the strict-cut construction. -/
theorem FilteredIncidence.contained_positive_side_displacements {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : 0 < coordinateTriangleArea face.first face.second face.third) :
    IntervalFlux.displacement (occurrenceScalarBank 0 (work.containedBoundaryBanks proper corners nonzero).bottom) =
      sideUpper box 0 - sideLower box 0 ∧
    IntervalFlux.displacement (occurrenceScalarBank 1 (work.containedBoundaryBanks proper corners nonzero).right) =
      sideUpper box 1 - sideLower box 1 ∧
    IntervalFlux.displacement (occurrenceScalarBank 2 (work.containedBoundaryBanks proper corners nonzero).top) =
      sideLower box 2 - sideUpper box 2 ∧
    IntervalFlux.displacement (occurrenceScalarBank 3 (work.containedBoundaryBanks proper corners nonzero).left) =
      sideLower box 3 - sideUpper box 3 := by
  let banks := work.containedBoundaryBanks proper corners nonzero
  have c0 := banks.bottom_signed_crossing proper corners accuracy accuracyPositive
  have c1 := banks.right_signed_crossing proper corners accuracy accuracyPositive
  have c2 := banks.top_signed_crossing proper corners accuracy accuracyPositive
  have c3 := banks.left_signed_crossing proper corners accuracy accuracyPositive
  refine ⟨?_, ?_, ?_, ?_⟩
  · have bounds := work.combinedBank_scalar_bounds 0
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).1] at bounds
    apply displacement_of_crossing _ _ _ _ c0.1.1 c0.1.2 bounds
    · intro x lo hi
      have h := banks.bottom_scalar_divergence_zero proper (sidePoint box 0 x)
        (sidePoint_interior box 0 x (sideScalarInterior_of_bounds box 0 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c0.2.1 orientation
  · have bounds := work.combinedBank_scalar_bounds 1
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).2.1] at bounds
    apply displacement_of_crossing _ _ _ _ c1.1.1 c1.1.2 bounds
    · intro x lo hi
      have h := banks.right_scalar_divergence_zero proper (sidePoint box 1 x)
        (sidePoint_interior box 1 x (sideScalarInterior_of_bounds box 1 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c1.2.1 orientation
  · have bounds := work.combinedBank_scalar_bounds 2
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).2.2.1] at bounds
    apply reverse_displacement_of_crossing _ _ _ _ c2.1.1 c2.1.2 bounds
    · intro x lo hi
      have h := banks.top_scalar_divergence_zero proper (sidePoint box 2 x)
        (sidePoint_interior box 2 x (sideScalarInterior_of_bounds box 2 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c2.2.1 orientation
  · have bounds := work.combinedBank_scalar_bounds 3
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).2.2.2] at bounds
    apply reverse_displacement_of_crossing _ _ _ _ c3.1.1 c3.1.2 bounds
    · intro x lo hi
      have h := banks.left_scalar_divergence_zero proper (sidePoint box 3 x)
        (sidePoint_interior box 3 x (sideScalarInterior_of_bounds box 3 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c3.2.1 orientation

/-- The actual contained banks have the four negative-face signed displacements.

The original signed face, proper box and corner containment select the same
combined boundary and exposed occurrences used by the crossing and divergence
laws. The accuracy is the finite input required by the strict-cut construction. -/
theorem FilteredIncidence.contained_negative_side_displacements {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : coordinateTriangleArea face.first face.second face.third < 0) :
    IntervalFlux.displacement (occurrenceScalarBank 0 (work.containedBoundaryBanks proper corners nonzero).bottom) =
      sideLower box 0 - sideUpper box 0 ∧
    IntervalFlux.displacement (occurrenceScalarBank 1 (work.containedBoundaryBanks proper corners nonzero).right) =
      sideLower box 1 - sideUpper box 1 ∧
    IntervalFlux.displacement (occurrenceScalarBank 2 (work.containedBoundaryBanks proper corners nonzero).top) =
      sideUpper box 2 - sideLower box 2 ∧
    IntervalFlux.displacement (occurrenceScalarBank 3 (work.containedBoundaryBanks proper corners nonzero).left) =
      sideUpper box 3 - sideLower box 3 := by
  let banks := work.containedBoundaryBanks proper corners nonzero
  have c0 := banks.bottom_signed_crossing proper corners accuracy accuracyPositive
  have c1 := banks.right_signed_crossing proper corners accuracy accuracyPositive
  have c2 := banks.top_signed_crossing proper corners accuracy accuracyPositive
  have c3 := banks.left_signed_crossing proper corners accuracy accuracyPositive
  refine ⟨?_, ?_, ?_, ?_⟩
  · have bounds := work.combinedBank_scalar_bounds 0
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).1] at bounds
    apply reverse_displacement_of_crossing _ _ _ _ c0.1.1 c0.1.2 bounds
    · intro x lo hi
      have h := banks.bottom_scalar_divergence_zero proper (sidePoint box 0 x)
        (sidePoint_interior box 0 x (sideScalarInterior_of_bounds box 0 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c0.2.2 orientation
  · have bounds := work.combinedBank_scalar_bounds 1
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).2.1] at bounds
    apply reverse_displacement_of_crossing _ _ _ _ c1.1.1 c1.1.2 bounds
    · intro x lo hi
      have h := banks.right_scalar_divergence_zero proper (sidePoint box 1 x)
        (sidePoint_interior box 1 x (sideScalarInterior_of_bounds box 1 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c1.2.2 orientation
  · have bounds := work.combinedBank_scalar_bounds 2
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).2.2.1] at bounds
    apply displacement_of_crossing _ _ _ _ c2.1.1 c2.1.2 bounds
    · intro x lo hi
      have h := banks.top_scalar_divergence_zero proper (sidePoint box 2 x)
        (sidePoint_interior box 2 x (sideScalarInterior_of_bounds box 2 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c2.2.2 orientation
  · have bounds := work.combinedBank_scalar_bounds 3
    rw [← (work.containedBoundaryBanks_readback proper corners nonzero).2.2.2] at bounds
    apply displacement_of_crossing _ _ _ _ c3.1.1 c3.1.2 bounds
    · intro x lo hi
      have h := banks.left_scalar_divergence_zero proper (sidePoint box 3 x)
        (sidePoint_interior box 3 x (sideScalarInterior_of_bounds box 3 x lo hi))
      rw [sideScalar_sidePoint] at h
      exact h
    · exact c3.2.2 orientation

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
