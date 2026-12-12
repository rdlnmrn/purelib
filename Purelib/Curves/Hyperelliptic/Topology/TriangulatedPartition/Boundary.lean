module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
public import Purelib.Curves.Hyperelliptic.Topology.TriangulatedPartition
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Integration.Energy.Polygon

/-! The exact rectangle boundary of the retained triangulated surface. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Algebra
open Purelib.Curves.Hyperelliptic.Topology (TriangulatedPartition)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation (boxTriangles)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

namespace TriangulatedPartition

/-- Exact geometric identification of the computed boundary *sum* with the four refined outer sides, for every shared
coordinate primitive assignment. This does not assert equality of the boundary lists or a global period word. -/
theorem boundaryArea_eq_rectangleBoundary {depth : Nat} (surface : TriangulatedPartition depth)
    (primitive : Canonical -> PrimitivePoint) :
    Stokes.edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      rectangleBoundary primitive depth surface.partition.parent := by
  rw [<- surface.mesh.wedgeSum_eq_boundaryArea]
  calc
    _ = FiniteSum.Fin.sumFin (fun index : Fin (boxTriangles surface.partition.leaves).length =>
        coordinateWedge primitive
          (getElem (boxTriangles surface.partition.leaves) index.val index.isLt)) := by
      apply FiniteSum.Fin.sumFin_congr
      intro index
      have coordinates := surface.mesh.face_coordinates index
      unfold coordinateWedge
      dsimp only
      rw [coordinates.1, coordinates.2.1, coordinates.2.2]
    _ = sumCoordinateWedges primitive
      (boxTriangles surface.partition.leaves) :=
      (sumCoordinateWedges_eq_sumFin _ _).symm
    _ = sumBoxBoundaries primitive surface.partition.leaves :=
      sumCoordinateWedges_boxTriangles _ _
    _ = rectangleBoundary primitive depth surface.partition.parent :=
      by
      rw [surface.partition.leaves_eq, sumBoxBoundaries_cells]

/-- The cached error-controlled energy sample uses that same geometric exterior boundary; no separate
boundary-identification witness is needed. -/
theorem affineSample_boundaryArea {depth : Nat} (surface : TriangulatedPartition depth)
    (primitive : Canonical -> Canonical)
    (coefficient : Fin (boxTriangles surface.partition.leaves).length ->
      Canonical)
    (radius : Fraction.Rational) (positive : 0 < radius) :
    (surface.affineSample (fun vertex => primitive (surface.mesh.coordinate vertex))
      coefficient radius positive).boundaryArea =
        rectangleBoundary (fun point => energyPrimitivePoint
          (primitive point)) depth surface.partition.parent :=
  boundaryArea_eq_rectangleBoundary surface
    (fun point => energyPrimitivePoint (primitive point))

/-- The computed affine energy, after paying all computed local errors, is bounded by the energy on the actual
subdivided outer sides. Establishing smallness of those errors for prepared integrals remains the analytic step. -/
theorem affineSample_energy_le_rectangleBoundary {depth : Nat} (surface : TriangulatedPartition
  depth)
    (primitive : Canonical -> Canonical)
    (coefficient : Fin (boxTriangles surface.partition.leaves).length ->
      Canonical)
    (radius : Fraction.Rational) (positive : 0 < radius) :
    let sample := surface.affineSample (fun vertex => primitive (surface.mesh.coordinate vertex))
      coefficient radius positive
    sample.affineEnergy - sample.errorBudget <=
      (rectangleBoundary (fun point => energyPrimitivePoint
        (primitive point)) depth surface.partition.parent).im / 4 := by
  have bounded := (surface.affineSample (fun vertex => primitive (surface.mesh.coordinate vertex))
    coefficient radius positive).affineEnergy_sub_errorBudget_le_boundaryEnergy
  rw [affineSample_boundaryArea
    surface primitive coefficient radius positive] at bounded
  exact bounded

end TriangulatedPartition

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
