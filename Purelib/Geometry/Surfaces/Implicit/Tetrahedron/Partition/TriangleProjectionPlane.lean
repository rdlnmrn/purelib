module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Projection
public import Purelib.Geometry.Space.Metric
import Purelib.Geometry.Space.Box.Tetrahedra.Planes

/-! # The original sampled affine extension as a spatial plane -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- The signed combination of the four original weight planes using the original sample values. -/
public def affineExtensionPlane (volume : SectionVolume equation partition) (leaf : Fin partition.leaves.length)
    (index : Fin 6) : Plane3 Rational :=
  let readings := ((volume.get leaf).get index).readings
  (partition.leaves.get leaf).tetrahedronAffinePlane index readings.value

/-- The normal of the original affine plane reads the unchanged sampled line slope. -/
public theorem affineExtensionPlane_slope (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (direction : Fin 3 → Rational) :
    (volume.affineExtensionPlane leaf index).normal.dot ⟨direction 0, direction 1, direction 2⟩ =
      volume.affineDirectionalSlope leaf index direction := by
  rw [affineDirectionalSlope_read]
  exact (partition.leaves.get leaf).tetrahedronAffinePlane_slope index
    ((volume.get leaf).get index).readings.value direction

/-- Each spatial level of the original plane is the exact signed sampled extension. -/
public theorem affineExtensionPlane_level (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point : Fin 3 → Rational) :
    let plane := volume.affineExtensionPlane leaf index
    plane.normal.dot ⟨point 0, point 1, point 2⟩ + plane.constant = volume.affineExtension leaf index point := by
  rw [affineExtension_read]
  exact (partition.leaves.get leaf).tetrahedronAffinePlane_level index
    ((volume.get leaf).get index).readings.value point

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
