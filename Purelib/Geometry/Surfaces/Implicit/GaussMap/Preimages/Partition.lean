module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Coordinates
public import Purelib.Geometry.Space.Box.Partition.Reindex

/-! # The original spatial partition in a cyclic normal chart -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {box : Box}

/-- Put the same original cut tree into the chosen cyclic normal coordinates.

The result is the actual partition of the exact chart box. Every source
leaf retains its original position in the lower-then-upper enumeration.
-/
public def chartPartition (normal : Fin 3) (source : box.Partition) :
    Box.Partition.Reindexed (coordinateOrder normal) source (chartBox normal box) :=
  source.reindex (coordinateOrder normal) (chartBox normal box) (chartBox_axis normal box)

/-- An original leaf contains a physical point exactly when its corresponding chart leaf does. -/
public theorem chartPartition_leaf_contains (normal : Fin 3) (source : box.Partition)
    (index : Fin source.leaves.length) (point : Vector3 Rational) :
    let saved := chartPartition normal source
    (saved.partition.leaves.get (saved.leaf index)).Contains (spatialCoordinate (chartPoint normal point)) ↔
      (source.leaves.get index).Contains (spatialCoordinate point) :=
  ((chartPartition normal source).leaf_axes index).contains (chartPoint_coordinate normal point)

/-- The same original leaf remains the strict owner after rotating a physical observation. -/
public theorem chartPartition_leaf_strictContains (normal : Fin 3) (source : box.Partition)
    (index : Fin source.leaves.length) (point : Vector3 Rational) :
    let saved := chartPartition normal source
    (saved.partition.leaves.get (saved.leaf index)).StrictContains (spatialCoordinate (chartPoint normal point)) ↔
      (source.leaves.get index).StrictContains (spatialCoordinate point) :=
  ((chartPartition normal source).leaf_axes index).strictContains (chartPoint_coordinate normal point)

/-- The actual chart lookup returns the original leaf occurrence, including when the point lies on a cut. -/
public theorem chartPartition_locate (normal : Fin 3) (source : box.Partition) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point)) :
    let saved := chartPartition normal source
    (saved.partition.locate (spatialCoordinate (chartPoint normal point))
      ((chartBox_contains normal box point).mpr inside)).val =
      saved.leaf (source.locate (spatialCoordinate point) inside).val :=
  (chartPartition normal source).locate _ _ (chartPoint_coordinate normal point) inside
    ((chartBox_contains normal box point).mpr inside)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
