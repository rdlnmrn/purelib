module
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.CrossingStripPort
public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Edge.SectorArcs

/-! # Original arc occurrences from two located ports of the same affine seam -/

namespace Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing.Strip.LocatedPort

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Box.Partition.Tetrahedra (Index)
open Box.Partition.Tetrahedra.PortOccurrence (Arc)

variable {box : Box} {partition : box.Partition} {entry inward : Canonical}

/-- Restore the two located ports to the actual indexed tetrahedron as a directed affine arc.

The displayed endpoint gives the port incidence. The other located
point is on the same original seam and determines the departing ray.
Both locations use the identical original interpolation and sign order.
-/
public def arc (cell : Index partition) (order : Bijection 4 4)
    (values : Index partition → Fin 4 → Rational) (seam : Fin 4 → Rational)
    (start : LocatedPort entry (fun i => values cell (order.forward i)) (fun i => seam (order.forward i)))
    (other : LocatedPort inward (fun i => values cell (order.forward i)) (fun i => seam (order.forward i)))
    (exit : Bool) : Arc partition values :=
  ⟨⟨cell, ⟨start.point.reindex order.reverse, exit⟩⟩, other.point.reindex order.reverse, seam,
    ⟨(start.point.affine_restore order (values cell)).trans start.zero,
      (start.point.affine_restore order seam).trans start.onSeam⟩,
    ⟨(other.point.affine_restore order (values cell)).trans other.zero,
      (other.point.affine_restore order seam).trans other.onSeam⟩⟩

end Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing.Strip.LocatedPort
