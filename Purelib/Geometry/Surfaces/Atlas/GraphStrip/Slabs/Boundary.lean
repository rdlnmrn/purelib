module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Triangulation
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Data.List.Filter
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # The original boundary and Euler count of a generated slab surface -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface.Triangulation

variable {strip : GraphStrip} {cuts : List Rational}

/-- Traverse every actual exterior component in the original generated slab incidence.

The retained component lists include the cyclic endpoint steps and the
exhaustive occurrence certificate of the original boundary.
-/
def exterior (slabs : Slabs strip cuts) : BoundaryComponents slabs.topology :=
  BoundaryComponents.ofManifold slabs.topology

/-- Every vertex of the generated slab surface lies on its original exterior. -/
theorem interiorVertices_empty (slabs : Slabs strip cuts) : slabs.topology.interiorVertices = [] := by
  cases reading : slabs.topology.interiorVertices with
  | nil => rfl
  | cons head tail =>
      have member : head ∈ slabs.topology.interiorVertices := reading.symm ▸ List.Mem.head _
      change head ∈ (List.ofFn id).filter
        (fun vertex => (Purelib.Data.Vector.Basic.vectorOfFn slabs.incidence.property.linkOrder vertex).closed)
        at member
      have selected := (Purelib.Data.List.Filter.mem_filter.mp member).2
      rw [Purelib.Data.Vector.Basic.vectorOfFn_apply, slabs.linkOrder_open] at selected
      cases selected

/-- Every original slab boundary vertex corresponds to exactly one retained exterior edge occurrence. -/
theorem boundary_count (slabs : Slabs strip cuts) :
    slabs.triangulation.boundary.length = (slabs.intervals.length + 1) + (slabs.intervals.length + 1) := by
  have count := slabs.topology.vertex_count
  rw [slabs.interiorVertices_empty, List.length_nil, Nat.zero_add, slabs.topology.boundary_count] at count
  exact count

/-- The actual original vertex, edge and triangle banks of a generated slab chain have Euler count one. -/
theorem eulerCharacteristic (slabs : Slabs strip cuts) : slabs.triangulation.eulerCharacteristic = 1 := by
  have weighted := slabs.topology.weighted_vertex_face_count
  rw [slabs.interiorVertices_empty, List.length_nil, slabs.topology.boundary_count, slabs.boundary_count] at weighted
  omega0

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
