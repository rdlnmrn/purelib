module
import Purelib.Data.Fin.Cases

public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic

/-!
# Original two-face quadrilateral surface

The original four vertices, six corner occurrences and one paired diagonal
retain the same face, incidence and vertex-link caches. This is the original
square fixture's topology owner; coordinate realizations and metric/source
observations remain separate. The Euler count reads only its original cells.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Quadrilateral

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- The two original faces share the zero-to-one seam oppositely. -/
@[expose] def faces (index : Fin 2) : Stokes.OrientedTriangle 4 :=
  if index.val = 0 then ⟨0, 1, 2⟩ else ⟨0, 3, 1⟩

/-- Retain the same original disk owner and its boundary/internal edge banks. -/
@[expose] def disk : Stokes.Triangulation 4 2 := EdgeCancellation.triangulateFaces faces

/-- The original corner-to-slot table keeps the two opposite seam occurrences at positions zero and five. -/
@[expose] def slots (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 4 else if index.val = 1 then 0 else if index.val = 2 then 1
  else if index.val = 3 then 2 else if index.val = 4 then 3 else 5

/-- The original slot-to-corner table retains all six unchanged bounded corner positions. -/
@[expose] def corners (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 1 else if index.val = 1 then 2 else if index.val = 2 then 3
  else if index.val = 3 then 4 else if index.val = 4 then 0 else 5

/-- Materialize the same original disk's actual occurrence correspondence once. -/
@[expose] def gluing : Gluing disk := Gluing.ofMaps slots corners

/-- The original vertex orders follow their actual boundary link paths through the same seam. -/
@[expose] def orders : VectorData (LinkOrder disk) 4 := vectorOfFn fun vertex =>
  if vertex.val = 0 then LinkOrder.path [Corner.ofCode disk 0, Corner.ofCode disk 3]
  else if vertex.val = 1 then LinkOrder.path [Corner.ofCode disk 5, Corner.ofCode disk 1]
  else if vertex.val = 2 then LinkOrder.path [Corner.ofCode disk 2]
  else LinkOrder.path [Corner.ofCode disk 4]

/-- The actual original disk passes complete topology preparation. -/
private theorem topologyAccepted : (Manifold.prepare gluing orders).Accepted := by
  change True
  exact True.intro

/-- Read the same original complete topology certificate from the successful procedure. -/
theorem surface : Manifold gluing orders := Manifold.Preparation.value _ topologyAccepted

/-- The original cell banks contain four boundary edges and one actual paired diagonal. -/
theorem cell_counts : disk.boundary.length = 4 ∧ disk.internalEdges.length = 1 := by
  constructor <;> decide

/-- The original four vertices, five edge cells and two faces have independent Euler count one. -/
theorem euler : disk.eulerCharacteristic = 1 := rfl

/-- The original paired diagonal retains its two opposite original face-corner occurrences. -/
theorem internal_corners :
    surface.incidence.corner (.interior ⟨0, by decide⟩ false) = Corner.ofCode disk 0 ∧
      surface.incidence.corner (.interior ⟨0, by decide⟩ true) = Corner.ofCode disk 5 := by
  constructor <;> decide

end Purelib.Topology.Surface.Triangulation.Quadrilateral

namespace Purelib.Topology.Surface.Triangulation.Quadrilateral

/-- The first original boundary slot is the top edge's actual source corner.

The supplied slot and its original finite bound are retained. Its zero
coordinate identifies the old checked incidence without constructing a
new slot, gluing, face, or boundary traversal.
-/
theorem boundary_first_corner (selected : Fin disk.boundary.length) (zero : selected.val = 0) :
    surface.incidence.corner (.boundary selected) = Corner.ofCode disk 1 := by
  have same : selected = ⟨0, by decide⟩ := Fin.ext zero
  cases same
  decide

end Purelib.Topology.Surface.Triangulation.Quadrilateral

namespace Purelib.Topology.Surface.Triangulation.Quadrilateral

open Purelib.Data.Fin

/-- All four original boundary slots retain their actual source corner codes in stored order.

The finite cast changes only the endpoint bound using the independently
retained cell count. The old slots remain top, left, bottom, right; no
boundary traversal, incidence table or face owner is reconstructed.
-/
theorem boundary_corner (side : Fin 4) :
    surface.incidence.corner (.boundary (Fin.cast cell_counts.1.symm side)) =
      if side.val = 0 then Corner.ofCode disk 1 else if side.val = 1 then Corner.ofCode disk 2
      else if side.val = 2 then Corner.ofCode disk 3 else Corner.ofCode disk 4 := by
  rcases Cases.quarticCycleFinFourCases side with rfl | rfl | rfl | rfl
  · exact boundary_first_corner _ rfl
  · decide
  · decide
  · decide

end Purelib.Topology.Surface.Triangulation.Quadrilateral
