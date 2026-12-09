module

public import TestPurelib.Topology.Surface.Annulus
public import TestPurelib.Topology.Surface.Tetrahedron
public import Purelib.Topology.Surface.Triangulation.Relabeling

/-!
# Original surface relabeling clients

The annulus and closed tetrahedron keep their original nominal parents and
actual face/cell occurrence positions. Explicit vertex swaps transport their
complete cached gluings and exhaustive boundary/closed link orders.
-/

public section

namespace TestPurelib.Topology.Surface.Relabeling

open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Fin (Bijection)

/-- Interchange original annulus vertices zero and one, retaining every other original vertex label. -/
@[expose] def annulusSwap (vertex : Fin 6) : Fin 6 :=
  if vertex.val = 0 then 1 else if vertex.val = 1 then 0 else vertex

/-- The same explicit swap and inverse certify the original annulus vertex bijection. -/
@[expose] def annulusVertices : Bijection 6 6 :=
  ⟨annulusSwap, annulusSwap, by decide, by decide⟩

/-- Transport the actual original annulus gluing table, not a pairing reconstructed from endpoint labels. -/
@[expose] def annulusGluing := Annulus.gluing.map annulusVertices.forward

/-- Transport every original annulus link from the retained order at its same inverse original vertex. -/
@[expose] def annulusOrders := Manifold.relabelOrders annulusVertices Annulus.orders

/-- The original annulus manifold certificate transports to those actual retained target tables and orders. -/
theorem annulus : Manifold annulusGluing annulusOrders := Annulus.surface.relabel annulusVertices

/-- The first face has the actually swapped labels at its same original cyclic occurrence positions. -/
theorem annulus_face : ((Annulus.owner.mapVertices annulusVertices.forward).faces 0) = ⟨1, 0, 4⟩ := rfl

/-- Every annulus corner reads the same original cached slot value at its original bounded occurrence code. -/
theorem annulus_slots (index : Fin 18) : (annulusGluing.slots index).val = (Annulus.gluing.slots index).val :=
  congrArg Fin.val (Gluing.map_slots annulusVertices.forward Annulus.gluing index)

/-- Every annulus cell reads the same original corner-code value from the actual retained inverse cache. -/
theorem annulus_corners (index : Fin 18) :
    annulusGluing.corners index = Annulus.gluing.corners index :=
  Gluing.map_corners annulusVertices.forward Annulus.gluing index

/-- Every original annulus corner keeps its actual successor or original boundary absence under relabeling. -/
theorem annulus_successor (corner : Corner Annulus.owner) :
    annulus.incidence.successor (corner.map annulusVertices.forward) =
      (Annulus.surface.incidence.successor corner).map (Corner.map annulusVertices.forward) :=
  Incidence.relabel_successor Annulus.surface.incidence annulusVertices corner

/-- The mapped original vertex retains exactly its same original boundary link order and path flag. -/
theorem annulus_order (vertex : Fin 6) :
    annulusOrders (annulusVertices.forward vertex) = (Annulus.orders vertex).map annulusVertices.forward :=
  Manifold.relabelOrders_forward annulusVertices Annulus.orders vertex

/-- Interchange original tetrahedron vertices zero and one without changing its original face or cell occurrences. -/
@[expose] def tetrahedronSwap (vertex : Fin 4) : Fin 4 :=
  if vertex.val = 0 then 1 else if vertex.val = 1 then 0 else vertex

/-- The same actual swap and inverse certify the original closed tetrahedron vertex relabeling. -/
@[expose] def tetrahedronVertices : Bijection 4 4 :=
  ⟨tetrahedronSwap, tetrahedronSwap, by decide, by decide⟩

/-- Transport the original closed tetrahedron gluing by its retained bounded table entries. -/
@[expose] def tetrahedronGluing := Tetrahedron.gluing.map tetrahedronVertices.forward

/-- Transport every same original closed tetrahedron link in its existing cyclic occurrence order. -/
@[expose] def tetrahedronOrders := Manifold.relabelOrders tetrahedronVertices Tetrahedron.orders

/-- The actual original closed tetrahedron remains a checked manifold after its explicit vertex relabeling. -/
theorem tetrahedron : Manifold tetrahedronGluing tetrahedronOrders :=
  Tetrahedron.surface.relabel tetrahedronVertices

/-- The same original tetrahedron internal occurrence keeps its actual original face and cyclic position. -/
theorem tetrahedron_cell (slot : Slot Tetrahedron.owner) :
    tetrahedron.incidence.corner (slot.map tetrahedronVertices.forward) =
      (Tetrahedron.surface.incidence.corner slot).map tetrahedronVertices.forward :=
  Incidence.relabel_corner Tetrahedron.surface.incidence tetrahedronVertices slot

/-- Relabeling preserves every original closed link's same complete corner order and cycle flag. -/
theorem tetrahedron_order (vertex : Fin 4) :
    tetrahedronOrders (tetrahedronVertices.forward vertex) =
      (Tetrahedron.orders vertex).map tetrahedronVertices.forward :=
  Manifold.relabelOrders_forward tetrahedronVertices Tetrahedron.orders vertex

end TestPurelib.Topology.Surface.Relabeling
