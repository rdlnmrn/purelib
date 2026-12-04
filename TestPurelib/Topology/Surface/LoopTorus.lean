module

public import Purelib.Topology.Surface.Triangulation.Link.Occurrence
public import Purelib.Topology.Polygon.Stokes

/-! # One-vertex loop-edge torus

The three internal cells remain distinct list positions although their
oriented endpoint pairs all project to the same loop.
-/

public section

namespace TestPurelib.Topology.Surface.LoopTorus

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The common projected oriented loop. -/
@[expose] def edge : Stokes.OrientedEdge 1 := ⟨0, 0⟩

/-- Both original faces retain all three original corner occurrences. -/
@[expose] def faces (_ : Fin 2) : Stokes.OrientedTriangle 1 := ⟨0, 0, 0⟩

/-- The original one-vertex, two-face parent with three distinct edge positions. -/
@[expose] def owner : Stokes.Triangulation 1 2 where
  faces := faces
  boundary := []
  internalEdges := [edge, edge, edge]
  incidence := .cons edge (.cons edge (.cons edge (.cons edge (.cons edge (.cons edge .nil)))))

/-- Original face-corner codes map to original slot codes. -/
@[expose] def slots (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 0 else if index.val = 1 then 2 else if index.val = 2 then 4
  else if index.val = 3 then 5 else if index.val = 4 then 1 else 3

/-- Original slot codes map back to original face-corner codes. -/
@[expose] def corners (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 0 else if index.val = 1 then 4 else if index.val = 2 then 1
  else if index.val = 3 then 5 else if index.val = 4 then 2 else 3

/-- The actual original cached gluing tables. -/
@[expose] def gluing : Gluing owner := Gluing.ofMaps slots corners

/-- The original cached tables satisfy their occurrence checks. -/
theorem incidenceAccepted : (prepareOccurrence gluing).Accepted := by
  change True
  exact True.intro

/-- The original incidence certificate is extracted from the actual finite check. -/
theorem incidence : OccurrenceIncidence gluing := (prepareOccurrence gluing).value incidenceAccepted

/-- The old simplicial checker rejects the first repeated original face. -/
theorem oldCheckerRejects : (prepare gluing).Rejected := by
  change True
  exact True.intro

/-- The specified original corners in their cyclic link order. -/
@[expose] def order : LinkOrder owner := LinkOrder.cycle [
  ⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩]

/-- The sole original vertex has the submitted exhaustive closed successor link. -/
theorem linkAccepted : (incidence.prepareLink 0 order).Accepted := by
  change True
  exact True.intro

/-- The original corner sequence is certified by the actual finite link check. -/
theorem link : incidence.VertexLink 0 order := (incidence.prepareLink 0 order).value linkAccepted

/-- The original vertices, edge-cell positions, and faces have Euler count zero. -/
theorem euler : (1 : Int) - owner.internalEdges.length + 2 = 0 := by decide

end TestPurelib.Topology.Surface.LoopTorus

end
