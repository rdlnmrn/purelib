module

public import Purelib.Topology.Surface.Triangulation.Occurrence
public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Topology.Polygon.Stokes

/-! # Occurrence vertex-link checking

Submitted link orders use the original corners and the original cached gluing.
Each finite check retains a witness of the particular failed condition.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceIncidence

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

set_option genInjectivity false in
/-- The link check retains success or an exact violation in the submitted order. -/
inductive LinkPreparation (checked : OccurrenceIncidence gluing) (vertex : Fin vertexCount)
    (order : LinkOrder owner) where
  /-- The submitted order is a valid exhaustive link. -/
  | link (value : checked.VertexLink vertex order)
  /-- The order is empty. -/
  | empty (violation : order.corners = [])
  /-- The order repeats an original corner. -/
  | duplicate (violation : ¬ order.corners.Nodup)
  /-- This entry is at a different original vertex. -/
  | wrongVertex (index : Fin order.corners.length) (violation : ¬ order.AtVertex vertex index)
  /-- This original incident occurrence was omitted. -/
  | missing (index : Fin (faceCount * 3)) (violation : ¬ order.Covered vertex index)
  /-- This adjacent pair does not follow the original successor. -/
  | adjacency (index : Fin order.corners.length) (violation : ¬ checked.Adjacent order index)
  /-- The original endpoint steps fail the requested condition. -/
  | endpoints (violation : ¬ checked.Endpoints order)

namespace LinkPreparation

/-- The submitted link passed every finite condition. -/
@[expose] def Accepted {checked : OccurrenceIncidence gluing} {vertex : Fin vertexCount}
    {order : LinkOrder owner} : checked.LinkPreparation vertex order → Prop
  | .link _ => True
  | _ => False

/-- Recover the exhaustive original link from its successful check. -/
theorem value {checked : OccurrenceIncidence gluing} {vertex : Fin vertexCount}
    {order : LinkOrder owner} (result : checked.LinkPreparation vertex order)
    (accepted : result.Accepted) : checked.VertexLink vertex order := by
  cases result with
  | link value => exact value
  | empty => exact False.elim accepted
  | duplicate => exact False.elim accepted
  | wrongVertex => exact False.elim accepted
  | missing => exact False.elim accepted
  | adjacency => exact False.elim accepted
  | endpoints => exact False.elim accepted

end LinkPreparation

/-- Check the supplied original corner order and retain the first finite failure. -/
@[expose] def prepareLink (checked : OccurrenceIncidence gluing) (vertex : Fin vertexCount)
    (order : LinkOrder owner) : checked.LinkPreparation vertex order :=
  if empty : order.corners = [] then .empty empty
  else if unique : order.corners.Nodup then
    match Purelib.Data.Fin.Check.check (order.AtVertex vertex) with
    | .invalid index violation => .wrongVertex index violation
    | .valid atVertex =>
        match Purelib.Data.Fin.Check.check (order.Covered vertex) with
        | .invalid index violation => .missing index violation
        | .valid covered =>
            match Purelib.Data.Fin.Check.check (checked.Adjacent order) with
            | .invalid index violation => .adjacency index violation
            | .valid adjacent =>
                if endpoints : checked.Endpoints order then
                  .link ⟨empty, unique, atVertex, covered, adjacent, endpoints⟩
                else .endpoints endpoints
  else .duplicate unique

end Purelib.Topology.Surface.Triangulation.OccurrenceIncidence
