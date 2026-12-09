module

public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Data.List.Map

/-! # Exact local clocks of a retained signed endpoint word -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord


variable {depth : Nat} {edge : ParameterEdge}

/-- The original unit clock word interpolates to the complete retained signed word. -/
private theorem mapped_unit_eq (unit : EndpointWord depth .first .last)
    (word : EndpointWord depth edge.left edge.right) :
    unit.val.map (fun clock => edge.interpolate clock.parameter clock.inside) = word.val :=
  (congrArg (List.map (fun clock : Endpoint => edge.interpolate clock.parameter clock.inside)) unit.property).trans
    ((edge.interpolate_unitWord depth).trans word.property.symm)

/-- Read the actual local clock at the same original bounded endpoint position.

Both supplied words retain their finite spine. Interpolation preserves
all repeated occurrences and the ordinal of each selected endpoint.
-/
public def localClock (unit : EndpointWord depth .first .last)
    (word : EndpointWord depth edge.left edge.right) (vertex : Fin word.val.length) : Endpoint :=
  let mapped := mapped_unit_eq unit word
  let size := (congrArg List.length mapped).symm.trans
    (Purelib.Data.List.Map.length_map (fun clock => edge.interpolate clock.parameter clock.inside) unit.val)
  unit.get (Fin.cast size vertex)

/-- The selected local clock interpolates to the same actual retained signed word entry. -/
public theorem localClock_interpolate (unit : EndpointWord depth .first .last)
    (word : EndpointWord depth edge.left edge.right) (vertex : Fin word.val.length) :
    let clock := localClock unit word vertex
    edge.interpolate clock.parameter clock.inside = word.get vertex := by
  intro clock
  let transform := fun clock : Endpoint => edge.interpolate clock.parameter clock.inside
  let mapped := mapped_unit_eq unit word
  have mappedBound : vertex.val < (unit.val.map transform).length :=
    vertex.isLt.trans_eq (congrArg List.length mapped).symm
  have bounded : vertex.val < unit.val.length :=
    mappedBound.trans_eq (Purelib.Data.List.Map.length_map transform unit.val)
  have original := Purelib.Data.List.Map.getElem_map transform unit.val vertex.val bounded mappedBound
  exact original.symm.trans (getElem_congr mapped rfl mappedBound)

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
