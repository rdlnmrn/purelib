module

public import Purelib.Topology.Surface.Sewing.Interval
public import Purelib.Topology.Polygon.Stokes.BoundaryFan
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-! # The two local disk fans on an arbitrary common connected interval -/

namespace Purelib.Topology.Polygon.Stokes.Triangulation.IntervalSewing

open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)

/-- The first shared vertex in either local disk. -/
private def start (segments : Nat) : Fin (segments + 1 + 3) :=
  Fin.castAdd 3 ⟨0, Nat.zero_lt_succ _⟩

/-- The last shared vertex in either local disk. -/
private def finish (segments : Nat) : Fin (segments + 1 + 3) :=
  Fin.castAdd 3 (Fin.last segments)

/-- The two unshared rectangle corners and the local fan center occupy the final three positions. -/
private def localVertex (segments : Nat) (index : Fin 3) : Fin (segments + 1 + 3) :=
  Fin.natAdd (segments + 1) index

/-- Read the actual other three sides of one rectangle in their original orientation. -/
private def exterior (segments : Nat) (reversed : Bool) : List (OrientedEdge (segments + 1 + 3)) :=
  let first := if reversed then start segments else finish segments
  let last := if reversed then finish segments else start segments
  [⟨first, localVertex segments 0⟩, ⟨localVertex segments 0, localVertex segments 1⟩,
    ⟨localVertex segments 1, last⟩]

/-- The actual bounded shared interval in the local rectangle's original vertex indices. -/
private def common (segments : Nat) : List (OrientedEdge (segments + 1 + 3)) :=
  (intervalEdges segments).map (OrientedEdge.map (Fin.castAdd 3))

/-- The shared interval connects the first and last vertices by its actual index word. -/
private theorem common_path (segments : Nat) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (common segments) (start segments) (finish segments) := by
  cases segments with
  | zero => exact .nil _
  | succ segments =>
    unfold common intervalEdges
    rw [OfFn.Basic.map_ofFn]
    exact pathEndpoints_ofFn OrientedEdge.start OrientedEdge.finish
      (fun index : Fin (segments + 1) =>
        (⟨Fin.castAdd 3 index.castSucc, Fin.castAdd 3 index.succ⟩ : OrientedEdge (segments + 1 + 1 + 3)))
      (fun _ => rfl)

/-- The original common interval is traversed forward on the first bank and backward on the second. -/
private def directed (segments : Nat) (reversed : Bool) : List (OrientedEdge (segments + 1 + 3)) :=
  if reversed then (common segments).reverse.map OrientedEdge.reverse else common segments

/-- The actual closed local rectangle boundary uses the original three outer edges and common seam. -/
public def rectangleBoundary (segments : Nat) (reversed : Bool) : List (OrientedEdge (segments + 1 + 3)) :=
  exterior segments reversed ++ directed segments reversed

/-- The actual common and exterior words meet at the same shared endpoint labels. -/
private theorem boundary_path (segments : Nat) (reversed : Bool) :
    let base := if reversed then start segments else finish segments
    PathEndpoints OrientedEdge.start OrientedEdge.finish (rectangleBoundary segments reversed) base base := by
  cases reversed
  · exact (.cons (.cons (.cons (.nil (start segments)))) :
      PathEndpoints OrientedEdge.start OrientedEdge.finish (exterior segments false)
        (finish segments) (start segments)).append (common_path segments)
  · exact (.cons (.cons (.cons (.nil (finish segments)))) :
      PathEndpoints OrientedEdge.start OrientedEdge.finish (exterior segments true)
        (start segments) (finish segments)).append
      ((common_path segments).reverse OrientedEdge.reverse OrientedEdge.reverse_start OrientedEdge.reverse_finish)

/-- The actual local word contains the original exterior occurrences. -/
private theorem boundary_nonempty (segments : Nat) (reversed : Bool) :
    0 < (rectangleBoundary segments reversed).length := by
  unfold rectangleBoundary
  rw [Append.length_append]
  exact Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right 3 _)

/-- The exact face count is the three exterior sides and one face per common segment. -/
private theorem boundary_length (segments : Nat) (reversed : Bool) :
    (rectangleBoundary segments reversed).length = 3 + segments := by
  unfold rectangleBoundary directed common intervalEdges
  cases reversed
  · rw [Append.length_append]
    change 3 + ((List.ofFn _).map _).length = _
    rw [Map.length_map, OfFn.Basic.length_ofFn]
  · rw [Append.length_append]
    change 3 + (((List.ofFn _).map _).reverse.map _).length = _
    rw [Map.length_map, Reverse.length_reverse, Map.length_map, OfFn.Basic.length_ofFn]

/-- The exact two local fans use one original triangle on each directed boundary occurrence. -/
public def rectangleFan (segments : Nat) (reversed : Bool) :
    Triangulation (segments + 1 + 3) (rectangleBoundary segments reversed).length :=
  let ordered := rectangleBoundary segments reversed
  let positive := boundary_nonempty segments reversed
  ofBoundaryFan (localVertex segments 2) ordered positive ((boundary_path segments reversed).closed_successor positive)

/-- The local fan has its original topological disk count from the actual active vertices and edge words. -/
public theorem rectangleFan_euler (segments : Nat) (reversed : Bool) :
    (rectangleFan segments reversed).eulerCharacteristic = 1 := by
  unfold rectangleFan Stokes.Triangulation.eulerCharacteristic
  rw [ofBoundaryFan_boundary, ofBoundaryFan_internalEdges, Map.length_map, boundary_length]
  omega0

/-- Group the two original local fans along exactly their connected common segment bank. -/
public def rectangleFans (segments : Nat) :
    IntervalSewing (rectangleFan segments false) (rectangleFan segments true) where
  firstExterior := exterior segments false
  lastExterior := exterior segments true
  firstBoundary := by
    unfold rectangleFan
    rw [ofBoundaryFan_boundary]
    exact Permutation.refl _
  lastBoundary := by
    unfold rectangleFan
    rw [ofBoundaryFan_boundary]
    apply Permutation.append_left _
    have original := Permutation.map OrientedEdge.reverse (Permutation.reverse (common segments))
    unfold common at original
    rw [Map.map_map] at original
    exact original.symm

/-- The two local disks sewn along the actual connected interval have one independent Euler count. -/
public theorem rectangleFans_euler (segments : Nat) :
    (rectangleFans segments).triangulation.eulerCharacteristic = 1 := by
  rw [IntervalSewing.euler, rectangleFan_euler, rectangleFan_euler]
  rfl

end Purelib.Topology.Polygon.Stokes.Triangulation.IntervalSewing
