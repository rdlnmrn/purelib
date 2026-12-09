module
import Purelib.Data.List.OfFn.Basic

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideBanks
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideAreaFlux
import Purelib.Data.List.Map

/-! # Endpoint bounds for contained side banks

The scalar endpoints come from the original combined boundary and exposed
occurrences, including repeated and collapsed sides. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Both endpoints of an original combined occurrence lie in the closed box.

The boundary case uses the selected original leaf, and the exposed case uses
the same retained selected occurrence. -/
theorem FilteredIncidence.combined_endpoints_inside {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face)
    (item : IndexedSide (boxLineSequence box face).leaves) (member : item ∈ work.combinedSides) :
    box.Contains (sourceCoordinates (boxLineSequence box face).leaves item.val).1 ∧
      box.Contains (sourceCoordinates (boxLineSequence box face).leaves item.val).2 := by
  have cases := Membership.mem_append.mp member
  cases cases with
  | inr exposed => exact work.exposedSide_endpoints_inside item exposed
  | inl boundary =>
      have selected := (work.mem_boundarySides item).mp boundary
      have contained := (work.selectedIndex_contained item.val.source).mp selected.2
      rw [item.coordinates]
      revert contained
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) item.val.first
      · intro h; exact ⟨h.1, h.2.1⟩
      · intro h; exact ⟨h.2.1, h.2.2⟩
      · intro h; exact ⟨h.2.2, h.1⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Each scalar endpoint in an original combined side bank is bounded by that box side.

The bank is the filtered ordered family of original occurrences, with the
same vertex and endpoint readbacks used by the interval-flux construction. -/
theorem FilteredIncidence.combinedBank_scalar_bounds {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :
    ∀ e ∈ occurrenceScalarBank boundary (work.combinedBank boundary),
      sideLower box boundary ≤ e.1 ∧ e.1 ≤ sideUpper box boundary ∧
      sideLower box boundary ≤ e.2 ∧ e.2 ≤ sideUpper box boundary := by
  intro e member
  obtain ⟨item, itemMember, equal⟩ := Map.mem_map.mp member
  cases equal
  rw [work.combinedBank_readback] at itemMember
  obtain ⟨position, _, equal⟩ := Map.mem_map.mp itemMember
  cases equal
  have originalMember : work.combinedAt position ∈ work.combinedSides := by
    rw [← work.combinedAt_readback]
    exact OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩
  have inside := work.combined_endpoints_inside (work.combinedAt position) originalMember
  have readback := edge_coordinates cornerIndex _ cornerIndex_coordinates (work.combinedAt position)
  have first := congrArg Prod.fst readback
  have last := congrArg Prod.snd readback
  change box.Contains _ ∧ box.Contains _ at inside
  rw [← first, ← last] at inside
  revert inside
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary <;>
    intro inside
  · exact ⟨inside.1.1, inside.1.2.1, inside.2.1, inside.2.2.1⟩
  · exact ⟨inside.1.2.2.1, inside.1.2.2.2, inside.2.2.2.1, inside.2.2.2.2⟩
  · exact ⟨inside.1.1, inside.1.2.1, inside.2.1, inside.2.2.1⟩
  · exact ⟨inside.1.2.2.1, inside.1.2.2.2, inside.2.2.2.1, inside.2.2.2.2⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
