module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
public import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic

/-! The actual first-return orbit closes the same retained inward sheet
paths at a chosen original sheet. The stored orbit and concatenated indexed
word retain their original lift and return map. No single-cycle or closing
certificate is supplied by the caller.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}

/-- Concatenating actual retained sheet paths follows the same original return-map positional path. -/
private theorem paths_along (lifted : continuations.Lift) {labels : List (Fin degree.value)}
    {first last : Fin degree.value}
    (path : PathEndpoints (fun index => index) lifted.matching.forward labels first last) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (labels.flatMap lifted.paths)
      (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) first).start
      (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) last).start := by
  induction path with
  | nil index => exact .nil _
  | @cons index remaining last tail ih => exact (lifted.paths_endpoints index).append ih

/-- A stored first-return orbit and its same actual concatenated inward sheet paths at one original source label.

The original lift remains the parent. Each orbit label selects its existing
stored path, and both labelled sources and indexed edges retain that same
order. The sources keep their original local and common edge caches, with
an exact indexed readback at every bounded position. This object closes
the chosen return component without asserting that it contains every sheet
or that it is the only component above the branch hole.
-/
@[expose] def Cycle (lifted : continuations.Lift) (base : Fin degree.value) : Type :=
  (orbit : lifted.matching.Orbit base) ×
  (sources : List (boundary.LiftedOccurrence identified)) ×
    {edges : List (Stokes.OrientedEdge vertices.count) //
      sources = orbit.labels.flatMap lifted.sources ∧ edges = orbit.labels.flatMap lifted.paths}

namespace Cycle

/-- Close one original stored return orbit through the same retained sheet-path cache without following it again. -/
@[expose] def ofOrbit (lifted : continuations.Lift) {base : Fin degree.value} (orbit : lifted.matching.Orbit base) :
    lifted.Cycle base :=
  let originalSources := lifted.sources
  let paths := lifted.paths
  let sources := orbit.labels.flatMap originalSources
  let edges := orbit.labels.flatMap paths
  ⟨orbit, sources, edges, rfl, rfl⟩

/-- Construct a closed inward path from the actual return orbit and the same retained sheet-path cache. -/
def ofBase (lifted : continuations.Lift) (base : Fin degree.value) : lifted.Cycle base :=
  ofOrbit lifted (Fin.Bijection.Orbit.ofPermutation lifted.matching base)

variable {lifted : continuations.Lift} {base : Fin degree.value}

/-- Read the same stored original return orbit without following the return map again. -/
@[expose] def orbit (cycle : lifted.Cycle base) : lifted.matching.Orbit base := cycle.1

/-- Read the same stored concatenation of actual inward indexed edges without lifting or concatenating them again. -/
@[expose] def edges (cycle : lifted.Cycle base) : List (Stokes.OrientedEdge vertices.count) := cycle.2.2.val

/-- Read the same ordered labelled source occurrences retained by this actual closed packet. -/
@[expose] def sources (cycle : lifted.Cycle base) : List (boundary.LiftedOccurrence identified) := cycle.2.1

/-- The stored packet sources concatenate the same original labelled paths in their actual return-orbit order. -/
theorem sources_eq (cycle : lifted.Cycle base) :
    cycle.sources = cycle.orbit.labels.flatMap lifted.sources := cycle.2.2.property.1

/-- Reading each original retained source edge gives exactly the same complete indexed packet word. -/
theorem sources_edges (cycle : lifted.Cycle base) : cycle.sources.map LiftedOccurrence.edge = cycle.edges := by
  have rows : ∀ labels : List (Fin degree.value),
      (labels.flatMap lifted.sources).map LiftedOccurrence.edge = labels.flatMap lifted.paths := by
    intro labels
    induction labels with
    | nil => rfl
    | cons sheet remaining ih =>
        exact (Map.map_append LiftedOccurrence.edge (lifted.sources sheet) (remaining.flatMap lifted.sources)).trans
          (congrArg₂ List.append (lifted.paths_sources sheet).symm ih)
  exact (congrArg (List.map LiftedOccurrence.edge) cycle.sources_eq).trans
    ((rows cycle.orbit.labels).trans cycle.2.2.property.2.symm)

/-- The cached labelled occurrences have the same complete length as the actual indexed packet word. -/
theorem sources_length (cycle : lifted.Cycle base) : cycle.sources.length = cycle.edges.length :=
  (Map.length_map LiftedOccurrence.edge cycle.sources).symm.trans (congrArg List.length cycle.sources_edges)

/-- Read an original bounded labelled source at the same actual indexed packet position. -/
@[expose] def source (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) :
    boundary.LiftedOccurrence identified :=
  cycle.sources[index.val]'(cycle.sources_length.symm ▸ index.isLt)

/-- The bounded retained source contains the identical original indexed edge at that packet position. -/
theorem source_edge (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) :
    (cycle.source index).edge = cycle.edges[index.val]'index.isLt := by
  have original := Map.getElem_map LiftedOccurrence.edge cycle.sources index.val
    (cycle.sources_length.symm ▸ index.isLt) (cycle.sources_edges.symm ▸ index.isLt)
  exact original.symm.trans (getElem_congr cycle.sources_edges rfl
    (cycle.sources_edges.symm ▸ index.isLt))

/-- Every actual indexed packet edge has the directed base coordinates of its same retained original source. -/
theorem source_coordinates (cycle : lifted.Cycle base) (index : Fin cycle.edges.length) :
    (vertices.coordinate (cycle.edges[index.val]'index.isLt).start,
      vertices.coordinate (cycle.edges[index.val]'index.isLt).finish) =
      (boundary.occurrence (cycle.source index).position).key :=
  (congrArg (fun edge : Stokes.OrientedEdge vertices.count =>
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)) (cycle.source_edge index).symm).trans
      (cycle.source index).coordinates

/-- Closing an original stored orbit retains that same orbit as the actual closed path's owner. -/
theorem ofOrbit_orbit (lifted : continuations.Lift) {base : Fin degree.value}
    (orbit : lifted.matching.Orbit base) : (ofOrbit lifted orbit).orbit = orbit := rfl

/-- The stored indexed word concatenates the same original cached sheet paths in their actual orbit order. -/
theorem edges_eq (cycle : lifted.Cycle base) : cycle.edges = cycle.orbit.labels.flatMap lifted.paths :=
  cycle.2.2.property.2

/-- The retained packet's coordinate sum repeats its original inward boundary once per stored return-orbit label.

Each original sheet path has the complete original coordinate word.
The retained orbit concatenates those exact paths in order, so arbitrary
integer readings preserve every boundary occurrence and its multiplicity.
-/
theorem sum_coordinates (cycle : lifted.Cycle base)
    (value : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical → Int) :
    (cycle.edges.map fun edge => value (vertices.coordinate edge.start, vertices.coordinate edge.finish)).sum =
      (cycle.orbit.labels.length : Int) * (boundary.keys.map value).sum := by
  let coordinates (edge : Stokes.OrientedEdge vertices.count) :=
    (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  let reading := value ∘ coordinates
  have paths (sheet : Fin degree.value) : (lifted.paths sheet).map reading = boundary.keys.map value := by
    have original : (lifted.paths sheet).map coordinates = boundary.keys :=
      paths_coordinates (cells := cells) (refined := refined) (vertices := vertices)
        (identified := identified) lifted sheet
    have mapped := congrArg (fun word : List (Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) => word.map value)
      original
    exact (Map.map_map value coordinates (lifted.paths sheet)).symm.trans mapped
  change (cycle.edges.map reading).sum = (cycle.orbit.labels.length : Int) * (boundary.keys.map value).sum
  rewrite [cycle.edges_eq]
  induction cycle.orbit.labels with
  | nil => exact (Int.Arithmetic.zero_mul _).symm
  | cons sheet remaining previous =>
      rewrite [Flatten.flatMap_cons, Map.map_append,
        List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc, paths sheet, previous]
      exact (Int.Arithmetic.add_comm _ _).trans (Int.Arithmetic.ofNat_succ_mul remaining.length _).symm

/-- Exact closure of the retained inward indexed word at its same original first-position source sheet. -/
@[expose] def Closed (cycle : lifted.Cycle base) : Prop :=
  PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish cycle.edges
    (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) base).start
    (identified.occurrenceEdge (boundary.occurrence ⟨0, boundary.positive⟩) base).start

/-- The same stored inward indexed word is an actual closed path without any supplied closing witness. -/
theorem closed (cycle : lifted.Cycle base) : cycle.Closed := by
  unfold Closed
  rewrite [cycle.edges_eq]
  exact paths_along lifted (PathEndpoints.ofOrbit lifted.matching base cycle.orbit)

/-- The actual first-return length counts the same complete original inward path occurrences. -/
theorem length (cycle : lifted.Cycle base) :
    cycle.edges.length = cycle.orbit.labels.length * boundary.keys.length := by
  rewrite [cycle.edges_eq]
  induction cycle.orbit.labels with
  | nil => exact (Nat.zero_mul _).symm
  | cons sheet remaining ih =>
      change (lifted.paths sheet ++ remaining.flatMap lifted.paths).length =
        (remaining.length + 1) * boundary.keys.length
      rewrite [Append.length_append, lifted.paths_length sheet, ih, Nat.succ_mul]
      exact Nat.add_comm _ _

/-- Every edge of the actual closed inward word belongs to the same remaining incidence boundary. -/
theorem mem {meshes : identified.Meshes} (cycle : lifted.Cycle base)
    (assembly : Sewing.Vertices.Meshes.Incidence meshes) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ cycle.edges) : edge ∈ assembly.triangulation.boundary := by
  rcases Flatten.mem_flatMap.mp (cycle.edges_eq ▸ member) with ⟨sheet, _, retained⟩
  exact lifted.paths_mem assembly sheet edge retained

/-- Every original stored path in the same return orbit occurs in the actual closed inward word. -/
theorem contains_path (cycle : lifted.Cycle base) (sheet : Fin degree.value) (included : sheet ∈ cycle.orbit.labels)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ lifted.paths sheet) : edge ∈ cycle.edges :=
  cycle.edges_eq.symm ▸ Flatten.mem_flatMap.mpr ⟨sheet, included, member⟩

end Cycle

/-- All actual closed return words, retaining one complete original orbit decomposition and its same path cache.

Each packet closes a stored component without following its return map
again. The finite decomposition covers every original sheet exactly once;
the actual indexed words retain their same original lift and source labels.
-/
@[expose] def Cycles (lifted : continuations.Lift) : Type :=
  (decomposition : lifted.matching.CompleteDecomposition) ×
    {cycles : List ((base : Fin degree.value) × lifted.Cycle base) //
      cycles = decomposition.components.map (fun component => ⟨component.1, Cycle.ofOrbit lifted component.2⟩)}

namespace Cycles

/-- Construct every actual closed return component once from the original bijection and retained sheet paths. -/
def ofLift (lifted : continuations.Lift) : lifted.Cycles :=
  let decomposition := Fin.Bijection.CompleteDecomposition.ofBijection lifted.matching
  let cycles := decomposition.components.map (fun component => ⟨component.1, Cycle.ofOrbit lifted component.2⟩)
  ⟨decomposition, cycles, rfl⟩

variable {lifted : continuations.Lift}

/-- Read the same original complete component decomposition without rescanning sheet labels. -/
@[expose] def decomposition (family : lifted.Cycles) : lifted.matching.CompleteDecomposition := family.1

/-- Read the same stored closed-word packets without following an orbit or concatenating its paths again. -/
@[expose] def cycles (family : lifted.Cycles) : List ((base : Fin degree.value) × lifted.Cycle base) := family.2.val

/-- The closed-word cache uses the same original component orbits and their retained order. -/
theorem cycles_eq (family : lifted.Cycles) : family.cycles = family.decomposition.components.map
    (fun component => ⟨component.1, Cycle.ofOrbit lifted component.2⟩) := family.2.property

/-- Every original positive sheet carrier supplies an actual stored closed-word packet. -/
theorem cycles_ne_nil (family : lifted.Cycles) : family.cycles ≠ [] := by
  intro empty
  have member := Map.mem_map_of_mem (family.decomposition.first_mem degree.positive)
    (f := fun component => (⟨component.1, Cycle.ofOrbit lifted component.2⟩ :
      (base : Fin degree.value) × lifted.Cycle base))
  have retained := family.cycles_eq.symm ▸ member
  exact List.not_mem_nil (empty ▸ retained)

/-- Read the same first saved closed-word packet without closing an orbit or joining its paths again. -/
def first (family : lifted.Cycles) : (base : Fin degree.value) × lifted.Cycle base :=
  family.cycles.head family.cycles_ne_nil

/-- The same first saved closed-word packet belongs to its original retained family. -/
theorem first_mem (family : lifted.Cycles) : family.first ∈ family.cycles := by
  rcases family with ⟨decomposition, cycles, same⟩
  cases cycles with
  | nil => exact (cycles_ne_nil ⟨decomposition, [], same⟩ rfl).elim
  | cons head tail => exact List.mem_cons_self

/-- Every edge of every original cached sheet path belongs to one actual retained closed return word. -/
theorem contains_path (family : lifted.Cycles) (sheet : Fin degree.value)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ lifted.paths sheet) :
    ∃ packet ∈ family.cycles, edge ∈ packet.2.edges := by
  obtain ⟨component, retained, included⟩ := family.decomposition.component_contains sheet
  let packet : (base : Fin degree.value) × lifted.Cycle base :=
    ⟨component.1, Cycle.ofOrbit lifted component.2⟩
  refine ⟨packet, ?_, ?_⟩
  · rewrite [family.cycles_eq]
    exact Map.mem_map_of_mem retained
  · apply packet.2.contains_path sheet ?_ edge member
    change sheet ∈ (Cycle.ofOrbit lifted component.2).orbit.labels
    rewrite [Cycle.ofOrbit_orbit]
    exact included

/-- Exact coverage of every original bounded hole occurrence and source label by the stored closed return words. -/
@[expose] def Covers (family : lifted.Cycles) : Prop :=
  ∀ (index : Fin boundary.keys.length) (sheet : Fin degree.value),
    ∃ packet ∈ family.cycles, identified.occurrenceEdge (boundary.occurrence index) sheet ∈ packet.2.edges

/-- The internally constructed closed-word family covers every original hole occurrence at every source sheet. -/
theorem covers (family : lifted.Cycles) : family.Covers := by
  intro index sheet
  obtain ⟨start, member⟩ := lifted.contains index sheet
  exact family.contains_path start _ member

end Cycles

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
