module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
import Purelib.Data.Fin
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Tactic.Ring

/-! # Original edge sampling at the vertices of a checked implicit mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (Bijection divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetrahedronFiber
open Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection (Inspection MixedAttempt)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- Pointwise identical barycentric weights give identical positions in the same original vertices. -/
private theorem barycentric_position {first last : Barycentric}
    (same : ∀ index, first.weight index = last.weight index) (positions : Fin 4 → Vector3 Rational) :
    first.position positions = last.position positions := by
  have coordinate (project : Vector3 Rational → Rational) :
      first.affine (fun index => project (positions index)) =
        last.affine (fun index => project (positions index)) :=
    sumFin_congr (fun index => congrArg (fun weight : Rational => weight * project (positions index)) (same index))
  exact Vector3.ext (coordinate Vector3.t) (coordinate Vector3.r) (coordinate Vector3.s)

/-- At a mesh vertex the original normalized fiber runs between its exact directed ambient key endpoints.

The original face occurrence supplies two local tetrahedral vertices
with the same directed key. The two original barycentric descriptions
have the same position, so its weights and recovered fiber agree.
-/
public theorem meshVertex_fiber_positions (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    let lifted := (prepared.liftMeshVertex mesh vertex).2.val
    let child := input.partition.leaves.get (divNat lifted.cell)
    let native := child.tetrahedronVertices (modNat lifted.cell)
    let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
    let key := proposal.keys vertex
    let positions := prepared.ambient.proposal.positions
    fiber.first.position native = positions key.val.start ∧ fiber.last.position native = positions key.val.finish := by
  let entry := prepared.liftMeshVertex mesh vertex
  let lifted := entry.2.val
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := child.tetrahedronVertices (modNat lifted.cell)
  let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
  let key := proposal.keys vertex
  let positions := prepared.ambient.proposal.positions
  let ambient := prepared.ambient.proposal.corner lifted.cell
  let read := prepared.samples.values.get
  have corner_eq : entry.1 = (mesh.locateKey vertex).val := prepared.liftMeshVertex_corner mesh vertex
  have cell_eq : lifted.cell = (prepared.flat.locate entry.1.face).1 :=
    (prepared.liftMeshVertex_cell mesh vertex).trans
      (congrArg (fun corner => (prepared.flat.locate corner.face).1) corner_eq.symm)
  have key_eq : key = prepared.flat.source entry.1.face entry.1.position :=
    MeshProposal.sameKey_eq entry.2.property
  obtain ⟨first, last, starts, finishes⟩ := prepared.sourceKey_endpoints entry.1.face entry.1.position
  change (prepared.flat.source entry.1.face entry.1.position).val.start = _ at starts
  change (prepared.flat.source entry.1.face entry.1.position).val.finish = _ at finishes
  rw [← key_eq, ← cell_eq] at starts finishes
  change key.val.start = ambient first at starts
  change key.val.finish = ambient last at finishes
  have negative : read (ambient first) < 0 := by
    rw [← starts]
    exact key.property.1
  have positive : 0 < read (ambient last) := by
    rw [← finishes]
    exact key.property.2
  have packed := mkDivMod_divNat_modNat lifted.cell
  have value (index : Fin 4) : lifted.readings.value index = read (ambient index) := by
    let old := prepared.inspection.readings (divNat lifted.cell) (modNat lifted.cell)
    exact (congrArg (fun readings => readings.value index) old).trans
      ((prepared.samples.readings_value (divNat lifted.cell) (modNat lifted.cell) index).trans
        (congrArg (fun cell => read (prepared.ambient.proposal.corner cell index)) packed))
  have firstLabel : lifted.readings.label first = false := by
    cases label : lifted.readings.label first with
    | false => rfl
    | true => exact (negative.2 ((lifted.readings.positive first label).le.trans_eq (value first))).elim
  have lastLabel : lifted.readings.label last = true := by
    cases label : lifted.readings.label last with
    | true => rfl
    | false =>
      have original : 0 < lifted.readings.value last := (value last).symm ▸ positive
      exact ((lifted.readings.negative last label original.ne').2 original.le).elim
  let edge := TetrahedronFiber.ofEdge first last firstLabel lastLabel
  let onEdge := edge.atTime key.clock key.clock_inside.1.le key.clock_inside.2.le
  let atZero := TetrahedronFiber.affineEdgePoint first last firstLabel lastLabel
    (fun index => read (ambient index)) negative positive
  have originalVertices : vertices input.partition lifted.cell = native :=
    (congrArg (vertices input.partition) packed).symm.trans
      (vertices_mkDivMod input.partition (divNat lifted.cell) (modNat lifted.cell))
  have nativeVertex (index : Fin 4) : positions (ambient index) = native index :=
    (prepared.ambient.vertex_eq lifted.cell index).trans (congrFun originalVertices index)
  have indices := EdgeRoot.ofTetrahedron_endpoints ambient first last negative positive
  have newKey : EdgeRoot.ofTetrahedron ambient first last negative positive = key :=
    MeshProposal.sameKey_eq ⟨indices.1.trans starts.symm, indices.2.trans finishes.symm⟩
  have exactZero : atZero.position native = key.position positions := by
    have corner :=
      EdgeRoot.position_ofTetrahedron ambient positions first last firstLabel lastLabel negative positive
    rw [newKey] at corner
    have coordinate (project : Vector3 Rational → Rational) :=
      sumFin_congr (fun i => congrArg (fun v => atZero.weight i * project v) (nativeVertex i).symm)
    exact (Vector3.ext (coordinate Vector3.t) (coordinate Vector3.r) (coordinate Vector3.s)).trans corner
  have linear : prepared.linearPosition entry.1.face (edgeWeights entry.1.position 0) = key.position positions := by
    rw [linearPosition_edge, ← key_eq]
    apply Vector3.ext <;> change (1 - 0) * _ + (0 : Rational) * _ = _ <;> ring1
  have coincides : lifted.point.position native = atZero.position native :=
    lifted.linearPosition_eq.trans (linear.trans exactZero.symm)
  have proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat lifted.cell).isLt)
  let time := -(read (ambient first)) / (read (ambient last) - read (ambient first))
  have clock : time = key.clock :=
    (EdgeRoot.clock_ofTetrahedron ambient first last negative positive).symm.trans (congrArg EdgeRoot.clock newKey)
  have weights (index : Fin 4) : lifted.point.weight index = onEdge.weight index := by
    refine (child.tetrahedron_weight_unique_of_position_eq proper (modNat lifted.cell) coincides index).trans ?_
    have firstRead := TetrahedronFiber.affineEdgePoint_weight first last firstLabel lastLabel
      (fun index => read (ambient index)) negative positive index
    change atZero.weight index =
      (if index = first then 1 - time else 0) + (if index = last then time else 0) at firstRead
    rw [clock] at firstRead
    exact firstRead.trans (TetrahedronFiber.ofEdge_atTime_weight first last firstLabel lastLabel key.clock
      key.clock_inside.1.le key.clock_inside.2.le index).symm
  have mixed := edge.atTime_mixed key.clock_inside.1 key.clock_inside.2
  have agrees := Barycentric.fiber_position_agrees (Bijection.identity 4)
    (fun index => (weights index).trans (congrArg onEdge.weight (Bijection.identity_forward 4 index).symm))
    (fun index _ => congrArg lifted.readings.label (Bijection.identity_forward 4 index).symm)
    lifted.mixed mixed native native
    (fun index _ => congrArg native (Bijection.identity_forward 4 index).symm)
  have recovery (index : Fin 4) :=
    edge.atTime_fiber_weight key.clock_inside.1 key.clock_inside.2 index
  have endpoints := TetrahedronFiber.ofEdge_position first last firstLabel lastLabel native
  exact ⟨agrees.1.trans ((barycentric_position (fun index => (recovery index).1) native).trans
      (endpoints.1.trans ((nativeVertex first).symm.trans (congrArg positions starts.symm)))),
    agrees.2.trans ((barycentric_position (fun index => (recovery index).2) native).trans
      (endpoints.2.trans ((nativeVertex last).symm.trans (congrArg positions finishes.symm))))⟩

/-- A mixed inspection uses its own depth, while an excluded row has no crossing to refine. -/
private def inspectionDepth {child : Box} {index : Fin 6} : Inspection equation child index → Nat
  | .mixed _ attempt => attempt.interiorDepth
  | _ => 0

/-- Read the depth from the original stored row selected by the same checked vertex incidence. -/
private def vertexDepth (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) : Nat :=
  let cell := (prepared.flat.locate face).1
  inspectionDepth ((prepared.sections.get (divNat cell)).get (modNat cell))

/-- The selected vertex reads the original mixed inspection and its unchanged interior-depth rule. -/
private theorem vertexDepth_eq (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    prepared.vertexDepth (mesh.locateKey vertex).val.face =
      (prepared.liftMeshVertex mesh vertex).2.val.interiorDepth := by
  let lifted := (prepared.liftMeshVertex mesh vertex).2.val
  have cell := prepared.liftMeshVertex_cell mesh vertex
  have selected := congrArg
    (fun index => inspectionDepth ((prepared.sections.get (divNat index)).get (modNat index))) cell
  have stored := congrArg inspectionDepth lifted.retained.original
  exact selected.symm.trans (stored.trans lifted.interiorDepth_eq_attempt.symm)

/-- Read the affine clock of the two retained original ambient endpoints. -/
private def edgePosition (first last : Vector3 Rational) (time : Rational) : Vector3 Rational :=
  Vector3.add (Vector3.scale (1 - time) first) (Vector3.scale time last)

/-- The original zero clock reads its negative endpoint. -/
private theorem edgePosition_zero (first last : Vector3 Rational) : edgePosition first last 0 = first := by
  apply Vector3.ext <;> change (1 - 0) * _ + (0 : Rational) * _ = _ <;> ring1

/-- The original terminal clock reads its positive endpoint. -/
private theorem edgePosition_one (first last : Vector3 Rational) : edgePosition first last 1 = last := by
  apply Vector3.ext <;> change (1 - 1) * _ + (1 : Rational) * _ = _ <;> ring1

/-- The edge bracket uses the original negative and positive values already in the ambient sample bank. -/
private def edgeBracket (prepared : Prepared input equation) (key : EdgeRoot prepared.samples.values.get) :
    let points := prepared.ambient.proposal.positions
    Bracket (fun time => spatialEval equation (edgePosition (points key.val.start) (points key.val.finish) time)) 0 :=
  let points := prepared.ambient.proposal.positions
  let first := points key.val.start
  let last := points key.val.finish
  Bracket.ofValues ⟨0, 1, by decide +kernel⟩
    (prepared.samples.values.get key.val.start) (prepared.samples.values.get key.val.finish)
    ((prepared.samples.value_eq key.val.start).trans
      (congrArg (spatialEval equation) (edgePosition_zero first last).symm))
    ((prepared.samples.value_eq key.val.finish).trans
      (congrArg (spatialEval equation) (edgePosition_one first last).symm))
    key.property.1.le key.property.2.le

/-- Refine using the same two already selected positions at every midpoint. -/
private def edgeSample (equation : Sparse Rational 3) (first last : Vector3 Rational)
    (initial : Bracket (fun time => spatialEval equation (edgePosition first last time)) 0)
    (depth : Nat) : Vector3 Rational :=
  let saved := Bracket.latest (initial.refine depth)
  edgePosition first last saved.interval.lower

/-- Sample a checked mesh vertex using the original cached edge values and the original interior depth.

The midpoint evaluates the original sparse equation directly on the
same oriented ambient segment. The method retains both cached endpoint
values and uses the ordinary signed bisection without a dense restriction.
-/
public def sampleMeshVertex (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (extra : Nat) (vertex : Fin proposal.vertexCount) : Vector3 Rational :=
  let corner := (mesh.locateKey vertex).val
  let key := prepared.flat.source corner.face corner.position
  let points := prepared.ambient.proposal.positions
  let depth := prepared.vertexDepth corner.face + extra
  edgeSample equation (points key.val.start) (points key.val.finish) (prepared.edgeBracket key) depth

/-- Cached edge sampling agrees with the original lifted sample for every extra clock depth.

The same inspection selects the interior depth. Both initial brackets
have the same unit clock and evaluate the same original polynomial at
each clock, so all chosen halves and their lower samples coincide.
-/
public theorem sampleMeshVertex_eq (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (extra : Nat) (vertex : Fin proposal.vertexCount) :
    let lifted := (prepared.liftMeshVertex mesh vertex).2.val
    prepared.sampleMeshVertex mesh extra vertex = lifted.sample (lifted.interiorDepth + extra) := by
  let lifted := (prepared.liftMeshVertex mesh vertex).2.val
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := child.tetrahedronVertices (modNat lifted.cell)
  let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
  let key := proposal.keys vertex
  let points := prepared.ambient.proposal.positions
  let depth := lifted.interiorDepth + extra
  let cached := prepared.edgeBracket key
  let original := lifted.crossing
  have sameInterval : cached.interval = original.interval := by
    have starts : original.interval.lower = 0 := Basic.le_antisymm _ _
      ((lifted.crossing_interval 0).mpr ⟨le_rfl, by decide +kernel⟩).1
      ((lifted.crossing_interval original.interval.lower).mp ⟨le_rfl, original.interval.valid⟩).1
    have stops : original.interval.upper = 1 := Basic.le_antisymm _ _
      ((lifted.crossing_interval original.interval.upper).mp ⟨original.interval.valid, le_rfl⟩).2
      ((lifted.crossing_interval 1).mpr ⟨by decide +kernel, le_rfl⟩).2
    apply TetrahedronFiber.bounds_eq
    · change 0 = original.interval.lower
      exact starts.symm
    · change 1 = original.interval.upper
      exact stops.symm
  have endpoints := prepared.meshVertex_fiber_positions mesh vertex
  have evaluation (time : Rational) :
      spatialEval equation (edgePosition (points key.val.start) (points key.val.finish) time) =
        fiber.restrict native (spatialEval equation) time := by
    rw [fiber.restrict_eq_affine, endpoints.1, endpoints.2]
    rfl
  have refined := TetrahedronFiber.refine_agrees cached original sameInterval evaluation depth
  have key_eq := (MeshProposal.sameKey_eq (mesh.locateKey vertex).property).symm
  dsimp only [sampleMeshVertex, edgeSample]
  rw [prepared.vertexDepth_eq mesh vertex, key_eq]
  change edgePosition (points key.val.start) (points key.val.finish)
    (Bracket.latest (cached.refine depth)).interval.lower = lifted.sample depth
  rw [refined, lifted.sample_position, endpoints.1, endpoints.2]
  rfl

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
