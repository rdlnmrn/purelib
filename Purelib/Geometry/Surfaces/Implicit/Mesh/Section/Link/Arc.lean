module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Link
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Edge.SectorArcs
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Intersection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.FilterMap

/-! # Actual original section arcs along the checked edge-root link -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.List.OfFn.Basic (ofFn_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space
open Box.Partition.Tetrahedra (Index PortOccurrence vertices exists_unshared)
open Box.Partition.Tetrahedra.PortOccurrence (Arc)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron.CommonFace (PortMatch)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {proposal : MeshProposal prepared.flat.source}

namespace SectionInput.Prepared

/-- The stored values of the four actual original ambient vertices of the packed tetrahedron. -/
public abbrev sectionVertexValues (prepared : Prepared input equation) (cell : Index input.partition)
    (slot : Fin 4) : Rational :=
  prepared.samples.values.get (prepared.ambient.proposal.corner cell slot)

/-- The sign labels use the exact original samples retained by this preparation. -/
public abbrev sectionVertexLabels (prepared : Prepared input equation) (cell : Index input.partition)
    (slot : Fin 4) : Bool :=
  decide (0 < prepared.sectionVertexValues cell slot)

end SectionInput.Prepared

namespace SectionMesh.RootSide

variable {mesh : SectionMesh proposal} {vertex : Fin proposal.vertexCount}

/-- Keep the exact packed tetrahedron of the original rooted face occurrence. -/
public def cell (saved : RootSide mesh vertex) : Index input.partition :=
  (prepared.flat.locate saved.root.face).1

/-- Read an actual original corner of the rooted face in its four original tetrahedral coordinates. -/
public def point (saved : RootSide mesh vertex) (slot : Fin 3) : Barycentric :=
  let located := prepared.flat.locate saved.root.face
  (prepared.inventories.get located.1).originalCorner located.2.val slot

/-- Keep the exact original cell, root coordinates and directed side of this edge-root port. -/
public def port (saved : RootSide mesh vertex) : PortOccurrence input.partition :=
  ⟨saved.cell, ⟨saved.point saved.root.position, saved.exit⟩⟩

/-- The original coordinates of an emitted corner lie on the same retained affine section. -/
public theorem point_zero (saved : RootSide mesh vertex) (slot : Fin 3) :
    (saved.point slot).affine (prepared.sectionVertexValues saved.cell) = 0 :=
  let located := prepared.flat.locate saved.root.face
  (prepared.inventories.get located.1).originalCorner_zero located.2.val slot

/-- The actual original section corner has the exact physical edge-key position. -/
public theorem point_position (saved : RootSide mesh vertex) (slot : Fin 3) :
    (saved.point slot).position (vertices input.partition saved.cell) =
      (prepared.flat.source saved.root.face slot).position prepared.ambient.proposal.positions := by
  let located := prepared.flat.locate saved.root.face
  let bank := prepared.inventories.get located.1
  let point := bank.originalCorner located.2.val slot
  let ambient := prepared.ambient.proposal
  have read (coordinate : Vector3 Rational → Rational) :
      point.affine (fun index => coordinate (vertices input.partition located.1 index)) =
      point.affine (fun index => coordinate (ambient.positions (ambient.corner located.1 index))) := by
    apply sumFin_congr
    intro index
    exact congrArg (fun position => point.weight index * coordinate position)
      (prepared.ambient.vertex_eq located.1 index).symm
  have spatial : point.position (vertices input.partition located.1) =
      point.position (fun index => ambient.positions (ambient.corner located.1 index)) :=
    Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)
  exact spatial.trans ((bank.originalCorner_position located.2.val slot).trans
    (congrArg (fun key => key.position ambient.positions) (congrFun located.2.property.1 slot)).symm)

/-- All original sides named by one retained root have the same exact physical affine port. -/
public theorem root_position_eq (first last : RootSide mesh vertex) :
    (first.point first.root.position).position (vertices input.partition first.cell) =
      (last.point last.root.position).position (vertices input.partition last.cell) := by
  rw [first.point_position, last.point_position, first.root_key, last.root_key]

/-- A retained corner label also determines the exact signed key of its other original endpoint. -/
public theorem inward_position (saved : RootSide mesh vertex) :
    (saved.point saved.inward.position).position (vertices input.partition saved.cell) =
      (proposal.keys saved.inward.vertex).position prepared.ambient.proposal.positions := by
  refine (saved.point_position saved.inward.position).trans ?_
  rw [← saved.inward_face]
  exact (mesh.corner_position prepared.ambient.proposal.positions saved.inward).symm

/-- The two actual reversed side incidences read the same original inward vertex. -/
public theorem mate_inward_vertex (saved : RootSide mesh vertex) :
    saved.mate.val.inward.vertex = saved.inward.vertex := by
  let other := saved.mate.val
  have matched := mesh.manifold.incidence.mate_edge saved.edge other.edge saved.mate.property.1
  have flip := saved.mate.property.2
  have first := saved.edge_inward
  have last := other.edge_inward
  change other.exit = !saved.exit at flip
  change other.inward.vertex = saved.inward.vertex
  cases exits : saved.exit
  · rw [exits] at flip
    change other.exit = true at flip
    rw [exits] at first
    rw [flip] at last
    change saved.edge.next = saved.inward at first
    change other.edge = other.inward at last
    exact (congrArg Corner.vertex last.symm).trans
      ((congrArg Stokes.OrientedEdge.start matched).trans (congrArg Corner.vertex first))
  · rw [exits] at flip
    change other.exit = false at flip
    rw [exits] at first
    rw [flip] at last
    change saved.edge = saved.inward at first
    change other.edge.next = other.inward at last
    exact (congrArg Corner.vertex last.symm).trans
      ((congrArg Stokes.OrientedEdge.finish matched).trans (congrArg Corner.vertex first))

/-- Original mated sides also have the same physical point at the non-root end. -/
public theorem mate_inward_position (saved : RootSide mesh vertex) :
    (saved.point saved.inward.position).position (vertices input.partition saved.cell) =
      (saved.mate.val.point saved.mate.val.inward.position).position (vertices input.partition saved.mate.val.cell) :=
  (saved.inward_position).trans
    ((congrArg (fun key => (proposal.keys key).position prepared.ambient.proposal.positions)
      saved.mate_inward_vertex.symm).trans saved.mate.val.inward_position.symm)

/-- Two equal physical original points have the exact shared weights and checked sign order of their owners. -/
private theorem portMatch_of_position (prepared : SectionInput.Prepared input equation)
    (first last : Index input.partition) (left right : Barycentric)
    (same : left.position (vertices input.partition first) = right.position (vertices input.partition last)) :
    PortMatch (prepared.checkedFaces first last) left right
      (prepared.sectionVertexLabels first) (prepared.sectionVertexLabels last) := by
  let intersection := prepared.checkedFaces first last
  refine ⟨fun slot outside => intersection.firstWeight_eq_zero same slot outside,
    prepared.commonAmbientWeights first last same, ?_⟩
  intro slot active
  let other := intersection.order.forward slot
  have vertex := intersection.active_vertex_eq same slot active
  have original := (prepared.ambient.vertex_eq first slot).trans
    (vertex.trans (prepared.ambient.vertex_eq last other).symm)
  have values := (prepared.samples.value_eq (prepared.ambient.proposal.corner first slot)).trans
    ((congrArg (spatialEval equation) original).trans
    (prepared.samples.value_eq (prepared.ambient.proposal.corner last other)).symm)
  change decide (0 < prepared.sectionVertexValues first slot) = decide (0 < prepared.sectionVertexValues last other)
  exact congrArg (fun value : Rational => decide (0 < value)) values

/-- All actual link occurrences of a retained root have the exact shared port and original sign labels. -/
public theorem root_match (first last : RootSide mesh vertex) :
    PortMatch (prepared.checkedFaces first.cell last.cell) (first.point first.root.position)
      (last.point last.root.position) (prepared.sectionVertexLabels first.cell)
      (prepared.sectionVertexLabels last.cell) :=
  portMatch_of_position prepared first.cell last.cell _ _ (first.root_position_eq last)

/-- A mate uses the same original opposite endpoint with shared weights and original sign labels. -/
public theorem mate_inward_match (saved : RootSide mesh vertex) :
    PortMatch (prepared.checkedFaces saved.cell saved.mate.val.cell) (saved.point saved.inward.position)
      (saved.mate.val.point saved.mate.val.inward.position) (prepared.sectionVertexLabels saved.cell)
      (prepared.sectionVertexLabels saved.mate.val.cell) :=
  portMatch_of_position prepared saved.cell saved.mate.val.cell _ _ saved.mate_inward_position

/-- The two actual original endpoints are different mesh vertices. -/
private theorem ends_distinct (saved : RootSide mesh vertex) : saved.root.vertex ≠ saved.inward.vertex := by
  have different := Corner.edge_nonloop mesh.manifold.incidence.distinctFaces saved.edge
  have start := saved.edge_root
  have finish := saved.edge_inward
  cases side : saved.exit
  · rw [side] at start finish
    change saved.edge = saved.root at start
    change saved.edge.next = saved.inward at finish
    exact fun equal => different ((congrArg Corner.vertex start).trans
      (equal.trans (congrArg Corner.vertex finish).symm))
  · rw [side] at start finish
    change saved.edge.next = saved.root at start
    change saved.edge = saved.inward at finish
    exact fun equal => different ((congrArg Corner.vertex finish).trans
      (equal.symm.trans (congrArg Corner.vertex start).symm))

/-- The stored original corner has both positive weights at its exact signed source key indices. -/
private theorem point_support (saved : RootSide mesh vertex) (slot : Fin 3) :
    let key := prepared.flat.source saved.root.face slot
    let ambient := prepared.ambient.proposal.corner saved.cell
    ∃ first last, key.val.start = ambient first ∧ key.val.finish = ambient last ∧
      0 < (saved.point slot).weight first ∧ 0 < (saved.point slot).weight last := by
  let located := prepared.flat.locate saved.root.face
  let inventory := prepared.inventories.get located.1
  let key := prepared.flat.source saved.root.face slot
  let ambient := prepared.ambient.proposal.corner saved.cell
  obtain ⟨first, last, firstKey, lastKey, firstPos, lastPos, _⟩ :=
    prepared.originalCorner_support located.1 located.2.val slot
  have read : key = inventory.keys located.2.val slot := congrFun located.2.property.1 slot
  exact ⟨first, last, (congrArg (fun edge => edge.val.start) read).trans firstKey,
    (congrArg (fun edge => edge.val.finish) read).trans lastKey, firstPos, lastPos⟩

/-- A four-slot selector with three distinct included slots and one excluded slot selects exactly three. -/
private theorem threeSelected (flags : Fin 4 → Bool) (a b c missing : Fin 4)
    (aOn : flags a = true) (bOn : flags b = true) (cOn : flags c = true) (off : flags missing = false)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (List.ofFn flags).count true = 3 := by
  have distinct (slot : Fin 4) (inside : flags slot = true) : slot ≠ missing := fun equal =>
    Bool.false_ne_true (off.symm.trans ((congrArg flags equal).symm.trans inside))
  have complete :
      ∀ slot a b c d : Fin 4, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
        slot = a ∨ slot = b ∨ slot = c ∨ slot = d := by decide +kernel
  have read (slot : Fin 4) : flags slot = decide (slot ≠ missing) := by
    rcases complete slot a b c missing ab ac bc (distinct a aOn) (distinct b bOn) (distinct c cOn)
      with first | second | third | omitted
    · rw [first]
      exact aOn.trans (decide_eq_true (distinct a aOn)).symm
    · rw [second]
      exact bOn.trans (decide_eq_true (distinct b bOn)).symm
    · rw [third]
      exact cOn.trans (decide_eq_true (distinct c cOn)).symm
    · rw [omitted]
      exact off.trans (decide_eq_false (fun different => different rfl)).symm
  rw [ofFn_congr read]
  exact (by decide +kernel : ∀ missing : Fin 4, (List.ofFn (fun slot : Fin 4 =>
    decide (slot ≠ missing))).count true = 3) missing

/-- A section-side mate in a distinct original tetrahedron shares an actual triangular facet.

Both original endpoint roots belong to that common intersection and
are distinct. The two signed ambient edges therefore select at least
three shared original vertices. Distinct tetrahedra omit a fourth one.
-/
public theorem mate_triangular (saved : RootSide mesh vertex) (different : saved.cell ≠ saved.mate.val.cell) :
    (List.ofFn (prepared.checkedFaces saved.cell saved.mate.val.cell).shared).count true = 3 := by
  let face := prepared.checkedFaces saved.cell saved.mate.val.cell
  let ambient := prepared.ambient.proposal.corner saved.cell
  let first := prepared.flat.source saved.root.face saved.root.position
  let last := prepared.flat.source saved.root.face saved.inward.position
  have differentKeys : first ≠ last := fun same =>
    saved.ends_distinct (mesh.vertex_of_equal_keys saved.root saved.inward
      ⟨(congrArg (fun key => key.val.start) same).trans
          (congrArg (fun f => (prepared.flat.source f saved.inward.position).val.start) saved.inward_face).symm,
        (congrArg (fun key => key.val.finish) same).trans
          (congrArg (fun f => (prepared.flat.source f saved.inward.position).val.finish) saved.inward_face).symm⟩)
  have opposed (negative positive : EdgeRoot prepared.samples.values.get) :
      negative.val.start ≠ positive.val.finish := fun same => negative.property.1.2
    ((congrArg prepared.samples.values.get same).symm ▸ positive.property.2.le)
  obtain ⟨a, b, starts, ends, firstA, firstB⟩ := saved.point_support saved.root.position
  obtain ⟨c, d, otherStarts, otherEnds, lastC, lastD⟩ := saved.point_support saved.inward.position
  have separated {firstSlot lastSlot : Fin 4} {negative positive : EdgeRoot prepared.samples.values.get}
      (start : negative.val.start = ambient firstSlot) (finish : positive.val.finish = ambient lastSlot) :
      firstSlot ≠ lastSlot := fun same =>
    opposed negative positive (start.trans ((congrArg ambient same).trans finish.symm))
  let root := saved.root_match saved.mate.val
  let inward := saved.mate_inward_match
  have reads (point : Barycentric) (slot : Fin 4) (positive : 0 < point.weight slot)
      (supports : ∀ slot, face.shared slot = false → point.weight slot = 0) : face.shared slot = true := by
    cases present : face.shared slot
    · exact (positive.ne' (supports slot present)).elim
    · exact rfl
  have aOn := reads _ a firstA root.support
  have bOn := reads _ b firstB root.support
  obtain ⟨missing, off⟩ := exists_unshared prepared.proper different face
  by_cases distinctStarts : a = c
  · have endsDifferent : b ≠ d := fun same => differentKeys (MeshProposal.sameKey_eq
      ⟨starts.trans ((congrArg ambient distinctStarts).trans otherStarts.symm),
        ends.trans ((congrArg ambient same).trans otherEnds.symm)⟩)
    exact threeSelected face.shared a b d missing aOn bOn (reads _ d lastD inward.support) off
      (separated starts ends) (separated starts otherEnds) endsDifferent
  · exact threeSelected face.shared a b c missing aOn bOn (reads _ c lastC inward.support) off
      (separated starts ends) distinctStarts (separated otherStarts ends).symm

set_option genInjectivity false in
/-- A shared triangular side retains the exact original tetrahedron pair and one omitted local vertex. -/
public structure FacetArc (saved : RootSide mesh vertex) where
  /-- The actual original side and its mate have different packed tetrahedral owners. -/
  distinct : saved.cell ≠ saved.mate.val.cell
  /-- Their original checked intersection has exactly three shared vertices. -/
  triangular : (List.ofFn (prepared.checkedFaces saved.cell saved.mate.val.cell).shared).count true = 3
  /-- The omitted vertex of this exact original facet. -/
  omitted : Fin 4
  /-- This is an actual excluded vertex of the checked original common face. -/
  outside : (prepared.checkedFaces saved.cell saved.mate.val.cell).shared omitted = false

/-- A vertex indicator evaluates to the selected original barycentric weight. -/
private theorem weightedIndicator (point : Barycentric) (omitted : Fin 4) :
    point.affine (fun slot => if slot = omitted then 1 else 0) = point.weight omitted := by
  change sumFin (fun slot => point.weight slot * (if slot = omitted then 1 else 0)) = _
  calc
    _ = sumFin (fun slot => if slot = omitted then point.weight slot else 0) := by
      apply sumFin_congr
      intro slot
      by_cases selected : slot = omitted
      · rw [ite_eq_left selected, ite_eq_left selected, mul_one]
      · rw [ite_eq_right selected, ite_eq_right selected, mul_zero]
    _ = _ := sumFin_ite_eq omitted point.weight

/-- Build the actual affine port arc in the original omitted-vertex seam.

Both endpoints are the stored section corners of the same original
triangle. Their weights at the omitted vertex vanish by actual mate
agreement on the checked original facet.
-/
public def FacetArc.arcOccurrence {saved : RootSide mesh vertex} (arc : saved.FacetArc) :
    Arc input.partition prepared.sectionVertexValues :=
  let endpoint := saved.point saved.root.position
  let sample := saved.point saved.inward.position
  let seam := fun slot => if slot = arc.omitted then 1 else 0
  let matched := saved.root_match saved.mate.val
  let inward := saved.mate_inward_match
  ⟨saved.port, sample, seam,
    ⟨saved.point_zero saved.root.position,
      (weightedIndicator endpoint arc.omitted).trans (matched.support arc.omitted arc.outside)⟩,
    ⟨saved.point_zero saved.inward.position,
      (weightedIndicator sample arc.omitted).trans (inward.support arc.omitted arc.outside)⟩⟩

/-- The produced arc uses the exact original directed port in the mesh link. -/
public theorem FacetArc.arcOccurrence_port {saved : RootSide mesh vertex} (arc : saved.FacetArc) :
    arc.arcOccurrence.endpoint = saved.port := (rfl)

/-- Both mated original occurrences produce the same implicit sample at opposite directed clocks. -/
public theorem mate_sample (saved : RootSide mesh vertex) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (depth : Nat) :
    let left := prepared.liftEdge saved.edge.face saved.edge.position time unit.1 unit.2
    let right := prepared.liftEdge saved.mate.val.edge.face saved.mate.val.edge.position (1 - time)
      (Arithmetic.sub_nonneg_direct unit.2) (by
        have bound := Arithmetic.sub_le_sub_left_direct unit.1 (1 : Rational)
        rw [show (1 : Rational) - 0 = 1 by decide +kernel] at bound
        exact bound)
    left.sample depth = right.sample depth :=
  prepared.liftMate_sample_eq mesh saved.edge saved.mate.val.edge saved.mate.property.1 time unit.1 unit.2 depth

set_option genInjectivity false in
/-- The actual shared-facet arc or its within-cell triangulation diagonal. -/
public inductive ArcInspection (saved : RootSide mesh vertex) where
  /-- Both original sides are in the same packed tetrahedron. -/
  | diagonal (same : saved.cell = saved.mate.val.cell)
  /-- The directed side is a checked original shared-facet arc. -/
  | facet (accepted : saved.FacetArc)

/-- Inspect the actual paired section side, reading the original tetrahedral facet once. -/
public def inspectArc (saved : RootSide mesh vertex) : saved.ArcInspection := by
  if same : saved.cell = saved.mate.val.cell then exact .diagonal same
  else
    let face := prepared.checkedFaces saved.cell saved.mate.val.cell
    match Check.check (fun slot => face.shared slot = true) with
    | .valid all =>
      exact False.elim (by
        obtain ⟨slot, outside⟩ := exists_unshared prepared.proper same face
        exact Bool.false_ne_true (outside.symm.trans (all slot)))
    | .invalid slot missing =>
      cases flag : face.shared slot
      · exact .facet ⟨same, saved.mate_triangular same, slot, flag⟩
      · exact (missing flag).elim

/-- Keep a facet arc together with the original rooted occurrence that generated it. -/
private def toFacet (saved : RootSide mesh vertex) : Option ((side : RootSide mesh vertex) × side.FacetArc) :=
  match saved.inspectArc with
  | .diagonal _ => none
  | .facet arc => some ⟨saved, arc⟩

end SectionMesh.RootSide

namespace SectionMesh

/-- Enumerate all actual shared-facet arcs through the retained original edge-root vertex.

The checked link gives both original directed occurrences. Only within-cell
triangulation diagonals are removed. Every retained arc is indexed by
its original face, cyclic position and directed incidence.
-/
public def linkArcs (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    List ((side : mesh.RootSide vertex) × side.FacetArc) :=
  (mesh.linkSides vertex).filterMap RootSide.toFacet

/-- Every admitted original facet occurrence belongs to the exact generated arc inventory. -/
public theorem linkArcs_mem {mesh : SectionMesh proposal} {vertex : Fin proposal.vertexCount}
    (saved : mesh.RootSide vertex) (arc : saved.FacetArc) (reads : saved.inspectArc = .facet arc) :
    (⟨saved, arc⟩ : (side : mesh.RootSide vertex) × side.FacetArc) ∈ mesh.linkArcs vertex := by
  apply Purelib.Data.List.FilterMap.mem_filterMap.mpr
  exact ⟨saved, mesh.linkSides_mem vertex saved, by unfold RootSide.toFacet; rw [reads]⟩

/-- Every actual rooted side whose mate changes original tetrahedron contributes its exact retained arc. -/
public theorem linkArcs_of_distinct {mesh : SectionMesh proposal} {vertex : Fin proposal.vertexCount}
    (saved : mesh.RootSide vertex) (different : saved.cell ≠ saved.mate.val.cell) :
    ∃ arc : saved.FacetArc,
      (⟨saved, arc⟩ : (side : mesh.RootSide vertex) × side.FacetArc) ∈ mesh.linkArcs vertex := by
  cases reads : saved.inspectArc with
  | diagonal same => exact (different same).elim
  | facet arc => exact ⟨arc, linkArcs_mem saved arc reads⟩

/-- Every original facet arc retains its actual reversed partner in the same generated root inventory. -/
public theorem linkArcs_mate {mesh : SectionMesh proposal} {vertex : Fin proposal.vertexCount}
    (saved : mesh.RootSide vertex) (arc : saved.FacetArc) :
    ∃ partner : saved.mate.val.FacetArc,
      (⟨saved.mate.val, partner⟩ : (side : mesh.RootSide vertex) × side.FacetArc) ∈ mesh.linkArcs vertex := by
  apply linkArcs_of_distinct
  intro same
  have returns := congrArg (fun side : mesh.RootSide vertex => side.cell) saved.mate_twice
  exact arc.distinct (returns.symm.trans same.symm)

end SectionMesh

end Purelib.Geometry.Surfaces.Implicit
