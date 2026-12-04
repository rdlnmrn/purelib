module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Seam
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Incidence.Completeness
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Search
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Preparation

/-! # Exact projected vertex positions and original target support names -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence LinkOrder Manifold)
open AffineCut (Coordinates)

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}

namespace TargetImages

/-- One step in the checked original vertex link preserves the retained projected corner image. -/
private theorem crossing_image_eq (joined : ∀ pair, images.SeamMatches pair)
    {first last : Corner stage.owner} (crossing : Incidence.Crossing stage.incidence first last) :
    images.corner first = images.corner last := by
  have firstRead : stage.incidence.corner (.interior crossing.cell crossing.reversed) = first :=
    crossing.source_eq
  have lastRead : (stage.incidence.corner (.interior crossing.cell (!crossing.reversed))).next = last :=
    crossing.target_eq
  have coordinate (axis : Fin 3) :
      images.coordinates first axis = images.coordinates last axis := by
    let read (corner : Corner stage.owner) := images.coordinates corner axis
    have initial := congrArg read firstRead
    have terminal := congrArg read lastRead
    have link := joined crossing.cell
    unfold SeamMatches at link
    cases orient : crossing.reversed
    · rw [orient] at initial terminal
      exact initial.symm.trans ((link.1 axis).trans terminal)
    · rw [orient] at initial terminal
      exact initial.symm.trans ((link.2 axis).symm.trans terminal)
  exact Vector3.ext (coordinate 0) (coordinate 1) (coordinate 2)

/-- Every original occurrence in a retained vertex path reads the same projected image as its start. -/
private theorem path_image_eq (joined : ∀ pair, images.SeamMatches pair)
    {first last : Corner stage.owner} (path : Incidence.Path stage.incidence first last)
    (corner : Corner stage.owner) (present : corner ∈ first :: path.targets) :
    images.corner first = images.corner corner := by
  induction path with
  | nil start =>
    have equal := Purelib.Data.List.Membership.mem_singleton.mp present
    exact congrArg images.corner equal.symm
  | cons crossing rest inductionHypothesis =>
    rcases Purelib.Data.List.Membership.mem_cons.mp present with atStart | inRest
    · exact congrArg images.corner atStart.symm
    · exact (crossing_image_eq joined crossing).trans (inductionHypothesis inRest)

set_option genInjectivity false in
/-- Projected positions indexed by the original common-stage mesh vertices.

Each stored position reads the transferred image of every original
corner occurrence naming that vertex.
-/
public structure VertexProjection (images : TargetImages stage next) where
  /-- The actual projected spatial position indexed by each original common-stage vertex. -/
  points : VectorData (Vector3 Rational) stage.vertexCount
  /-- Every original corner occurrence reads exactly the stored position for its original vertex. -/
  corner_eq : ∀ corner : Corner stage.owner, points corner.vertex = images.corner corner

/-- Materialize the original vertex projections using the checked link and actual glued transfers.

The original first corner supplies each stored position. The exhaustive
original vertex link propagates equality to every occurrence using the
retained shared-edge endpoint equations.
-/
public def projectVertices (images : TargetImages stage next)
    {orders : VectorData (LinkOrder stage.owner) stage.vertexCount}
    (source : Manifold stage.gluing orders) (joined : ∀ pair, images.SeamMatches pair) :
    VertexProjection images := by
  let read (vertex : Fin stage.vertexCount) := images.corner (source.links vertex).first
  refine ⟨vectorOfFn read, fun corner => ?_⟩
  let link := source.links corner.vertex
  have present := link.covered corner.code
  unfold LinkOrder.Covered at present
  rw [Corner.ofCode_code] at present
  have inPath : corner ∈ link.first :: link.path.targets := by
    rw [link.path_targets, ← link.corners_eq_first_cons_tail]
    exact present rfl
  rw [vectorOfFn_apply]
  exact path_image_eq joined link.path corner inPath

namespace VertexProjection

set_option genInjectivity false in
/-- The original exact position scan proves distinct vertex images or identifies a collision. -/
public inductive Outcome (projected : VertexProjection images) where
  /-- Two different original common-stage vertices have the same projected spatial position. -/
  | collision (first last : Fin stage.vertexCount) (different : first ≠ last)
      (same : projected.points first = projected.points last)
  /-- The cached images distinguish all original common-stage vertex names. -/
  | injective (distinct : Function.Injective projected.points)

/-- Retain an original vertex and its once-read stored projected position. -/
private abbrev Entry (projected : VertexProjection images) :=
  {entry : Fin stage.vertexCount × Vector3 Rational // entry.2 = projected.points entry.1}

/-- Compare two original vertex names through their exact spatial images. -/
private abbrev Separates {projected : VertexProjection images} (first last : Entry projected) : Prop :=
  first.val.2 = last.val.2 → first.val.1 = last.val.1

set_option genInjectivity false in
/-- A checked tail is pairwise separated or supplies the exact original collision. -/
private inductive Scan (projected : VertexProjection images) (entries : List (Entry projected)) where
  /-- Two cached entries retain different original names despite equal positions. -/
  | collision (first last : Entry projected) (different : first.val.1 ≠ last.val.1)
      (same : first.val.2 = last.val.2)
  /-- Every earlier actual entry distinguishes every later one. -/
  | separated (all : entries.Pairwise Separates)

/-- Compare one materialized position list without transversals, coordinate reconstruction, or indexed replay. -/
private def scan (projected : VertexProjection images) :
    (entries : List (Entry projected)) → Scan projected entries
  | [] => .separated .nil
  | first :: tail => by
    let collides (other : Entry projected) : Bool :=
      decide (first.val.1 ≠ other.val.1 ∧ first.val.2 = other.val.2)
    match found : tail.find? collides with
    | some other =>
      have tag : collides other = true := Purelib.Data.List.Search.find?_eq_some_accepts_certificate found
      have bad : first.val.1 ≠ other.val.1 ∧ first.val.2 = other.val.2 := of_decide_eq_true tag
      exact .collision first other bad.1 bad.2
    | none =>
      match scan projected tail with
      | .collision first other different same => exact .collision first other different same
      | .separated verified =>
        refine .separated (List.Pairwise.cons (fun other included same => ?_) verified)
        have no := Purelib.Data.List.Search.find?_eq_none.mp found other included
        by_cases equal : first.val.1 = other.val.1
        · exact equal
        · exact (of_decide_eq_false no ⟨equal, same⟩).elim

/-- Check that the actual stored positions identify the original common-stage vertex names.

An unsuccessful check reports the two bounded original source vertices
and their exact common image. The check materializes each position in
one comparison list before scanning it and reuses those saved values.
-/
public def inspect (projected : VertexProjection images) : Outcome projected := by
  let read (vertex : Fin stage.vertexCount) : Entry projected := ⟨(vertex, projected.points vertex), rfl⟩
  let entries := List.ofFn read
  match scan projected entries with
  | .collision first last different same =>
    exact .collision first.val.1 last.val.1 different (first.property.symm.trans (same.trans last.property))
  | .separated all =>
    have length : entries.length = stage.vertexCount := Purelib.Data.List.OfFn.Basic.length_ofFn
    have before (first last : Fin stage.vertexCount) (ordered : first.val < last.val)
        (same : projected.points first = projected.points last) : first = last := by
      let a : Fin entries.length := Fin.cast length.symm first
      let b : Fin entries.length := Fin.cast length.symm last
      have separates := Purelib.Data.List.Pairwise.pairwise_get_of_val_lt all a b ordered
      have firstRead : entries.get a = read first :=
        Purelib.Data.List.OfFn.Basic.getElem_ofFn read first a.isLt
      have lastRead : entries.get b = read last :=
        Purelib.Data.List.OfFn.Basic.getElem_ofFn read last b.isLt
      rw [firstRead, lastRead] at separates
      exact separates same
    refine .injective (fun first last same => ?_)
    rcases Nat.lt_trichotomy first.val last.val with earlier | equal | later
    · exact before first last earlier same
    · exact Fin.ext equal
    · exact (before last first later same.symm).symm

end VertexProjection

end TargetImages

namespace TargetBank

open TargetImages (VertexProjection)

variable {bank : TargetBank images} {nextProposal : MeshProposal next.flat.source}

/-- The stored rows express an arbitrary convex point of one projected child in its assigned right face. -/
public def pointRow (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (child : Fin stage.faceCount) {point : Vector3 Rational}
    (row : Coordinates ((images.get child).corner) point) :
    Coordinates (rightFaceCorners next (bank.cornerFace (⟨child, 0⟩ : Corner stage.owner))) point :=
  Coordinates.compose (fun slot => bank.cornerRow ready (Corner.mk child slot)) row

/-- Across distinct original right faces, equal projected child points have exactly the same original support.

The rows of both original children are composed in their retained
right-face charts. The resulting relation uses the actual indexed
target vertex or the genuine oriented target mate and its clock.
-/
public theorem pointRows_compatible_iff {firstPoint lastPoint : Vector3 Rational}
    (bank : TargetBank images) (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal)
    (first last : Fin stage.faceCount)
    (different : bank.cornerFace ⟨first, 0⟩ ≠ bank.cornerFace ⟨last, 0⟩)
    (firstRow : Coordinates ((images.get first).corner) firstPoint)
    (lastRow : Coordinates ((images.get last).corner) lastPoint) :
    let firstSupport := FaceSupport.ofRow (bank.pointRow ready first firstRow)
    let lastSupport := FaceSupport.ofRow (bank.pointRow ready last lastRow)
    FaceSupport.Compatible rightMesh (bank.cornerFace ⟨first, 0⟩) (bank.cornerFace ⟨last, 0⟩)
      firstSupport lastSupport ↔ firstPoint = lastPoint :=
  FaceSupport.compatible_iff_point_eq rightMesh different (bank.pointRow ready first firstRow)
    (bank.pointRow ready last lastRow) _ _

/-- Across distinct original right faces, original support identity is equality of the stored source vertex images. -/
public theorem cornerSupports_compatible_iff
    (bank : TargetBank images) (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal)
    (projected : VertexProjection images) (first last : Corner stage.owner)
    (different : bank.cornerFace first ≠ bank.cornerFace last) :
    FaceSupport.Compatible rightMesh (bank.cornerFace first) (bank.cornerFace last)
      (FaceSupport.ofRow (bank.cornerRow ready first)) (FaceSupport.ofRow (bank.cornerRow ready last)) ↔
      projected.points first.vertex = projected.points last.vertex := by
  constructor
  · intro belongs
    have positions := (FaceSupport.compatible_iff_point_eq rightMesh different
      (bank.cornerRow ready first) (bank.cornerRow ready last) _ _).mp belongs
    exact (projected.corner_eq first).trans (positions.trans (projected.corner_eq last).symm)
  · intro same
    apply (FaceSupport.compatible_iff_point_eq rightMesh different
      (bank.cornerRow ready first) (bank.cornerRow ready last) _ _).mpr
    exact (projected.corner_eq first).symm.trans (same.trans (projected.corner_eq last))

/-- An injective retained projection gives global source-name coherence across distinct original right faces. -/
public theorem cornerNames_compatible_iff
    (bank : TargetBank images) (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal)
    (projected : VertexProjection images) (injective : Function.Injective projected.points)
    (first last : Corner stage.owner) (different : bank.cornerFace first ≠ bank.cornerFace last) :
    FaceSupport.Compatible rightMesh (bank.cornerFace first) (bank.cornerFace last)
      (FaceSupport.ofRow (bank.cornerRow ready first)) (FaceSupport.ofRow (bank.cornerRow ready last)) ↔
      first.vertex = last.vertex :=
  (bank.cornerSupports_compatible_iff ready rightMesh projected first last different).trans
    ⟨fun same => injective same, congrArg projected.points⟩

end TargetBank
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
