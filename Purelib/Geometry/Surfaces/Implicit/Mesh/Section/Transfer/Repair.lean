module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Incidence
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Cut
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Refinement

/-! # Retry an actual common-cut stage at a reported right-face facet -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TransferSurvey

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index Location TriangleLocation triangleBarycenter trianglePoint)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (AffineCoordinates Coordinates CoordinateInspection OnSide Stage faceCorners trianglePosition)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {shared : CommonRefinement input.partition nextInput.partition}
  {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {next : Prepared nextInput equation} {survey : Survey shared stage}
  {located : ∀ child, (survey.get child).Located} {direction : Fin stage.faceCount → Fin 3 → Rational}
  {checked : TransferSurvey next survey located direction}

set_option genInjectivity false in
/-- An actual failed signed right-face row of a successful source child transfer. -/
public structure RightFacetFailure (checked : TransferSurvey next survey located direction) where
  /-- The source child whose successful whole transfer was checked in a right face. -/
  child : Fin stage.faceCount
  /-- The original retained transfer succeeded for this same child. -/
  transferred : checked.Transferred child
  /-- The original right face and retained barycenter selected for the same transfer. -/
  face : TargetFace next (checked.transferAt child transferred).targetImage
  /-- The exact right face inspection carrying the actual failed row. -/
  inspection : face.Inspection
  /-- The reported original transferred corner and violated opposite facet. -/
  corner : Fin 3
  /-- The exact original right face facet read negatively. -/
  facet : Fin 3
  /-- The signed normalized row at the retained transferred corner. -/
  row : AffineCoordinates face.corners (TargetFace.targetCorner (checked.transferAt child transferred) corner)
  /-- The exact signed coordinate at the reported facet is negative. -/
  negative : row.val.val facet < 0
  /-- The failed corner has no convex representation in the selected original right face. -/
  rejected : Coordinates face.corners
    (TargetFace.targetCorner (checked.transferAt child transferred) corner) → False
  /-- The cached check at that original corner is the exact reported signed failure. -/
  reads : inspection.corners.get corner = .outside row facet negative rejected

namespace RightFacetFailure

/-- The exact right edge pulled back along the original admitted direction. -/
public def plane (failure : RightFacetFailure checked) : Plane3 Rational :=
  failure.face.sourceCutPlane failure.facet
    (checked.transferAt_transverse failure.child failure.transferred)

/-- The plane reads the same right face, facet and transverse proof of the retained transfer. -/
public theorem plane_read (failure : RightFacetFailure checked) :
    failure.plane = failure.face.sourceCutPlane failure.facet
      (checked.transferAt_transverse failure.child failure.transferred) := (rfl)

/-- The actual current stage child straddles the reported original right facet plane. -/
public theorem straddles (failure : RightFacetFailure checked) :
    ¬ OnSide failure.plane (faceCorners stage.owner stage.point failure.child) := by
  let saved := checked.transferAt failure.child failure.transferred
  have cornersRead (corner : Fin 3) : TargetFace.sourceCorner saved corner =
      faceCorners stage.owner stage.point failure.child corner := by
    let point := faceCorners stage.owner stage.point failure.child corner
    change TargetFace.spatialVector (spatialCoordinate point) = point
    cases point
    rfl
  intro side
  apply failure.face.sourceCut_straddles failure.facet failure.corner
    (checked.transferAt_transverse failure.child failure.transferred) failure.row failure.negative
  exact side.elim (fun above => Or.inl fun corner => (cornersRead corner).symm ▸ above corner)
    (fun below => Or.inr fun corner => (cornersRead corner).symm ▸ below corner)

/-- Accepted prior sides exclude repeating the exact reported source repair plane. -/
public theorem fresh (failure : RightFacetFailure checked) : failure.plane ∉ stage.planes :=
  fun seen => failure.straddles (stage.sides failure.plane seen failure.child)

end RightFacetFailure

set_option genInjectivity false in
/-- The requested plane, its actual accepted cut, and its retained endpoint. -/
public structure CutTransition
    (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)) (plane : Plane3 Rational) where
  /-- The actual subdivision along this plane from the same retained source. -/
  step : Stage.Step stage plane
  /-- This is the actual scheduled cut of the requested plane, with its original edge requests. -/
  step_eq : step = stage.cut plane
  /-- The original cut accepted its sides and all original child coordinate rows. -/
  ready : step.inspection.Accepted
  /-- The accepted endpoint is materialized and used by all retry inspections. -/
  after : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)
  /-- The same accepted original cut constructed the retained endpoint. -/
  reads : after = step.accept ready
  /-- Each endpoint face stores its exact immediate source occurrence once. -/
  parents : DependentVector (fun _ : Fin after.faceCount => Fin stage.faceCount)
  /-- The stored parent bank reads the actual accepted incidence step. -/
  parents_eq : ∀ child, parents.get child =
    step.acceptParent ready (Fin.cast (congrArg Stage.faceCount reads) child)

namespace CutTransition

variable {plane : Plane3 Rational}

/-- The actual immediate parent of a retained endpoint child. -/
public def parent (cut : CutTransition stage plane) (child : Fin cut.after.faceCount) : Fin stage.faceCount :=
  cut.parents.get child

/-- Materialize the immediate parents of this actual accepted cut exactly once. -/
public def accept (step : Stage.Step stage plane) (step_eq : step = stage.cut plane)
    (ready : step.inspection.Accepted) : CutTransition stage plane :=
  let after := step.accept ready
  let parents := fun child : Fin after.faceCount => step.acceptParent ready child
  ⟨step, step_eq, ready, after, rfl, DependentVector.ofFn parents, DependentVector.ofFn_get parents⟩

/-- The exact direction of each child is inherited from its actual immediate source parent. -/
public def directions (cut : CutTransition stage plane) (before : Fin stage.faceCount → Fin 3 → Rational)
    (child : Fin cut.after.faceCount) : Fin 3 → Rational :=
  before (cut.parent child)

/-- The original face ancestry factors through the actual immediate source parent. -/
public theorem parent_read (cut : CutTransition stage plane) (child : Fin cut.after.faceCount) :
    cut.after.parent child = stage.parent (cut.parent child) := by
  unfold parent
  rw [cut.parents_eq child]
  rcases cut with ⟨step, _, ready, after, reads, _, _⟩
  cases reads
  exact step.accept_parent ready child

/-- Refining an edge inherits the same original direction without resubmitting it. -/
public theorem directions_read (cut : CutTransition stage plane) (before : Fin stage.faceCount → Fin 3 → Rational)
    (child : Fin cut.after.faceCount) : cut.directions before child = before (cut.parent child) := (rfl)

/-- The accepted actual plane is the only new entry in the preserved plane history. -/
public theorem planes_read (cut : CutTransition stage plane) : cut.after.planes = plane :: stage.planes :=
  (congrArg Stage.planes cut.reads).trans (cut.step.accept_planes cut.ready)

/-- Read the exact immediate convex weights already checked by the accepted Stage. -/
public def coordinate (cut : CutTransition stage plane) (child : Fin cut.after.faceCount) (slot : Fin 3) :
    Coordinates (faceCorners stage.owner stage.point (cut.parent child))
      (faceCorners cut.after.owner cut.after.point child slot) := by
  unfold parent
  rw [cut.parents_eq child]
  rcases cut with ⟨step, _, ready, after, reads, _, _⟩
  cases reads
  exact step.acceptCoordinate ready child slot

/-- The actual child coordinate is the affine combination of its immediate parent's retained corners. -/
private theorem coordinatePoint (cut : CutTransition stage plane) (child : Fin cut.after.faceCount)
    (slot axis : Fin 3) :
    trianglePoint (corners stage (cut.parent child)) (cut.coordinate child slot).val.val axis =
      corners cut.after child slot axis := by
  let row := cut.coordinate child slot
  let weights := row.val.val
  calc
    _ = spatialCoordinate (trianglePosition (faceCorners stage.owner stage.point (cut.parent child)) weights)
        axis := by
      have axes : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2 := by decide +kernel
      rcases axes axis with rfl | rfl | rfl <;> rfl
    _ = _ := congrArg (fun point => spatialCoordinate point axis) row.property

/-- Transfer an original tetrahedral location through exact nonnegative affine corner rows. -/
private def locationFromRows {partition : box.Partition} {leaf : Fin partition.leaves.length}
    {source child : Fin 3 → Fin 3 → Rational} (proper : box.Proper)
    (original : TriangleLocation partition leaf source) (weights : Fin 3 → Fin 3 → Rational)
    (nonnegative : ∀ corner parent, 0 ≤ weights corner parent) (total : ∀ corner, sumFin (weights corner) = 1)
    (reads : ∀ corner axis, trianglePoint source (weights corner) axis = child corner axis) :
    TriangleLocation partition leaf child :=
  TriangleLocation.ofCorners proper original.val.index fun slot =>
    let retained := original.atWeights proper (weights slot) (nonnegative slot) (total slot)
    let point : Location partition (trianglePoint source (weights slot)) := ⟨leaf, retained.val⟩
    let same := point.ofEqualCoordinates (reads slot)
    ⟨same.2, retained.property⟩

/-- Carry the exact parent tetrahedron to all convex corners of its actual accepted child. -/
private def refineLocation (cut : CutTransition stage plane) (child : Fin cut.after.faceCount)
    {partition : box.Partition} {leaf : Fin partition.leaves.length} (original : TriangleLocation partition leaf
      (corners stage (cut.parent child))) : TriangleLocation partition leaf (corners cut.after child) :=
  let row (slot : Fin 3) := cut.coordinate child slot
  locationFromRows prepared.proper original (fun slot => (row slot).val.val)
    (fun slot => (row slot).val.property.1) (fun slot => (row slot).val.property.2) (cut.coordinatePoint child)

/-- Retain both original tetrahedra from the actual immediate parent of each accepted child.

The new center is tested in the same original common leaf. The two
tetrahedron locations use the checked immediate convex corner rows and
require no new facet search. If that leaf cannot supply the new center
certificate, the original whole location procedure supplies the
actual replacement disposition.
-/
public def refineSurvey (cut : CutTransition stage plane) (before : Survey shared stage)
    (located : ∀ child, (before.get child).Located) : Survey shared cut.after :=
  DependentVector.ofFn fun child => by
    let parent := cut.parent child
    let saved := (before.get parent).locations (located parent)
    let original := shared.partition.leaves.get saved.1.val
    let center := triangleBarycenter (corners cut.after child)
    let fits (axis : Fin 3) := (original.axis axis).Contains (center axis)
    letI decider : DecidablePred fits := fun axis => by
      unfold fits Purelib.Data.Rat.Interval.Bounds.Contains
      infer_instance
    match Check.check fits with
    | .invalid .. => exact CommonCut.inspectChild shared prepared.proper (corners cut.after child)
    | .valid inside =>
      exact .inspected ⟨saved.1.val, inside⟩
        (.located (cut.refineLocation child saved.2.1) (cut.refineLocation child saved.2.2))

/-- An inherited accepted map uses its checked parent weights exactly once per convex child corner.

An accepted parent in the same selected target cell already determines
the complete child transfer, including common boundaries. A changed
target cell or formerly refused parent uses the checked original corner
projection; every new refusal is retained under its actual child index.
-/
public def refineTransfers (cut : CutTransition stage plane) (old : TransferSurvey next survey located direction)
    (locations : Survey shared cut.after) (ready : ∀ child, (locations.get child).Located)
    (targets : Fin cut.after.faceCount → Index nextInput.partition) :
    TransferSurvey next locations ready (cut.directions direction) :=
  DependentVector.ofFn fun child => by
    let parent := cut.parent child
    let cached := old.get parent
    let target := targets child
    let current := locations.get child
    let initial := current.locations (ready child)
    let checkFresh := fun () =>
      current.inspectTransferAt next child (ready child) (cut.directions direction child) target
    refine ⟨target, ?_⟩
    if same : target = cached.1 then
      match cached.2 with
      | .obstructed .. => exact checkFresh ()
      | .transferred remote leaf_eq index_eq transverse =>
        have sameDirection := cut.directions_read direction child
        rw [sameDirection, same]
        let source := initial.2.1
        let saved (slot : Fin 3) := cut.coordinate child slot
        let weights (slot : Fin 3) := (saved slot).val.val
        let sourceZero := fun slot => corner_affineValue_eq_zero mesh cut.after child slot
          ⟨(shared.firstParents initial.1.val).val, (source.atCorner prepared.proper slot).val⟩
        let carried := remote.refine source weights (fun slot => (saved slot).val.property.1)
          (fun slot => (saved slot).val.property.2) (cut.coordinatePoint child) sourceZero
        exact .transferred carried.val (carried.property.1.trans leaf_eq) (carried.property.2.trans index_eq)
          transverse
    else
      exact checkFresh ()

end CutTransition

set_option genInjectivity false in
/-- The full original location and projection retry of the actual accepted endpoint. -/
public inductive CutRetry (next : Prepared nextInput equation) {plane : Plane3 Rational}
    (cut : CutTransition stage plane) (directions : Fin cut.after.faceCount → Fin 3 → Rational)
    (locations : Survey shared cut.after)
    (read : (ready : ∀ child, (locations.get child).Located) → TransferSurvey next locations ready directions) where
  /-- The reinspection of the original pair of partitions retained an unlocated child. -/
  | unlocated (child : Fin cut.after.faceCount) (missing : ¬ (locations.get child).Located)
  /-- Each actual inspection retains its selected original tetrahedron and its typed projection. -/
  | transfers (located : ∀ child, (locations.get child).Located)
      (checks : TransferSurvey next locations located directions)
      (reads : checks = read located)

set_option genInjectivity false in
/-- The actual geometric cut and retry or an exact obstruction from its original stages. -/
public inductive CutOutcome (next : Prepared nextInput equation)
    (shared : CommonRefinement input.partition nextInput.partition) (plane : Plane3 Rational)
    (before : Survey shared stage) (located : ∀ child, (before.get child).Located)
    (directions : Fin stage.faceCount → Fin 3 → Rational)
    (transfers : TransferSurvey next before located directions)
    (targets : (cut : CutTransition stage plane) → Fin cut.after.faceCount → Index nextInput.partition) where
  /-- The actual cut endpoint failed to conform to the requested plane. -/
  | straddles (step : Stage.Step stage plane) (child : Fin step.run.triangulation.2.1)
      (unresolved : ¬ OnSide plane (faceCorners step.run.triangulation.2.2 step.run.point child))
  /-- The actual cut endpoint had an unresolved original child coordinate row. -/
  | coordinates (step : Stage.Step stage plane) (child : Fin step.run.triangulation.2.1)
      (unresolved : ¬ (step.inspection.coordinates.get child).Ready)
  /-- The original cut and exact failure-preserving retry used the same materialized endpoint. -/
  | retried (cut : CutTransition stage plane) (locations : Survey shared cut.after)
      (reads : locations = cut.refineSurvey before located)
      (retry : CutRetry next cut (cut.directions directions) locations
        (fun ready => cut.refineTransfers transfers locations ready (targets cut)))

/-- Cut the requested source plane and try the selected target of each actual descendant.

The same rooted stage supplies the real subdivision, so earlier sides
and original face weights survive. Descendant inspections use inherited
directions and keep their exact original target tetrahedron and rejected
corner if a projection fails.
-/
public def rerunCut (next : Prepared nextInput equation) (shared : CommonRefinement input.partition nextInput.partition)
    (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)) (plane : Plane3 Rational)
    (before : Survey shared stage) (located : ∀ child, (before.get child).Located)
    (directions : Fin stage.faceCount → Fin 3 → Rational)
    (transfers : TransferSurvey next before located directions)
    (targets : (cut : CutTransition stage plane) → Fin cut.after.faceCount → Index nextInput.partition) :
    CutOutcome next (stage := stage) shared plane before located directions transfers targets :=
  let step := stage.cut plane
  match step.inspection.outcome with
  | .straddles child unresolved => .straddles step child unresolved
  | .coordinates child unresolved => .coordinates step child unresolved
  | .accepted ready =>
    let cut := CutTransition.accept step rfl ready
    let locations := cut.refineSurvey before located
    let retry := match Check.check (fun child => (locations.get child).Located) with
      | .invalid child missing => CutRetry.unlocated child missing
      | .valid located => .transfers located
          (cut.refineTransfers transfers locations located (targets cut)) rfl
    .retried cut locations rfl retry

namespace CutOutcome

/-- The real geometric cut passed and its endpoint was retried. -/
@[expose] public def CutAccepted {plane : Plane3 Rational} {targets :
    (cut : CutTransition stage plane) → Fin cut.after.faceCount → Index nextInput.partition} :
    CutOutcome next (stage := stage) shared plane survey located direction checked targets → Prop
  | .retried .. => True
  | _ => False

end CutOutcome

/-- In a regular closed stage the actual cut always reaches its endpoint retry. -/
public theorem rerunCut_cutAccepted (plane : Plane3 Rational)
    (targets : (cut : CutTransition stage plane) → Fin cut.after.faceCount → Index nextInput.partition)
    (regular : AffineCut.RegularFaces stage.owner stage.point) :
    (rerunCut next shared stage plane survey located direction checked targets).CutAccepted := by
  obtain ⟨ready, passed⟩ := stage.cut_accepted plane (stage.boundary_eq.trans mesh.closed) regular
  unfold rerunCut
  dsimp only
  rw [passed]
  exact True.intro

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TransferSurvey
