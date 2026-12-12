module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ReciprocalAreaComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ReciprocalCapPreparation
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularCapArc
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularUniform
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ComponentArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RamifiedReciprocalAreaComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularReciprocalAreaComparison
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Tactic.QuotientFreeOmega

public section

/-!
# Synchronized arc plans for the original exterior requests

Every plan retains the regular request already chosen by the intrinsic
chart dispatcher. Shared maxima select one source subdivision and one
energy subdivision. Proof-side selection reads these stored plans without
repeating a source evaluation or searching for equal dependent records.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularArcPlans.SegmentComparison.CapRequest

open Purelib
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison.RegularCapRequest
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests
open Purelib.Data.List
open Purelib.Integration.Path
open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition (CoveredSegment)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments (SameSide)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh.LiftedMesh (SegmentFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh (SegmentComparison)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison (CapPreparation
  CapRequest RegularCapRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison.CapRequest
  (Evaluation)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRadialGeometry (arcArea)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {vertices :
    Roots.SquareRoot.Grid.LiftedVertices.VertexBank bank.grid} {edges :
    Roots.SquareRoot.Grid.RootEdgeBank frames}
  {faces : PuncturedFaces bank} {mesh : LiftedMesh
    vertices edges faces}
  {start finish : Data.Gaussian.Basic.Canonical} {segment : ClearSegment curve.polynomial
    (Ambient curve) start finish}
  {owner : Owner (curve.polynomial.eval start)} {piece :
    CoveredSegment segment owner}
  {placement : SegmentFace mesh segment} {differential :
    Differential genus} {parentSheet : Fin 2}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap}
  {compared : Cut.PrimitiveBanks.LiftedMesh.SegmentComparison placement piece
    differential parentSheet}

variable {prepared :
  CapPreparation regular
  compared} {target areaTarget : Coordinate} {floor : Nat}
  {index : Nat} {box : Geometry.Rational.Box} {sample :
    Primitives.Sample cap differential index box}

/-- The original regular request's retained inverse-arc plan; a ramified request has no such plan. -/
@[expose] def ArcPlan (request : CapRequest prepared target areaTarget floor)
    (sample : Primitives.Sample cap differential index box) (arcTarget : Coordinate) : Type :=
  match request with
  | .regular request => ArcRequest request sample arcTarget
  | .ramified _ _ => PEmpty

namespace ArcPlan

variable {arcTarget : Coordinate} {request :
  Cut.PrimitiveBanks.LiftedMesh.SegmentComparison.CapRequest prepared target
  areaTarget floor}

/-- Prepare the original regular inverse-arc request from retained polynomial energy bounds; the even degree identity
excludes the ramified case. -/
@[expose] def build (request : CapRequest prepared target areaTarget floor)
    (degree : curve.polynomial.natDegree = 2 * genus + 2) (bounds : EnergyBounds sample)
    (arcTarget : Coordinate) (positive : 0 < arcTarget) :
      ArcPlan request sample
      arcTarget := by
  cases request with
  | regular request => exact ArcRequest.build request bounds arcTarget positive
  | ramified odd request =>
      have impossible : False := by omega
      exact impossible.elim

/-- The actual uniform fine subdivision required by the retained original regular arc plan. -/
@[expose] def fine (plan :
  ArcPlan request sample
  arcTarget) : Nat :=
  match request, plan with
  | .regular _, plan => plan.uniform.depth
  | .ramified _ _, plan => nomatch plan

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularArcPlans.SegmentComparison.CapRequest.ArcPlan
/-- The energy subdivision floor required by the original retained arc plan at the supplied fine depth. -/
@[expose] def energyMinimum (plan :
  ArcPlan request sample
  arcTarget) (fine : Nat) : Nat :=
  match request, plan with
  | .regular _, plan => plan.minimumAt fine
  | .ramified _ _, plan => nomatch plan

/-- The original numerical result is an input. The local arc comparison is used only for its proved error; no new
polynomial path is evaluated to explain the already cached energy boundary. -/
theorem error (plan : ArcPlan
  request sample arcTarget) {fine readingIndex : Nat}
    (evaluated : CapRequest.Evaluation request sample fine readingIndex) (energyDepth : Nat)
    (fineLater : plan.fine ≤ fine) (energyLater : plan.energyMinimum fine ≤ energyDepth) :
    Data.Gaussian.Norm.Basic.normSq (ReciprocalRadialGeometry.arcArea sample.primitive.value.eval energyDepth
      finish start +
      BoundaryRibbon.area (sample.primitive.value.eval start⁻¹) (sample.primitive.value.eval finish⁻¹) +
        evaluated.right.area) < arcTarget := by
  cases request with
  | regular request =>
      have rightEq : evaluated.right.area = evaluated.data.cap.cap.area := by
        rcases evaluated with ⟨data, paths, rfl⟩
        rfl
      rw [rightEq]
      exact (plan.evaluate evaluated.data energyDepth fineLater energyLater).opposite_close
  | ramified odd request => exact nomatch plan

end ArcPlan
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularArcPlans.SegmentComparison.CapRequest

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularArcPlans.AllSurfacePreparation

open Purelib
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison.RegularCapRequest
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests
open Purelib.Data.List
open Purelib.Integration.Path
open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.SegmentComparison (CapRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularArcPlans.SegmentComparison.CapRequest (ArcPlan)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests.AllSurfacePreparation (Entry Samples)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRadialGeometry (arcArea)
open Purelib.Data.Gaussian.Basic.Canonical

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential :
    Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap}
  {domains : FaceDomainBank lifted.frames
    base.faces.regulars}
  {index fine readingIndex : Nat} {box : Geometry.Rational.Box}
  {sample : Primitives.Sample cap differential index box} {shared :
    FacePrimitiveBank differential index domains}
  {localTarget localArea arcTarget : Coordinate} {floor : Nat}

/-- The dependent complete arc plan bank on the original exterior request list.

Every entry preserves its actual regular request and the shared cap sample, so later selection reuses the prepared
plans. -/
inductive ArcPlans (sample : Primitives.Sample cap differential index box) (arcTarget :
  Coordinate) :
    List (Entry regular domains differential localTarget localArea floor) → Type 2
  /-- The empty original request list carries an empty arc plan bank. -/ | nil :
    ArcPlans sample arcTarget []
  /-- Retain the actual original head arc plan and the dependent plans on the unchanged request tail. -/ | cons {entry :
    Entry regular domains differential localTarget localArea floor}
      {entries : List (Entry regular domains differential localTarget localArea floor)}
      (head : ArcPlan
        entry.request sample arcTarget) (tail :
        ArcPlans sample arcTarget
        entries) : ArcPlans sample
        arcTarget (entry :: entries)

constructive_injectivity ArcPlans

namespace ArcPlans

/-- Prepare the arc plan for each actual original exterior request, preserving the dependent list and shared cap sample.
-/
@[expose] def build (degree : curve.polynomial.natDegree = 2 * genus + 2) (bounds : EnergyBounds
    sample)
    (arcTarget : Coordinate) (positive : 0 < arcTarget) :
    (entries : List (Entry regular domains differential localTarget localArea floor)) →
      ArcPlans sample arcTarget entries
  | [] => .nil
  | entry :: entries => .cons
    (ArcPlan.build entry.request
    degree bounds arcTarget positive)
    (ArcPlans.build degree bounds
    arcTarget positive entries)

/-- The maximum actual fine subdivision requested by the complete original arc plan bank. -/
@[expose] def fineMaximum : {entries : List (Entry regular domains differential localTarget
  localArea floor)} → ArcPlans sample
  arcTarget entries → Nat
  | _, .nil => 0
  | _, .cons head tail => max head.fine tail.fineMaximum

/-- The maximum actual energy floor requested by all original plans at the supplied common fine depth. -/
@[expose] def energyMaximum (fine : Nat) : {entries : List (Entry regular domains differential
  localTarget localArea floor)} →
  ArcPlans sample arcTarget entries →
  Nat
  | _, .nil => 0
  | _, .cons head tail => max (head.energyMinimum fine) (tail.energyMaximum fine)

/-- Every original request occurrence has a retained plan whose fine and energy floors are paid by the complete cached
maxima. -/
theorem bounded {entries : List (Entry regular domains differential localTarget localArea floor)}
    (plans : ArcPlans sample arcTarget
      entries) (fine : Nat) :
    ∀ entry ∈ entries, ∃ plan :
      ArcPlan entry.request
      sample arcTarget,
      plan.fine ≤ plans.fineMaximum ∧ plan.energyMinimum fine ≤ plans.energyMaximum fine := by
  induction plans with
  | nil => intro entry member; cases member
  | cons head tail ih =>
      intro entry member
      rcases Data.List.Membership.mem_cons.mp member with rfl | member
      · exact ⟨head, Data.Nat.Order.le_max_left _ _, Data.Nat.Order.le_max_left _ _⟩
      · obtain ⟨plan, fineLe, energyLe⟩ := ih entry member
        exact ⟨plan, fineLe.trans (Data.Nat.Order.le_max_right _ _), energyLe.trans (Data.Nat.Order.le_max_right _ _)⟩

/-- The acquired original exterior samples satisfy their retained local arc errors at common subdivisions paying every
stored plan. -/
theorem local_errors {entries : List (Entry regular domains differential localTarget localArea
  floor)}
    (plans : ArcPlans sample arcTarget
      entries) (samples : Samples entries sample shared fine readingIndex)
    (energyDepth : Nat) (fineLater : plans.fineMaximum ≤ fine) (energyLater : plans.energyMaximum fine ≤ energyDepth) :
    ∀ value ∈ samples.values,
      Data.Gaussian.Norm.Basic.normSq (ReciprocalRadialGeometry.arcArea sample.primitive.value.eval energyDepth
        value.entry.occurrence.finish value.entry.occurrence.start + value.endpointArea + value.evaluated.right.area) <
          arcTarget := by
  intro value member
  have entryMember : value.entry ∈ entries := samples.entries_eq ▸ Map.mem_map.mpr ⟨value, member, rfl⟩
  obtain ⟨plan, fineLe, energyLe⟩ := plans.bounded fine value.entry entryMember
  exact plan.error value.evaluated energyDepth (fineLe.trans fineLater) (energyLe.trans energyLater)

end ArcPlans
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularArcPlans.AllSurfacePreparation
