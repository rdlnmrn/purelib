module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.ParentOccurrence.RegularCrops
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Crop.Models
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Crop
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat (AccuracyRequest)
/-! # Source observations on retained physical crop endpoints

An original direct Query can be paired with its own six-channel source
observation without rebuilding the Query. A physical leaf uses that operation
at both of its separately retained endpoints and keeps the given restricted
models. The stored physical comparisons then give signed root agreement with
the original face Points.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (PrimitiveFragmentCell)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell (RegularRequest)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.OwnerTracePath.OwnerPath
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis} {patch : PreparedPatch parent} {count floor : Nat}
variable {covered : (patch.neighborhood count).box.Contains (parent.edge.point 1)}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

namespace PreparedParent.RootedQuery

/-- Attach the original six-channel observation to a given direct Query at the same parent fraction.

The given Query is retained as a whole. The original source observer runs
once and its sample yields the six signed root comparisons internally.
-/
def ofDirect (prepared : PreparedParent patch count floor covered targets)
    (fraction : Rational) (inside : 0 ≤ fraction ∧ fraction ≤ 1)
    (direct : PreparedEdge.Query parent.edge fraction inside) : RootedQuery (frame := frame) prepared fraction inside :=
  let observed := prepared.preparation.query.observe frame fraction inside.1 inside.2
  let common := prepared.querySampleEquivalent fraction inside observed.retained.sample direct
  let roots := DependentVector.ofFn (fun channel : Fin 6 =>
    let actual := prepared.preparation.query.channel_root_name frame fraction inside.1 inside.2 observed rfl channel
    NamedEquivalent.transport direct.name_eq actual.symm common)
  ⟨observed, rfl, direct, roots⟩

/-- The attached observation retains the given complete direct Query. -/
theorem ofDirect_direct (prepared : PreparedParent patch count floor covered targets)
    (fraction : Rational) (inside : 0 ≤ fraction ∧ fraction ≤ 1)
    (direct : PreparedEdge.Query parent.edge fraction inside) :
    (ofDirect prepared fraction inside direct).direct = direct := (rfl)

end PreparedParent.RootedQuery

namespace PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

variable {sheet : Fin 2}
variable {occurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) parent}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {localCount : Nat} {target : Rational} {request : LocalRequest parent localCount target}
variable {cuts : List Rational} {partition : AxisPartition 0 1 cuts} {interval : Interval}
variable {domains : FaceDomainBank frames faces.regulars}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : RegularRequest domains request fragment location}
variable (leaf : CroppedLeaf occurrence retained)
variable (prepared : PreparedParent patch count floor covered targets) (row : Row)
variable (models : PreparedParent.CroppedModels prepared row interval.lower interval.upper)

/-- Two endpoint observations and the given restricted source models on one physical crop.

Each observation retains the leaf's actual direct Query. The endpoint roles
remain separate even when their coordinates coincide.
-/
@[expose] def EndpointObservations : Type _ :=
  {value : PreparedParent.RootedQuery (frame := frame) prepared interval.lower fragment.lower_inside //
    value.direct = leaf.lower} ×
  {value : PreparedParent.RootedQuery (frame := frame) prepared interval.upper fragment.upper_inside //
    value.direct = leaf.upper.query} ×
  {value : PreparedParent.CroppedModels prepared row interval.lower interval.upper // value = models}

/-- Attach source observations to both retained endpoint Queries without reacquiring either Query. -/
def observeEndpoints : EndpointObservations leaf prepared row models :=
  let first := PreparedParent.RootedQuery.ofDirect prepared interval.lower fragment.lower_inside leaf.lower
  let last := PreparedParent.RootedQuery.ofDirect prepared interval.upper fragment.upper_inside leaf.upper.query
  ⟨⟨first, PreparedParent.RootedQuery.ofDirect_direct prepared _ _ _⟩,
    ⟨last, PreparedParent.RootedQuery.ofDirect_direct prepared _ _ _⟩, ⟨models, rfl⟩⟩

namespace EndpointObservations

variable {leaf prepared row models} (attached : EndpointObservations leaf prepared row models)

/-- The actual lower source sample and lower face Point have the same signed root. -/
def firstEquivalent : NamedEquivalent attached.1.val.sample.certificate.value.name
    retained.sample.certificate.value.name := by
  have comparison := attached.1.val.sampleRoots.symm
  rw [attached.1.property] at comparison
  exact comparison.trans leaf.crop.compared.1

/-- The actual upper source sample and upper face Point have the same signed root. -/
def lastEquivalent : NamedEquivalent attached.2.1.val.sample.certificate.value.name
    leaf.upper.sample.certificate.value.name := by
  have comparison := attached.2.1.val.sampleRoots.symm
  rw [attached.2.1.property] at comparison
  exact comparison.trans leaf.crop.compared.2

/-- Run the retained physical crop on the two given source-attached direct Queries. -/
def moving : OwnerPath (Fibre.frameCurve frame).polynomial
    (parent.edge.point interval.lower) attached.1.val.direct.owner
    (parent.edge.point interval.upper) attached.2.1.val.direct.owner :=
  leaf.physical.2 attached.1.val.direct attached.2.1.val.direct

/-- One physical row observation and its two source-endpoint comparison caches. -/
@[expose] def RowObservation (accuracy comparisonRequest : AccuracyRequest) :=
  Σ sampled : {value : Primitive.Spine (row.expression parameter) accuracy attached.moving //
    value = Primitive.Spine.build (accuracy := accuracy) attached.moving (Trace.defined row attached.moving)},
    PreparedParent.Crop.EndpointComparison prepared row attached.1.val sampled.val.first comparisonRequest ×
      PreparedParent.Crop.EndpointComparison prepared row attached.2.1.val sampled.val.last comparisonRequest

/-- Observe the actual physical path once and compare both endpoints to the retained source observations. -/
def observeRow (accuracy comparisonRequest : AccuracyRequest) : attached.RowObservation accuracy comparisonRequest :=
  let sampled := Primitive.Spine.build (accuracy := accuracy) attached.moving (Trace.defined row attached.moving)
  let first := PreparedParent.Crop.EndpointComparison.build prepared row attached.1.val sampled.first comparisonRequest
  let last := PreparedParent.Crop.EndpointComparison.build prepared row attached.2.1.val sampled.last comparisonRequest
  ⟨⟨sampled, rfl⟩, first, last⟩

namespace RowObservation

variable {attached} {accuracy comparisonRequest : AccuracyRequest}
variable (observed : attached.RowObservation accuracy comparisonRequest)

/-- The finite charge uses both actual endpoint payments and the original restricted-row residual. -/
abbrev bound : Rational :=
  4 * (observed.2.1.bound + observed.2.2.bound) +
    4 * prepared.preparation.cell.primitives.bound * (interval.upper - interval.lower) ^ 2

/-- The actual physical row increment satisfies its source-model integral bound.

The estimate uses the two retained endpoint comparisons and the supplied
restriction cache. Face-to-face primitive jumps remain separate charges.
-/
theorem integral_le : Norm.Basic.normSq
    ((observed.1.val.last.value - observed.1.val.first.value) - attached.2.2.val.relation.integralSample) ≤
    observed.bound := by
  let sourceFirst := (row.spatial prepared.preparation.cell.request.models).eval
    (prepared.preparation.cell.models.coordinate.point interval.lower)
  let sourceLast := (row.spatial prepared.preparation.cell.request.models).eval
    (prepared.preparation.cell.models.coordinate.point interval.upper)
  have endpoints := (Norm.Bounds.normSq_sub_le_two
    (sourceLast - observed.1.val.last.value) (sourceFirst - observed.1.val.first.value)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct observed.2.2.error_le observed.2.1.error_le)
      (of_decide_eq_true rfl : (0 : Rational) ≤ 2))
  have primitive := attached.2.2.val.primitive_error_le fragment.lower_inside fragment.upper_inside
  have decomposition : (observed.1.val.last.value - observed.1.val.first.value) -
      attached.2.2.val.relation.integralSample =
      (sourceLast - sourceFirst - attached.2.2.val.relation.integralSample) -
        ((sourceLast - observed.1.val.last.value) - (sourceFirst - observed.1.val.first.value)) := by ring1
  rewrite [decomposition]
  exact (Norm.Bounds.normSq_sub_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct primitive endpoints)
      (of_decide_eq_true rfl : (0 : Rational) ≤ 2)).trans_eq (by ring1))

end RowObservation

end EndpointObservations

end PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
