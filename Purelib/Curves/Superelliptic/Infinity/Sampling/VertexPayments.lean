module

public import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
public import Purelib.Curves.Superelliptic.Infinity.Sampling
public import Purelib.Curves.Superelliptic.Infinity.Sampling.Payments
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.List.DependentProduct
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Paid vertex words of retained boundary components

The original branch and selected depth determine the dyadic word and its
cached point entries. Each separating branch retains the initial payment,
the ordered point payments and the corresponding adjacent comparisons.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

/-- Component sampling of the same radius at one shared floor, with retained global payments.

The singleton branch keeps the supplied floor. Both separating branches
run the original ComponentSampling producer with their own retained
leading-power value; the reciprocal seed uses its original m-frame.
-/
@[expose] def BranchSampling
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius) (floor : Nat) :=
  match radius with
  | PSum.inl _seed =>
      match branch with
      | PSum.inl _singleton => PUnit
      | PSum.inr reciprocal =>
          ComponentSampling saved reciprocal.2.1.val source coordinates sheet floor
  | PSum.inr aligned => ComponentSampling saved aligned.powers source coordinates sheet floor

/-- The singleton seed keeps its floor; every separating branch uses its actual paid stage. -/
@[expose] def selectedDepth (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius) (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch floor) : Nat :=
  match radius with
  | PSum.inl _seed =>
      match branch with
      | PSum.inl _singleton => floor
      | PSum.inr _reciprocal => sampling.stage
  | PSum.inr _aligned => sampling.stage

/-- Every actual branch selection retains the same supplied floor. -/
theorem selectedDepth_lower (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius) (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch floor) : floor ≤ selectedDepth radius branch floor sampling := by
  cases radius with
  | inl _seed =>
    cases branch with
    | inl _singleton => exact Nat.le_refl floor
    | inr _reciprocal => exact sampling.stage_lower
  | inr _aligned => exact sampling.stage_lower

/-- One actual dyadic word at the branch's selected depth, with no independent subdivision. -/
@[expose] def PaidWord (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius) (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch floor) :=
  {targets : List Subdivision.Endpoint //
    targets = Subdivision.dyadicTargets (selectedDepth radius branch floor sampling)
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}

/-- The same two supplied endpoint point caches under their actual radius payment. -/
@[expose] def Endpoints (radius : ParameterRadius retained movementStart) :=
  ComponentPoint saved radius.payment source coordinates sheet requested ⟨0, by constructor <;> decide⟩ ×
    ComponentPoint saved radius.payment source coordinates sheet requested ⟨1, by constructor <;> decide⟩

/-- The original point spine and its actual terminal-component readback over the common word.

Every branch retains each same point observation and realization. The
terminal equation comes from the same endpoint-reusing point producer,
independently of component separation or native-index continuation.
-/
@[expose] def VertexEntries (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius) (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) radius branch floor)
    (targets : PaidWord radius branch floor sampling) (endpoints : Endpoints (requested := requested) radius) :=
  {entries : List.DependentProduct targets.val (fun index =>
      ComponentPoint saved radius.payment source coordinates sheet requested (targets.val.get index)) //
    (finalPoint ⟨0, by constructor <;> decide⟩ endpoints.1 targets.val entries).component =
      endpoints.2.component}

/-- Component evidence consumes the same actual word, point caches and retained global payments.

Only a genuine singleton seed omits numerical separation. A reciprocal
seed and an aligned radius both store one actual normalization request
per point and the original ordered adjacent-pair evidence. Neither case
supplies a native-index continuation premise.
-/
@[expose] def VertexPayments (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius) (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) radius branch floor)
    (targets : PaidWord radius branch floor sampling) (endpoints : Endpoints (requested := requested) radius)
    (entries : VertexEntries radius branch floor sampling targets endpoints) :=
  PSum.casesOn (motive := fun radius =>
      (branch : BranchPayments retained radius) →
      (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
        (sheet := sheet) radius branch floor) →
      (targets : PaidWord (saved := saved) (source := source) (coordinates := coordinates)
        (sheet := sheet) radius branch floor sampling) →
      (endpoints : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
        (sheet := sheet) (requested := requested) radius) →
      VertexEntries (saved := saved) (source := source) (coordinates := coordinates)
        (sheet := sheet) (requested := requested) radius branch floor sampling targets endpoints → Type _) radius
    (fun seed branch =>
      PSum.casesOn (motive := fun branch =>
          (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
            (sheet := sheet) (PSum.inl seed) branch floor) →
          (targets : PaidWord (saved := saved) (source := source) (coordinates := coordinates)
            (sheet := sheet) (PSum.inl seed) branch floor sampling) →
          (endpoints : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
            (sheet := sheet) (requested := requested) (PSum.inl seed)) →
          VertexEntries (saved := saved) (source := source) (coordinates := coordinates)
            (sheet := sheet) (requested := requested) (PSum.inl seed) branch floor sampling
              targets endpoints → Type _) branch
        (fun _singleton _sampling _targets _endpoints _entries => PUnit)
        (fun reciprocal sampling targets endpoints entries =>
          (_firstPayment : PointPayment reciprocal.2.2 sampling endpoints.1) ×
            (_payments : PointPayments reciprocal.2.2 sampling targets.val entries.val) ×
              PairEntries reciprocal.2.2 sampling ⟨0, by constructor <;> decide⟩
                endpoints.1 targets.val entries.val))
    (fun aligned _branch sampling targets endpoints entries =>
      (_firstPayment : PointPayment aligned.movement sampling endpoints.1) ×
        (_payments : PointPayments aligned.movement sampling targets.val entries.val) ×
          PairEntries aligned.movement sampling ⟨0, by constructor <;> decide⟩
            endpoints.1 targets.val entries.val)
    branch sampling targets endpoints entries

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
