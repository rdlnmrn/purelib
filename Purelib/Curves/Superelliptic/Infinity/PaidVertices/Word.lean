module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
import Purelib.Data.Nat.Order
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Depth and refinement of a paid vertex word

The retained floor and branch choice give the original dyadic word and
its exact refinement of the combined homotopy clock stages.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Rational.Geometric
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

namespace PaidVertices

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

/-- Read the actual clock stage from the same retained source homotopy payment. -/
private def clockStage (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : Nat :=
  vertices.homotopyPayment.clocks.stage

/-- Read the actual chosen component depth from the same retained floor and branch sampling values. -/
public def depth (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : Nat := by
  exact ComponentSampling.selectedDepth radius branch vertices.floor.val
    vertices.sampling

/-- Read the same complete target word passed to the point-bank and q-transport producers. -/
@[expose] public def targets (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    List Subdivision.Endpoint := by
  exact vertices.word.val

/-- The retained target word uses the same original selected depth read from this paid value.

The actual target subtype supplies the complete word equality. Its depth
is read through the scalar accessor, so callers need not reconstruct the
branch sampling and floor merely to use the retained dyadic word.
-/
public theorem targets_dyadic
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    targets radius branch vertices = Subdivision.dyadicTargets (depth radius branch vertices)
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
  vertices.word.property

/-- The actual source depth includes its retained base-edge and local row subdivisions before creating the point bank.

The original q request is unchanged. Its selected stage and the sum of
the same base-edge and row-clock stages choose the maximum floor. The
original branch selection then retains that floor in its actual depth.
-/
private theorem depth_lower (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    clockStage radius branch vertices + clockStage radius branch vertices ≤ depth radius branch vertices := by
  let homotopy := vertices.homotopyPayment
  let qDepth := vertices.qDepth
  let floor := vertices.floor
  let sampling := vertices.sampling
  have paid := (Nat.Order.le_max_right qDepth.stage (homotopy.clocks.stage + homotopy.clocks.stage)).trans_eq
    floor.property.symm
  exact paid.trans (ComponentSampling.selectedDepth_lower radius branch floor.val sampling)

/-- The retained target word reaches at least its original requested starting depth.

The retained q search starts at that depth. Its stage is included in the
same floor received by the original branch sampling, so the actual word
already pays the bound without another search or target preparation.
-/
public theorem initial_le_depth
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    initial ≤ depth radius branch vertices := by
  let homotopy := vertices.homotopyPayment
  let qDepth := vertices.qDepth
  let floor := vertices.floor
  let sampling := vertices.sampling
  have stageLower := (Nat.Order.le_max_left qDepth.stage (homotopy.clocks.stage + homotopy.clocks.stage)).trans_eq
    floor.property.symm
  exact qDepth.lower.trans (stageLower.trans (ComponentSampling.selectedDepth_lower radius branch floor.val sampling))

/-- The actual retained source word is the exact refinement of its combined base-edge and row dyadic word.

This equality is derived from the preparation's actual stage bound and
original target subtype. It is not a supplied word certificate, a length
comparison or an assertion about independently materialized root owners.
-/
private theorem targets_refinement
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    targets radius branch vertices =
      (Subdivision.dyadicEdges (clockStage radius branch vertices + clockStage radius branch vertices)
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩).flatMap
        (fun edge => Subdivision.dyadicTargets
          (depth radius branch vertices - (clockStage radius branch vertices + clockStage radius branch vertices))
          edge.left edge.right) := by
  have later := depth_lower radius branch vertices
  let homotopy := vertices.homotopyPayment
  let floor := vertices.floor
  let sampling := vertices.sampling
  let actualTargets := vertices.word
  let total := homotopy.clocks.stage + homotopy.clocks.stage
  let selected := ComponentSampling.selectedDepth radius branch floor.val sampling
  have reading : selected = total + (selected - total) :=
    ((Nat.add_comm total (selected - total)).trans (Nat.sub_add_cancel later)).symm
  have expanded := congrArg (fun value : Nat => Subdivision.dyadicTargets value
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) reading
  exact actualTargets.property.trans (expanded.trans
    (Subdivision.dyadicTargets_refine total (selected - total) _ _))

end PaidVertices

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
