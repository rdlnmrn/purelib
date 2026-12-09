module

import Purelib.Curves.Superelliptic.Infinity.CapRim.NativeTail
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Child
public import Purelib.Curves.Superelliptic.Infinity.CapRim.ChildJoin
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The original native tail at its installed endpoint programs -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Exact parameter program readbacks retain both paid indices and the original tail comparison. -/
private def transportComparison {left right seenLeft seenRight : GeometricApproximation}
    {leftStart rightStart : Nat} {target : Rational}
    (paid : Comparison left.toApproximation right.toApproximation leftStart rightStart target)
    (leftRead : seenLeft = left) (rightRead : seenRight = right) :
    Comparison seenLeft.toApproximation seenRight.toApproximation leftStart rightStart target := by
  cases leftRead
  cases rightRead
  exact paid

set_option cleanup.letToHave false in
/-- Pay the installed programs at their original adjacent fine addresses.

The native join supplies both observation floors at the requested
positive tolerance. Exact program equalities transport those original
readings to the same installed endpoint programs.
-/
public def prepareChildTailAtPrograms (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (component : perimeter.Component)
    {before after : Fin (perimeter.componentWord component).length}
    (left : perimeter.FaceAddress component before) (right : perimeter.FaceAddress component after)
    (step : cyclicSuccessor (perimeter.componentWord_positive component) before = after)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (finishStart nextStart : Nat) (target : Rational) (positive : 0 < target) :
    let leftProgram : GeometricApproximation :=
      (cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
        payments sameOrdinary (component.2.get left.val.1) left.val.2 intervals intervalsRead).2.2.val
    let rightProgram : GeometricApproximation :=
      (cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
        payments sameOrdinary (component.2.get right.val.1) right.val.2 intervals intervalsRead).2.1.val
    ∀ (finish following : GeometricApproximation), finish = leftProgram → following = rightProgram →
      Comparison finish.toApproximation following.toApproximation finishStart nextStart target := by
  intros leftProgram rightProgram finish following finishRead followingRead
  have paid : Comparison leftProgram.toApproximation rightProgram.toApproximation finishStart nextStart target :=
    prepareNativeChildTail (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component left right step intervals intervalsRead finishStart nextStart target positive
  exact transportComparison (left := leftProgram) (right := rightProgram) paid finishRead followingRead

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
