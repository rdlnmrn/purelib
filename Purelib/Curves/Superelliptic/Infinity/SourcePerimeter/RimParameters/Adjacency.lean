module

import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Join
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing.Parameters
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Parameter comparison through one step of the original child word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Fin (Bijection)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Compare the original paid children at a single exact step of their source orbit.

The address certificates use the original dyadic slot bounds. Interior
steps use literal program identity within one word. At a source turn the
same complete saved orbit supplies its original paired-image comparison.
-/
public def childRimParameters_next (payments : SourcePayments saved initial requested)
    {returned : Bijection sheets sheets} (returnRead : returned = FrameSources.Prefixes.returned payments.coarse)
    {base : Fin sheets} (orbit : returned.Orbit base)
    (round nextRound : Fin orbit.labels.length) (source nextSource : Fin saved.sources.positions.length)
    {slots : Nat} (before after : Fin slots)
    (step :
      if before.val + 1 < slots then
        nextRound = round ∧ nextSource = source ∧ after.val = before.val + 1
      else after.val = 0 ∧
        (if later : source.val + 1 < saved.sources.positions.length then
          nextRound = round ∧ nextSource = ⟨source.val + 1, later⟩
        else nextRound = cyclicSuccessor orbit.labels_positive round ∧ nextSource.val = 0))
    {spatialDepth : Nat} (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (width : intervals.length = slots) :
    let first := childRimParameters payments (orbit.get round) source bounded intervals intervalsRead
      (Fin.cast width.symm before)
    let last := childRimParameters payments (orbit.get nextRound) nextSource bounded intervals intervalsRead
      (Fin.cast width.symm after)
    Equivalent first.2.2.val.toApproximation last.2.1.val.toApproximation := by
  let beforeIndex := Fin.cast width.symm before
  let afterIndex := Fin.cast width.symm after
  let first := childRimParameters payments (orbit.get round) source bounded intervals intervalsRead beforeIndex
  let last := childRimParameters payments (orbit.get nextRound) nextSource bounded intervals intervalsRead afterIndex
  by_cases interior : before.val + 1 < slots
  · rw [ite_eq_left interior] at step
    let beginAt (seed : Fin sheets) (source : Fin saved.sources.positions.length) :=
      (childRimParameters payments seed source bounded intervals intervalsRead afterIndex).2.1.val
    have lastRead : last.2.1.val = beginAt (orbit.get round) source :=
      congrArg₂ beginAt (congrArg orbit.get step.1) step.2.1
    have adjacent := childRimParameters_adjacent payments (orbit.get round) source bounded
      intervals intervalsRead beforeIndex afterIndex step.2.2.symm
    exact Eq.mp (congrArg (fun right : GeometricApproximation =>
      Equivalent first.2.2.val.toApproximation right.toApproximation) (adjacent.trans lastRead.symm))
      (Equivalent.refl first.2.2.val.toApproximation)
  · rw [ite_eq_right interior] at step
    have final : beforeIndex.val + 1 = intervals.length :=
      (Nat.le_antisymm before.isLt (Nat.le_of_not_gt interior)).trans width.symm
    exact childRimParameters_returnJoin payments returnRead orbit round nextRound source nextSource step.2 bounded
      intervals intervalsRead beforeIndex afterIndex final step.1

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
