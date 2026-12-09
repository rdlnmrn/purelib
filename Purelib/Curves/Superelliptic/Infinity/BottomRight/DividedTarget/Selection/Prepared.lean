module

import Purelib.Curves.Superelliptic.Infinity.BottomRight.DividedTarget.Selection
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.DividedTarget.SelectionPrepared.Reciprocal

/-! # Higher-root selection of the retained divided bottom-right endpoint -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial.DividedBottomRightTarget

variable {payments : SourcePayments saved initial requested} {sheet : Fin sheets}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin curve.rootDegree.value}
  {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index}

set_option cleanup.letToHave false in
/-- Pay and locate the retained divided product in its actual higher-root endpoint header. -/
public def preparePaidSelection
    (target : DividedBottomRightTarget payments sheet lower cache index normalization)
    (higherPower : 2 ≤ curve.infinityBasePower) (programStart rootStart : Nat) :
    let source := target.row.val.source target.width.val target.width.property
    Selection.Higher payments source target.position.val.1 target.target.val target.product.val
      programStart rootStart :=
  let source := target.row.val.source target.width.val target.width.property
  Selection.prepareHigher payments source target.position.val.1 target.target.val target.product.val
    target.equation higherPower programStart rootStart

end SourcePayments.Radial.DividedBottomRightTarget
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
