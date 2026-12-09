module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Refinement
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Tactic.Ring

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace BoundaryGrid

open SourceComponentSampling (BranchPayments)

namespace ComponentSampling.PaidVertices

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} (radius : ParameterRadius retained movementStart)
  (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)
  {fineDepth spatialDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine} {intervals : List Subdivision.ParameterEdge}
  (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
  (additional : Nat) (depthRead : depth radius branch vertices = spatialDepth + additional)
  (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) spatialDepth sheet intervals)
  (index : Fin word.edges.length)
  (clock : Fin (Subdivision.dyadicTargets additional .first .last).length)

/-- The actual paid target parameter is the original signed fine child's affine parameter.

The outer index reads the child interval from the retained subdivision.
The inner index reads the normalized target in that child's exact paid
block. This includes the interior clock values at positive additional depth.
-/
public theorem refinedTarget_parameter
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {initial requested : Nat} (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius)
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    {fineDepth spatialDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
    {fineExteriors : Exteriors fine} {intervals : List Subdivision.ParameterEdge}
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (additional : Nat) (depthRead : depth radius branch vertices = spatialDepth + additional)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) spatialDepth sheet intervals)
    (index : Fin word.edges.length)
    (clock : Fin (Subdivision.dyadicTargets additional .first .last).length) :
    let localClock := (Subdivision.dyadicTargets additional .first .last).get clock
    let target := refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
      (Fin.cast word.intervals_length index) clock
    ((targets radius branch vertices).get target).parameter =
      word.localParameter index localClock.parameter := by
  let localClock := (Subdivision.dyadicTargets additional .first .last).get clock
  let child := Fin.cast word.intervals_length index
  let interval := intervals.get child
  have read := congrArg Subdivision.Endpoint.parameter
    (refinedTarget_eq radius branch vertices intervals intervalsRead additional depthRead child clock)
  exact read.trans ((interval.interpolate_parameter localClock.parameter localClock.inside).trans (by
    change (1 - localClock.parameter) * interval.left.parameter + localClock.parameter * interval.right.parameter =
      interval.left.parameter + localClock.parameter * (interval.right.parameter - interval.left.parameter)
    ring1))

/-- Compare the bounded paid target's original images with the fine child's signed programs at that actual clock.

The point is read from the original paid target product. The fine samples
belong to the same retained subdivision child and propagated sheet.
-/
public def refinedTargetImages (retains : Retains saved.meshes.refined fine)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : let localClock := (Subdivision.dyadicTargets additional .first .last).get clock
      EdgeBank.Entry.SignedSamples
        ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
          (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor fineDepth)
        (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
        (word.selected index).1 (word.selected_member index) fineCoordinates (word.selected index).2
        (word.incoming index) localClock.parameter localClock.inside) :
    let localClock := (Subdivision.dyadicTargets additional .first .last).get clock
    let selected := targetPoint radius branch vertices
      (refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
        (Fin.cast word.intervals_length index) clock)
    let childInside := EdgeBank.Entry.orientedTime_inside (word.selected index).2 localClock.inside
    NamedEquivalent selected.image.1.name
      (EdgeBank.Entry.Samples.input (inside := childInside) fineReadings).toApproximation.toNamed ×
    NamedEquivalent selected.image.2.name
      (EdgeBank.Entry.Samples.value (inside := childInside) fineReadings).name := by
  let localClock := (Subdivision.dyadicTargets additional .first .last).get clock
  let target := refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
    (Fin.cast word.intervals_length index) clock
  let selected := targetPoint radius branch vertices target
  exact selected.fineImageAgreement word retains index localClock.parameter localClock.inside
    (refinedTarget_parameter radius branch vertices intervalsRead additional depthRead word index clock)
    anchor fineCoordinates fineReadings

end ComponentSampling.PaidVertices
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
