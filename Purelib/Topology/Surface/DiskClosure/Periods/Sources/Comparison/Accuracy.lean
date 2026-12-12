module

public import Purelib.Topology.Surface.DiskClosure.Periods.Sources.Comparison

/-! # The costed comparison of retained chart names with the original sewn basis -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open NativePath (ChartSourceFamily)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianMatrix)
open Purelib.Approximation.Matrix.Operational.Named (NamedMatrix sampledMatrix)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open SewnEnergyBoundary (namedMatrixComparisonScale sampleClosedCutMatrices
  sampleClosedCutMatrices_named_at_selection)
open SewnEnergyCombination (EnergySurfaces)
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (ContactBank)
open SewnPrimitiveRefinement (ContactRates)

namespace ChartSourceNamedPeriods

/-- The retained finite and named A/B matrices meet the same requested accuracy.

The saved basis samples use the original attached stage corners. The
selection uses the cached models, signed weights, and chord amplifications.
-/
public theorem sample_at_selection
    {vertices finiteVertices sourceCount capCount diskCount size : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    {finite : FamilyPreparation surface embed selected remaining capCount triangles}
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    {closed : DiskClosure finite.attachment.indexed.triangulation words}
    {ordinary : Fin size → ChartSourceFamily sourceCount}
    {branch : Fin size → (row : Fin capCount) → ChartSourceFamily (triangles row).length}
    {disks : Fin size → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length}
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    {polygon : SewingConnected.SewingForest.SinglePolygon forest}
    {cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor}
    {dimension : cycles.2.1.2.pivots.length = size}
    (amplifications : ChartPeriodAmplifications cycles)
    {contacts : ContactBank polygon.patch.assembly}
    (rates : ∀ basis, ContactRates contacts (fun stage => chartBasisCornerValues finite closed ordinary branch disks
      stage basis))
    (named : ChartSourceNamedPeriods finite closed ordinary branch disks polygon cycles dimension)
    {floor stage : Nat} {requested : Rational}
    {localValues : Fin size → Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    (surfaces : EnergySurfaces polygon.patch localValues)
    (readback : ∀ basis source, localValues basis source =
      chartBasisCornerValues finite closed ordinary branch disks stage basis source)
    (selection : Search.Selection (namedMatrixComparisonScale cycles named.weights.val named.models.val
      (chartBasisJumpScales amplifications rates)) floor requested)
    (later : selection.stage ≤ stage)
    (finiteMatrices : GaussianMatrix size × GaussianMatrix size)
    (finiteRead : finiteMatrices = sampleClosedCutMatrices surfaces cycles dimension)
    (basis cycle : Fin size) :
    let names := named.names.val
    normSq (finiteMatrices.1 basis cycle - sampledMatrix names.1 stage basis cycle) < requested ∧
      normSq (finiteMatrices.2 basis cycle - sampledMatrix names.2 stage basis cycle) < requested := by
  let sample := surfaces.get basis
  have paid (chord : Fin cycles.1.word.alphabet.count) :=
    chord_jump_quarter (finite := finite) (closed := closed) (ordinary := ordinary)
      (branch := branch) (disks := disks) (polygon := polygon) (cycles := cycles)
      (dimension := dimension) (contacts := contacts) (localValues := localValues basis)
      amplifications rates named stage sample basis chord (readback basis)
  have comparison := sampleClosedCutMatrices_named_at_selection (patch := polygon.patch) (dimension := size)
    (localValues := localValues) (floor := floor) (stage := stage) (requested := requested) surfaces cycles dimension
    named.weights.val named.models.val (chartBasisJumpScales amplifications rates) selection later basis cycle paid
  let accuracy (finite : GaussianMatrix size × GaussianMatrix size) (names : NamedMatrix size × NamedMatrix size) :=
    normSq (finite.1 basis cycle - sampledMatrix names.1 stage basis cycle) < requested ∧
      normSq (finite.2 basis cycle - sampledMatrix names.2 stage basis cycle) < requested
  exact Eq.mpr (congrArg₂ accuracy finiteRead named.names.property) comparison

end ChartSourceNamedPeriods
end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
