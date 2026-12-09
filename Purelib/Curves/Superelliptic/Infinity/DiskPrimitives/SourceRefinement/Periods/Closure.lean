module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods
public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Sources

/-! # Directed period programs of the original installed disk rows -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace DiskRimPreparation

open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates products} {retained : ReciprocalPreparation charts rows start}
  {original faceCount diskCount : Nat} {surface : Triangulation original faceCount}
  {words : Fin diskCount → List (OrientedEdge original)} {closed : DiskClosure surface words}
  {chart : Fin diskCount → Fin products.components.components.length}
  {rim : (row : Fin diskCount) → Fin (words row).length → ChartParameter retained (chart row)}
  {observationClock modelClock : Nat → Nat}

/-- Read a directed source program from the original installed disk's saved stages.

The row selects one installed disk and its original reciprocal chart. Both
corner slots and the face index belong to that row. A model reads only
that row's observations, and its exact sample uses the same corner table.
-/
public def prepareClosurePeriodSources
    (saved : (row : Fin diskCount) → (stage : Nat) → retained.DiskRimPreparation (chart row)
      (closed.1.get row) (rim row) (observationClock stage) (modelClock stage))
    (zero : (row : Fin diskCount) → retained.Mixed (chart row) 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (row : Fin diskCount) (edge : SourceEdge (closed.1.get row).1.length) : PeriodSource (saved row) edge :=
  preparePeriodSource (saved row) (zero row) observationFloor modelFloor observationOrdered edge

/-- Use the exact saved moving disk stages as the source family of its original installed row. -/
@[expose] public def prepareClosureChartSources
    (saved : (row : Fin diskCount) → (stage : Nat) → retained.DiskRimPreparation (chart row)
      (closed.1.get row) (rim row) (observationClock stage) (modelClock stage))
    (zero : (row : Fin diskCount) → retained.Mixed (chart row) 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (row : Fin diskCount) : ChartSourceFamily (closed.1.get row).1.length :=
  ⟨fun stage => (saved row stage).2.2.2.val,
    prepareClosurePeriodSources saved zero observationFloor modelFloor observationOrdered row⟩

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
