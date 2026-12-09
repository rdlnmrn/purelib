module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives

/-! # Certified period sources of one retained moving infinity disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace DiskRimPreparation

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates products} {retained : ReciprocalPreparation charts rows start}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
  {chart : Fin products.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart}

variable {observationClock modelClock : Nat → Nat}
  (saved : (stage : Nat) → retained.DiskRimPreparation chart disk rim (observationClock stage) (modelClock stage))

/-- A moving source program reading the original directed corners of the same staged disk.

The stored model has zero cell allowance and its sample is the signed
difference in the retained stage's original corner table.
-/
public abbrev PeriodSource (edge : SourceEdge disk.1.length) :=
  { program : RefinementProgram // ∀ stage, (program.model stage).aggregateAllowance = 0 ∧
    (program.model stage).integralSample = edge.increment (saved stage).2.2.2.val }

/-- Prepare the exact existing moving source program and retain both period readbacks. -/
public def preparePeriodSource (zero : retained.Mixed chart 0)
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (edge : SourceEdge disk.1.length) : PeriodSource saved edge :=
  ⟨prepareMovingSourceRefinement zero observationFloor modelFloor observationOrdered saved edge,
    fun stage => ⟨prepareMovingSourceRefinement_allowance
        zero observationFloor modelFloor observationOrdered saved edge stage,
      prepareMovingSourceRefinement_sample zero observationFloor modelFloor observationOrdered saved edge stage⟩⟩

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
