module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Columns
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order

/-! # Exact comparison clock payments for the entire original reversed reference word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

open Purelib
open Purelib.Data
open Purelib.Approximation.Rational.Geometric
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

/-- The retained comparison searches for every actual reversed edge at the same native bottom-right row. -/
@[expose] public def SuffixClocks (radial : Radial payments)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower)
    (row : saved.sources.BottomRightRow) (searchStart : Nat) : Type _ :=
  let index := bottomRightIndex row
  let scale := (radial.scales.get index).val
  let edges := lowerSuffixEdges lower suffix
  DependentVector fun ordinal : Fin edges.length =>
    let edge := edges.get ordinal.rev
    Search.Selection
      (radial.reflection.comparisonClockCoefficient (ReciprocalReflection.sourceAt index) scale edge.2 edge.1)
      searchStart radial.budget.bound

/-- Pay each actual reference occurrence once before constructing the held strip's common clock word. -/
public def prepareSuffixClocks (radial : Radial payments)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (suffix : Prepared.SourceOutputs.ToEnd lower)
    (row : saved.sources.BottomRightRow) (searchStart : Nat) :
    radial.SuffixClocks lower suffix row searchStart :=
  let index := bottomRightIndex row
  let scale := radial.scales.get index
  let edges := lowerSuffixEdges lower suffix
  DependentVector.ofFn fun ordinal =>
    let edge := edges.get ordinal.rev
    radial.reflection.prepareComparisonClocks (ReciprocalReflection.sourceAt index) scale.val scale.property
      edge.2 edge.1 radial.budget searchStart

namespace SuffixClocks

variable {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- Raise the held strip's initial clock to pay the original reference searches. -/
@[expose] public def floor (clocks : radial.SuffixClocks lower suffix row searchStart) (stripStart : Nat) : Nat :=
  max stripStart (clocks.maximum (fun _ paid => paid.stage))

/-- The common initial clock pays the complete retained search on this original reversed occurrence. -/
public theorem stage_le_floor (clocks : radial.SuffixClocks lower suffix row searchStart) (stripStart : Nat)
    (index : Fin (lowerSuffixEdges lower suffix).length) :
    (clocks.get index).stage ≤ clocks.floor stripStart :=
  (DependentVector.get_le_maximum (fun _ paid => paid.stage) clocks index).trans
    (Nat.Order.le_max_right stripStart _)

end SuffixClocks

end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
