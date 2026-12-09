module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Grid
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Clocks

/-! # Directed moves of the paid original moving reference grid -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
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

/-- Use the same saved directed boundary moves for one original comparison grid.

The cell payment covers its actual parameters on the common word. Both
input move columns are retained in the grid's original presentation, and
their complete ordered forward actions are read from the emitted moves.
-/
public def prepareSuffixMoves (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    {depth : Nat} (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    {first : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)}
    {last : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last)}
    (grid : {value : FibreGrid radial.budget depth (reference.suffixParameterAt row ordinal) first last //
      value.word = word})
    (firstMoves : FibreGrid.ColumnMoves word parts (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)
      first)
    (lastMoves : FibreGrid.ColumnMoves word parts (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last)
      last)
    {searchStart : Nat} (clocks : radial.SuffixClocks lower suffix row searchStart)
    (later : (clocks.get ordinal).stage ≤ depth) :
    {value : FibreGrid.Moves grid.val //
      (∀ label, (value.column value.original.word.first).forward label =
        (FibreGrid.ColumnMoves.matching word parts firstMoves).forward label) ∧
      (∀ label, (value.column value.original.word.last).forward label =
        (FibreGrid.ColumnMoves.matching word parts lastMoves).forward label)} :=
  let index := bottomRightIndex row
  let physical := radial.perimeter.rows.get index
  let scale := radial.scales.get index
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let circuit : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  physical.prepareClockedBottomComparisonMoves scale.val scale.property prepared.components.loop lower
    suffix ordinal edge rfl reference.inverse.val reference.inverse.property (edge.1 - edge.2) rfl
    native circuit (clocks.get ordinal) later word first last grid.val grid.property parts firstMoves lastMoves

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
