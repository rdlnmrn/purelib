module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Parameter
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip
import Purelib.Data.Gaussian.Norm.Basic

/-! # Retained bottom-right clocks pay the first moving reference edge -/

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
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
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

/-- The original bottom-right occurrence pays the moving-reference comparison throughout its clock square. -/
public theorem movingParameter_bounds (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (time mix : Subdivision.Endpoint) :
    radial.reflection.floor ≤ normSq (reference.movingParameterAt row time mix) ∧
      normSq (reference.movingParameterAt row time mix) ≤ radial.budget.upper := by
  let index := bottomRightIndex row
  let physical := radial.perimeter.rows.get index
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let moving : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let width := 2 ^ saved.meshes.refined.depth
  let source := ReciprocalReflection.sourceAt index
  let coordinate := saved.sources.coordinate width rfl source
  have below := bottomIndex_lt row (Fin.last (bottomRightIndex row).val)
  have bounds := physical.target_native_reversed_lower_clock_bounds width rfl coordinate.1 coordinate.2
    (saved.sources.sourceIndex_coordinate width rfl source).symm
    (saved.sources.coordinate_bottom_of_lt width rfl source below)
    prepared.components.loop lower suffix reference.index.val reference.edge.val reference.edge.property
    reference.inverse.val reference.inverse.property reference.delta.val reference.delta.property
    native moving time mix
  exact ⟨bounds.1, bounds.2.trans_eq radial.budget.upper_eq.symm⟩

/-- The same prepared depth pays the first moving reference edge on the retained mixing word.

The saved comparison coefficient bounds the two independent clock edges.
The native clock stays at the paid bottom-right endpoint while the first
original reversed reference edge traverses its complete unit clock.
-/
public theorem movingParameter_cellSmall (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart : Nat} (strip : reference.Strip row searchStart) :
    FibreGrid.CellSmall radial.budget strip.depth.val (reference.movingParameterAt row) := by
  let last := Fin.last (bottomRightIndex row).val
  let index := bottomRightIndex row
  let physical := radial.perimeter.rows.get index
  let scale := radial.scales.get index
  let edge := reference.edge.val
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let moving : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  have chordBound {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (Affine.line edge.2 (edge.1 - edge.2) time) ≤ 1 :=
    Eq.mpr (congrArg (fun chord : Canonical × Canonical =>
      normSq (Affine.line chord.2 (chord.1 - chord.2) time) ≤ 1) reference.edge.property)
      (lower.toEnd_reversed_chord_norm_le suffix reference.index.val inside)
  exact physical.comparisonParameterWithClocks_cell_small scale.val scale.property edge.2 edge.1
    reference.inverse.val reference.delta.val reference.inverse.property reference.delta.property
    chordBound native moving (strip.clocks.get last) strip.depth.val (strip.depth.property.2 last)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
