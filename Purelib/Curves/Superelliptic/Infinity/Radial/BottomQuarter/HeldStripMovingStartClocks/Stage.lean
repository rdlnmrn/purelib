module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Clocks
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Preparation
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Suffix
import Purelib.Data.Gaussian.Norm.Basic

/-! # The held strip pays every actual moving reference cell on the same depth -/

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

/-- The shared held-strip depth pays the original bounded search of every actual reference occurrence. -/
public theorem prepareStrip_suffix_stage (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart : Nat}
    (clocks : radial.SuffixClocks lower suffix row searchStart) (stripStart : Nat)
    (index : Fin (lowerSuffixEdges lower suffix).length) :
    let strip := reference.prepareStrip row (clocks.floor stripStart)
    (clocks.get index).stage ≤ strip.depth.val := by
  let strip := reference.prepareStrip row (clocks.floor stripStart)
  let first := strip.clocks.get 0
  exact (clocks.stage_le_floor stripStart index).trans (first.lower.trans (strip.depth.property.2 0))

/-- Every original moving reference cell is paid at the same prepared held-strip depth.

Its own retained ordinal supplies the exact direction and comparison
coefficient. The native endpoint, reciprocal factor and mixing word
remain the ones from the same supplied reference and held strip.
-/
public theorem prepareStrip_suffix_cellSmall (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart : Nat}
    (clocks : radial.SuffixClocks lower suffix row searchStart) (stripStart : Nat)
    (ordinal : Fin (lowerSuffixEdges lower suffix).length) :
    let strip := reference.prepareStrip row (clocks.floor stripStart)
    FibreGrid.CellSmall radial.budget strip.depth.val (reference.suffixParameterAt row ordinal) := by
  let strip := reference.prepareStrip row (clocks.floor stripStart)
  let nativeIndex := bottomRightIndex row
  let native := radial.perimeter.rows.get nativeIndex
  let scale := radial.scales.get nativeIndex
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let nativeClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.last, Subdivision.Endpoint.last⟩
  let circuitClock : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  have chordBound {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (Affine.line edge.2 (edge.1 - edge.2) time) ≤ 1 :=
    lower.toEnd_reversed_chord_norm_le suffix ordinal inside
  exact native.comparisonParameterWithClocks_cell_small scale.val scale.property edge.2 edge.1
    reference.inverse.val (edge.1 - edge.2) reference.inverse.property rfl chordBound
    nativeClock circuitClock (clocks.get ordinal) strip.depth.val
    (reference.prepareStrip_suffix_stage row clocks stripStart ordinal)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
