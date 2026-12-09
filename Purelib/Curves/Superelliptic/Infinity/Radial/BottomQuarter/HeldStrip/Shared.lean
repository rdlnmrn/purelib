module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Columns
public import Purelib.Data.Fin.Cyclic.Successor

/-! # Exact reuse of a held-reference column at adjacent original bottom rows -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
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

/-- Complete equal numerical tuples identify the two indexed point fibres. -/
private theorem heq_of_pointData {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget floor ceiling degree} {a b : Canonical} (first : PointFibre budget a)
    (last : PointFibre budget b) (same : first.data = last.data) : HEq first last := by
  rcases first with ⟨⟨firstPoint, firstRead⟩, firstPaid, firstFibre⟩
  rcases last with ⟨⟨lastPoint, lastRead⟩, lastPaid, lastFibre⟩
  cases firstRead
  cases lastRead
  have points : a = b := congrArg Sigma.fst same
  cases points
  have fibres : firstFibre = lastFibre := ParameterBudget.FibreAt.eq_of_packed_data firstFibre lastFibre same
  cases fibres
  rfl

/-- The left boundary at an actual held-reference row with both original endpoint owners. -/
@[expose] public def StartColumn (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth) : Type _ :=
  {column : Column radial.budget depth (reference.parameterAt index Subdivision.Endpoint.first) //
    HEq (column word word.first) (radial.perimeter.rows.get index).targetFirstFibre ∧
      HEq (column word word.last) (radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩).targetFirstFibre}

/-- Retag a right boundary at the actual next original row with the reference clock held. -/
@[expose] public def adjacentValue (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth)
    (finished : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word) :
    Column radial.budget depth
      (reference.parameterAt (cyclicSuccessor saved.sources.keys_positive index) Subdivision.Endpoint.first) :=
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  radial.perimeter.clockedAdjacentColumn index reference.edge.val reference.inverse.val reference.delta.val
    native native held held ⟨rfl, rfl⟩ rfl finished.val

/-- The next left boundary retains both complete actual endpoint fibres. -/
public theorem adjacentValue_endpoints (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth)
    (finished : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word) :
    let next := cyclicSuccessor saved.sources.keys_positive index
    let column := reference.adjacentValue index word finished
    HEq (column word word.first) (radial.perimeter.rows.get next).targetFirstFibre ∧
      HEq (column word word.last) (radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩).targetFirstFibre := by
  let next := cyclicSuccessor saved.sources.keys_positive index
  let actual := radial.perimeter
  let edge := reference.edge.val
  let inverse := reference.inverse.val
  let delta := reference.delta.val
  let native : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.last⟩
  let held : Subdivision.ParameterEdge := ⟨Subdivision.Endpoint.first, Subdivision.Endpoint.first⟩
  let column := reference.adjacentValue index word finished
  have shared := heq_of_pointData (actual.rows.get index).targetLastFibre (actual.rows.get next).targetFirstFibre
    (actual.target_adjacent_data index)
  have read (mix : Fin word.val.length) : HEq (column word mix) (finished.val word mix) :=
    actual.clockedAdjacentColumn_data index edge inverse delta native native held held
      ⟨rfl, rfl⟩ rfl finished.val word mix
  exact ⟨(read word.first).trans (finished.property.1.trans shared), (read word.last).trans finished.property.2⟩

/-- Reuse the whole right boundary at the following actual native row.

The physical successor advances through the original saved rows. The
reference clock remains at the same retained first suffix endpoint, so
both complete indexed columns agree at every supplied mixing clock.
-/
@[expose] public def adjacentColumn (reference : radial.HeldSuffixReference lower suffix)
    (index : Fin saved.sources.keys.length) {depth : Nat} (word : ClockWord depth)
    (finished : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word) :
    reference.StartColumn (cyclicSuccessor saved.sources.keys_positive index) word :=
  ⟨reference.adjacentValue index word finished, reference.adjacentValue_endpoints index word finished⟩

/-- The first left column retains the complete actual initial reflected fibre on both boundaries. -/
@[expose] public def initialColumn (reference : radial.HeldSuffixReference lower suffix) {depth : Nat}
    (word : ClockWord depth) : reference.StartColumn ⟨0, saved.sources.keys_positive⟩ word :=
  ⟨reference.firstColumn, reference.firstColumn_data word word.first, reference.firstColumn_data word word.last⟩

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
