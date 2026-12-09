module

import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.Terminal
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Suffix
public import Purelib.Approximation.Gaussian.Provenance.Power
public import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport.Named
import Purelib.Data.Gaussian.Norm.Basic

/-! # The selected carried product and its same retained suffix terminal fibre -/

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
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.RootContinuation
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

/-- The same selected original reference fibre and its complete paid terminal column. -/
@[expose] public def LocalizedSuffixColumn (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    {depth : Nat} (word : ClockWord depth) (product : CoherentNamed) : Type _ :=
  let parameter := reference.suffixParameterAt row ordinal Subdivision.Endpoint.last
  (terminal : PointFibre radial.budget (parameter Subdivision.Endpoint.last)) ×
    RootOwnerFrames.NameSelection
      (fun label => (terminal.fibre.preparedCache label).approximation.val.toNamed) product.name ×
    {value : Column radial.budget depth parameter //
      HEq (value word word.first) (radial.perimeter.rows.get (bottomRightIndex row)).targetLastFibre ∧
      HEq (value word word.last) terminal}

/-- Localize the carried product in the same complete canonical fibre that builds the original terminal column.

The original endpoint coefficient determines one saved localization and
the budget fibre built from it. The supplied power equation identifies
the carried product in that fibre's prepared root bank. The column then
reuses this complete reference fibre and the original native endpoint.
-/
public def prepareSuffixLocalizedColumn (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    {depth : Nat} (word : ClockWord depth) (two : 2 ≤ payments.bank.degree.val.value)
    (product : CoherentNamed) (equation : PowerIdentity product payments.bank.degree.val.value
      (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last Subdivision.Endpoint.last)) :
    reference.LocalizedSuffixColumn row ordinal word product := by
  let last := Subdivision.Endpoint.last
  let parameter := reference.suffixParameterAt row ordinal last last
  let paid := reference.suffixParameter_bounds row ordinal last last
  have positive : 0 < normSq parameter :=
    ((congrArg (fun value => 0 < value) radial.budget.lower_eq).mp radial.budget.lower_positive).trans_le paid.1
  have nonzero : parameter ≠ 0 := by
    intro zero
    have scalar := (congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero
    exact (positive.trans_eq scalar).2 (Rat.Fraction.Order.Basic.le_refl 0)
  let selected := ParameterBudget.FibreAt.prepareNamed radial.budget parameter paid.1 paid.2 nonzero two
    product equation
  let terminal := PointFibre.ofFibre radial.budget parameter paid.1 selected.1
  exact ⟨terminal, selected.2, reference.prepareSuffixColumnWithTerminal row ordinal word terminal⟩

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
