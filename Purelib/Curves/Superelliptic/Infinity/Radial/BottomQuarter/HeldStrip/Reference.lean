module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Rows
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.PointFibre
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Constant
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Data.Gaussian.Norm.Basic

/-! # The held reference action of each original bottom comparison row -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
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
  {reference : radial.HeldSuffixReference lower suffix}

/-- The same saved last mixing position retains its complete column read across equal words. -/
private theorem column_last_data {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget floor ceiling degree} {depth : Nat} {value : Subdivision.Endpoint → Canonical}
    (column : Column budget depth value) {a b : ClockWord depth} (same : a = b) :
    (column a a.last).data = (column b b.last).data := by
  cases same
  rfl

/-- A constant trace retains its same original end fibre after its endpoint index is transported. -/
private theorem constant_end_original {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget floor ceiling degree} {point : Canonical}
    {paid : ∀ time : Rational, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq point}
    {start : Subdivision.Endpoint} {first : ParameterBudget.Fibre budget (fun _ => point) paid start}
    (trace : ParameterBudget.Trace budget (fun _ => point) paid start first)
    (finish : Subdivision.Endpoint) (same : trace.endpoint = finish) :
    (trace.fibreAt finish same).original = trace.lastFibre.original := by
  cases same
  rfl

/-- The actual upper row fixes the original reflected anchor's label while the reference clock is held.

All intermediate moves remain the original prepared grid moves. Both
complete endpoint fibres read the same retained reflected anchor, and the
actual clocked upper programme is constant across the original native row.
-/
public theorem row_reference_fixed (index : Fin saved.sources.keys.length) {searchStart depth : Nat}
    (clocks : reference.RowClocks index searchStart) (searchLater : clocks.stage ≤ depth)
    {word : ClockWord depth} {parts : FibreGrid.ClockEdges depth} {left : reference.StartColumn index word}
    {right : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word}
    {first : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) left.val}
    {last : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) right.val}
    (savedRow : reference.PreparedRow index word parts left right first last)
    (label : Fin payments.bank.degree.val.value) :
    (savedRow.2.val.row savedRow.2.val.original.word.last).forward label = label := by
  let anchorIndex : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let anchorRow := radial.perimeter.rows.get anchorIndex
  let anchor := anchorRow.targetFirstFibre
  let point := radial.reflection.base⁻¹
  let moves := savedRow.2.val
  let localWord := moves.original.word
  let zero := Subdivision.Endpoint.first
  let one := Subdivision.Endpoint.last
  let program := fun _ : Rational => point
  have anchorRead : anchorRow.2.val.program 0 = point := anchorRow.targetFirst_anchor (Fin.ext rfl)
  have anchorPoint : anchor.point = point := anchor.point_eq.trans anchorRead
  have lowerBound : radial.reflection.floor ≤ normSq point :=
    anchor.lower_bound.trans_eq (congrArg normSq anchorPoint)
  let lower : ∀ time : Rational, 0 ≤ time ∧ time ≤ 1 → radial.reflection.floor ≤ normSq (program time) :=
    fun _ _ => lowerBound
  have pointRead (time : Subdivision.Endpoint) :
      program time.parameter = reference.parameterAt index time (localWord.get localWord.last) :=
    ((congrArg (reference.parameterAt index time) localWord.get_last).trans
      (reference.parameterAt_anchor index time)).symm
  let paid := reference.cellSmall index clocks searchLater
  let row := FibreGrid.Moves.RowTrace.prepare moves localWord.last program pointRead lower paid
  let trace := ParameterBudget.Trace.atValues lower row.program_eq zero (row.nodes.get 0) row.actual
  have sameWord : localWord = word := (congrArg FibreGrid.word moves.original_eq).trans savedRow.1.property
  have leftRead : (left.val word word.last).data = anchor.data :=
    ReciprocalReflection.pointData_of_heq ((congrArg (reference.parameterAt index zero) word.get_last).trans
      ((reference.parameterAt_anchor index zero).trans anchorRead.symm)) _ _ left.property.2
  have rightRead : (right.val word word.last).data = anchor.data :=
    ReciprocalReflection.pointData_of_heq ((congrArg (reference.parameterAt index one) word.get_last).trans
      ((reference.parameterAt_anchor index one).trans anchorRead.symm)) _ _ right.property.2
  have rawSource := (FibreGrid.Moves.RowTrace.prepare_source_data moves localWord.last program pointRead lower
    paid row rfl).trans ((column_last_data left.val sameWord).trans leftRead)
  have rawTarget := (FibreGrid.Moves.RowTrace.prepare_terminal_data moves localWord.last program pointRead lower
    paid row rfl).trans ((column_last_data right.val sameWord).trans rightRead)
  have sourceOriginal := PointFibre.original_of_point_data (row.nodes.get 0) anchor rawSource
    point (row.program_eq 0) anchorPoint (lower 0 zero.inside)
  have traceEnd : trace.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint lower row.program_eq row.actual).trans row.endpoint_one
  have mapped := PointFibre.atValues_terminal_data lower row.program_eq row.actual one row.endpoint_one anchor rawTarget
  have targetOriginal := PointFibre.original_of_point_data (trace.fibreAt one traceEnd) anchor mapped
    point rfl anchorPoint (lower 0 zero.inside)
  have retags := ParameterBudget.FibreAt.atValue_original (trace.fibreAt one traceEnd) point rfl (lower 0 zero.inside)
  have same := sourceOriginal.trans (retags.symm.trans targetOriginal).symm
  have fixed := trace.constant_matching_of_original_eq
    (same.trans (constant_end_original trace one traceEnd)) label
  exact (row.matching label).symm.trans
    ((ParameterBudget.Trace.atValues_matching lower row.program_eq row.actual label).symm.trans fixed)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
