module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Action
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.PointFibre
import Purelib.RootIsolation.Power.Frame.TraceComparison.Refinement
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Gaussian.Norm.Basic

/-! # Read the actual reflected target action from the held bottom comparison strip -/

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

/-- The same saved left mixing position retains its complete column read across equal words. -/
private theorem column_first_data {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget floor ceiling degree} {depth : Nat} {value : Subdivision.Endpoint → Canonical}
    (column : Column budget depth value) {a b : ClockWord depth} (same : a = b) :
    (column a a.first).data = (column b b.first).data := by
  cases same
  rfl

/-- The finer actual lower row has exactly the reflected target action already paid on this native occurrence.

The finer word refines the original dyadic word. At both ends its
complete fibres come from the same original reflected target row, even
though the corresponding columns also retain the held reference fibre.
-/
public theorem row_matching (index : Fin saved.sources.keys.length) {searchStart depth : Nat}
    (clocks : reference.RowClocks index searchStart) (searchLater : clocks.stage ≤ depth)
    (later : radial.perimeter.depth ≤ depth) {word : ClockWord depth} {parts : FibreGrid.ClockEdges depth}
    {left : reference.StartColumn index word}
    {right : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word}
    {first : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) left.val}
    {last : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) right.val}
    (savedRow : reference.PreparedRow index word parts left right first last)
    (label : Fin payments.bank.degree.val.value) :
    (savedRow.2.val.row savedRow.2.val.original.word.first).forward label =
      (radial.perimeter.targetMatching index).forward label := by
  let pair := radial.perimeter.rows.get index
  let old := pair.2.val
  let moves := savedRow.2.val
  let localWord := moves.original.word
  let zero := Subdivision.Endpoint.first
  let one := Subdivision.Endpoint.last
  let budget := radial.budget
  let program := old.program
  let lowerBound := old.parameter_lower
  let source := ReciprocalReflection.sourceAt index
  have upperBound (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) : normSq (program time) ≤ budget.upper :=
    ((congrArg normSq ((old.program_eq time).trans (radial.reflection.target source time).symm)).trans_le
      (radial.reflection.bounds source inside (by constructor <;> decide)).2).trans_eq budget.upper_eq.symm
  have pointRead (time : Subdivision.Endpoint) :
      program time.parameter = reference.parameterAt index time (localWord.get localWord.first) :=
    ((congrArg (reference.parameterAt index time) localWord.get_first).trans
      (reference.parameterAt_native index time)).symm
  let paid := reference.cellSmall index clocks searchLater
  let row := FibreGrid.Moves.RowTrace.prepare moves localWord.first program pointRead lowerBound paid
  let fine := ParameterBudget.Trace.atValues lowerBound row.program_eq zero (row.nodes.get 0) row.actual
  have sameWord : localWord = word := (congrArg FibreGrid.word moves.original_eq).trans savedRow.1.property
  have leftRead : (left.val word word.first).data = pair.targetFirstFibre.data :=
    ReciprocalReflection.pointData_of_heq ((congrArg (reference.parameterAt index zero) word.get_first).trans
      (reference.parameterAt_native index zero)) _ _ left.property.1
  have rightRead : (right.val word word.first).data = pair.targetLastFibre.data :=
    ReciprocalReflection.pointData_of_heq ((congrArg (reference.parameterAt index one) word.get_first).trans
      (reference.parameterAt_native index one)) _ _ right.property.1
  have rawSource := (FibreGrid.Moves.RowTrace.prepare_source_data moves localWord.first program pointRead lowerBound
    paid row rfl).trans ((column_first_data left.val sameWord).trans leftRead)
  have rawTarget := (FibreGrid.Moves.RowTrace.prepare_terminal_data moves localWord.first program pointRead lowerBound
    paid row rfl).trans ((column_first_data right.val sameWord).trans rightRead)
  have sourceOriginal : (old.nodes.get 0).original =
      (ParameterBudget.FibreAt.atValue (row.nodes.get 0) (program 0) (row.program_eq 0)
        (lowerBound 0 zero.inside)).original := by
    let oldStart := PointFibre.ofFibre budget (program 0) (lowerBound 0 zero.inside) (old.nodes.get 0)
    have oldData : oldStart.data = pair.targetFirstFibre.data :=
      pair.2.property.1.trans pair.targetFirstFibre_data.symm
    have same := PointFibre.original_of_point_data (row.nodes.get 0) oldStart
      (rawSource.trans oldData.symm) (program 0) (row.program_eq 0) rfl (lowerBound 0 zero.inside)
    exact (same.trans (oldStart.atValue_original (program 0) rfl (lowerBound 0 zero.inside))).symm
  have fineEnd : fine.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint lowerBound row.program_eq row.actual).trans row.endpoint_one
  have targetOriginal : (old.actual.fibreAt one old.endpoint_one).original = (fine.fibreAt one fineEnd).original := by
    have oldData := (ParameterBudget.Trace.fibreAt_data budget program lowerBound old.actual one old.endpoint_one).trans
      (pair.2.property.2.trans pair.targetLastFibre_data.symm)
    have mapped := PointFibre.atValues_terminal_data lowerBound row.program_eq row.actual
      one row.endpoint_one pair.targetLastFibre rawTarget
    have same := ParameterBudget.FibreAt.eq_of_packed_data _ _ (oldData.trans mapped.symm)
    exact congrArg ParameterBudget.FibreAt.original same
  let additional := depth - radial.perimeter.depth
  have count : radial.perimeter.depth + additional = depth :=
    (Nat.add_comm _ _).trans (Nat.sub_add_cancel later)
  have edges := (congrArg (Subdivision.parameterEdgesFrom zero) old.targets_dyadic).trans
    (Subdivision.parameterEdgesFrom_dyadicTargets radial.perimeter.depth zero one)
  have refined : fine.targets = (Subdivision.parameterEdgesFrom zero old.actual.targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right) :=
    (ParameterBudget.Trace.atValues_targets lowerBound row.program_eq row.actual).trans
      (row.targets_dyadic.trans ((congrArg (fun size => Subdivision.dyadicTargets size zero one) count.symm).trans
        ((Subdivision.dyadicTargets_refine radial.perimeter.depth additional zero one).trans
          (congrArg (fun parts : List Subdivision.ParameterEdge => parts.flatMap
            (fun edge => Subdivision.dyadicTargets additional edge.left edge.right)) edges.symm))))
  have agreement := ParameterBudget.Trace.matching_refinedTargets_of_original_at upperBound upperBound
    old.actual fine additional refined one old.endpoint_one fineEnd sourceOriginal targetOriginal label
  exact (row.matching label).symm.trans
    ((ParameterBudget.Trace.atValues_matching lowerBound row.program_eq row.actual label).symm.trans agreement)

namespace Strip

/-- The complete actual lower strip fold is the paid reflected matching through the original bottom-right occurrence. -/
public theorem matching_eq {row : saved.sources.BottomRightRow} {searchStart : Nat}
    (strip : reference.Strip row searchStart) (label : Fin payments.bank.degree.val.value) :
    strip.matching.forward label = (Fin.Bijection.along id (List.ofFn
      (fun index : Fin ((bottomRightIndex row).val + 1) => radial.perimeter.targetMatching
        (bottomIndex row index)))).forward label := by
  let act (index : Fin ((bottomRightIndex row).val + 1)) :=
    let moves := (strip.rows.get index).2.val
    moves.row moves.original.word.first
  let original := fun index : Fin ((bottomRightIndex row).val + 1) =>
    radial.perimeter.targetMatching (bottomIndex row index)
  have matchStep : ∀ index selected, (act index).forward selected = (original index).forward selected :=
    fun index selected => row_matching (bottomIndex row index) (strip.clocks.get index) (strip.depth.property.2 index)
      strip.depth.property.1 (strip.rows.get index) selected
  have same := Fin.Bijection.along_congr act original (List.ofFn id) (fun index _ => matchStep index) label
  have left := Fin.Bijection.along_map id act (List.ofFn id) label
  have right := Fin.Bijection.along_map id original (List.ofFn id) label
  rw [List.OfFn.Basic.map_ofFn] at left right
  unfold matching
  exact left.trans (same.trans right.symm)

end Strip
end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
