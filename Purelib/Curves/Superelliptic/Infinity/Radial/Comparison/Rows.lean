module

import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.PointFibre
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport.Refinement
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Infinity.Radial.SeedFrames
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.QMatching
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.QOriginals
import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Transport
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word

/-!
# Comparing each retained radial row with its original physical sheet

The original bank frames and dyadic target words identify the common
radial row action at each physical source. The ordered list of those
actions identifies the retained bottom perimeter at the original anchors.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment.PointFibre (original_of_point_data)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

/-- The same retained radial budget bounds the original reciprocal source programme from below.

The bound reads the zero-mix endpoint of the original reflection. Its
point equation keeps the actual signed source occurrence and parameter
programme; no fibre, point or bound is prepared here.
-/
private theorem row_lower
    (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (index : Fin saved.sources.keys.length) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    radial.reflection.floor ≤
      normSq (((saved.occurrences.get (ReciprocalReflection.sourceAt index)).point time)⁻¹) :=
  (radial.reflection.bounds (ReciprocalReflection.sourceAt index) inside
    (by constructor <;> decide)).1.trans_eq
      (congrArg normSq (radial.reflection.source (ReciprocalReflection.sourceAt index) time))

/-- The original bank-frame readbacks of the same retained radial source row.

Both endpoints come from this row's whole original seed data after the
same pointwise parameter retag. The source retains the current bank
frame and the terminal retains its cyclic successor, independently of
any physical sheet, component payment, q transport or native label.
-/
private def RowOriginals
    (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (index : Fin saved.sources.keys.length) : Prop :=
  let source := ReciprocalReflection.sourceAt index
  let zero : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let one : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let coarseLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
  let fineLower := row_lower payments radial index
  let row := (radial.perimeter.rows.get index).1.val
  let fine := ParameterBudget.Trace.atValues fineLower row.program_eq zero (row.nodes.get 0) row.actual
  let fineEnd : fine.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint fineLower row.program_eq row.actual).trans row.endpoint_one
  let fineTerminal := fine.fibreAt one fineEnd
  ((ParameterBudget.FibreAt.atValue (row.nodes.get 0) (canonical 0)
      (row.program_eq 0) (fineLower 0 (by constructor <;> decide))).original =
    (ParameterBudget.FibreAt.atValue (payments.bank.get index).1 (canonical 0)
      (congrArg (fun point : Canonical => point⁻¹)
        (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source))
      (coarseLower 0 (by constructor <;> decide))).original) ∧
  fineTerminal.original =
    (ParameterBudget.FibreAt.atValue (payments.bank.get next).1 (canonical 1)
      (congrArg (fun point : Canonical => point⁻¹)
        (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained payments.bank source))
      (coarseLower 1 (by constructor <;> decide))).original

/-- The same retained radial seeds derive both original endpoint-frame readbacks.

Whole source and terminal data identify the saved first fibres. Their
original seed equations then retag those identical bank realizations;
only the existing scalar and packed-data laws are composed.
-/
private theorem row_originals
    (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (index : Fin saved.sources.keys.length) : RowOriginals payments radial index := by
  let source := ReciprocalReflection.sourceAt index
  let zero : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let one : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let coarseLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
  let fineLower := row_lower payments radial index
  let row := (radial.perimeter.rows.get index).1.val
  let fine := ParameterBudget.Trace.atValues fineLower row.program_eq zero (row.nodes.get 0) row.actual
  let fineEnd : fine.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint fineLower row.program_eq row.actual).trans row.endpoint_one
  let reflection := radial.reflection
  let budget := radial.budget
  have sourceData := radial.perimeter.source_data index
  have fineSource := original_of_point_data (row.nodes.get 0) (radial.first.get index) sourceData
    (canonical 0) (row.program_eq 0) (radial.first.get index).point_eq
    (fineLower 0 (by constructor <;> decide))
  have rawSource := radial.seed_original index (canonical 0)
    (congrArg (fun point : Canonical => point⁻¹)
      (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source))
    (radial.first.get index).point_eq (fineLower 0 (by constructor <;> decide))
  have fineSourceOriginal :
      (ParameterBudget.FibreAt.atValue (row.nodes.get 0) (canonical 0)
        (row.program_eq 0) (fineLower 0 (by constructor <;> decide))).original =
      (ParameterBudget.FibreAt.atValue (payments.bank.get index).1 (canonical 0)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source))
        (coarseLower 0 (by constructor <;> decide))).original :=
    fineSource.trans rawSource
  let fineTerminal := fine.fibreAt one fineEnd
  have fineTargetData :
      (⟨canonical 1, fineLower 1 (by constructor <;> decide), fineTerminal⟩ :
        (point : Canonical) × PSigma fun paid : reflection.floor ≤ normSq point =>
          ParameterBudget.FibreAt budget point paid) = (radial.first.get next).data :=
    HomotopyPayment.PointFibre.atValues_terminal_data fineLower row.program_eq row.actual
      one row.endpoint_one (radial.first.get next) (radial.perimeter.terminal_data index)
  have seedTargetRead : (radial.first.get next).point = canonical 1 :=
    (congrArg Sigma.fst fineTargetData).symm
  have fineTarget := original_of_point_data fineTerminal (radial.first.get next) fineTargetData
    (canonical 1) rfl seedTargetRead (fineLower 1 (by constructor <;> decide))
  have rawTarget := radial.seed_original next (canonical 1)
    (congrArg (fun point : Canonical => point⁻¹)
      (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained payments.bank source))
    seedTargetRead (fineLower 1 (by constructor <;> decide))
  have fineTargetOriginal : fineTerminal.original =
      (ParameterBudget.FibreAt.atValue (payments.bank.get next).1 (canonical 1)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained payments.bank source))
        (coarseLower 1 (by constructor <;> decide))).original :=
    (ParameterBudget.FibreAt.atValue_original fineTerminal (canonical 1) rfl
      (fineLower 1 (by constructor <;> decide))).symm.trans (fineTarget.trans rawTarget)
  exact ⟨fineSourceOriginal, fineTargetOriginal⟩

/-- Every actual physical sheet's saved q action agrees with the common radial bottom row.

The actual new depth refines the original selected q depth. Both old q
endpoint frames come from that sheet's complete retained headers; both
new radial endpoint frames come from the same actual global ParameterRows.
Pointwise scalar retagging preserves the whole traces and matching values.
The original independent-budget refined-trace theorem then compares them,
including genuine degree one, without an agreement premise.
-/
private theorem source_matching_at_node
    (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (index : Fin saved.sources.keys.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get (ReciprocalReflection.sourceAt index)))
    (sheet : Fin sheets)
    (node : SourceVertexPayments saved payments.branch (ReciprocalReflection.sourceAt index)
      coordinates sheet initial requested payments.bank)
    (later : ComponentSampling.PaidVertices.depth saved.radius payments.branch node.values ≤ radial.perimeter.depth)
    (label : Fin payments.bank.degree.val.value) :
    (radial.perimeter.sourceMatching index).forward label = node.qMatching.forward label := by
  let source := ReciprocalReflection.sourceAt index
  have originals : SourceVertexPayments.QOriginals node := SourceVertexPayments.qOriginals node
  let vertices := node.values
  let q : ComponentSampling.PaidVertices.Transport saved.radius payments.branch vertices :=
    ComponentSampling.PaidVertices.transport saved.radius payments.branch vertices
  let zero : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let one : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let reflection := radial.reflection
  let budget := radial.budget
  let fineLower := row_lower payments radial index
  have rowOriginals : RowOriginals payments radial index := row_originals payments radial index
  have fineUpper (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (canonical time) ≤ budget.upper :=
    ((congrArg normSq (reflection.source source time)).symm.trans_le
      (reflection.bounds source inside (by constructor <;> decide)).2).trans_eq budget.upper_eq.symm
  let row := (radial.perimeter.rows.get index).1.val
  let oldDepth := ComponentSampling.PaidVertices.depth saved.radius payments.branch vertices
  have depthLater : oldDepth ≤ radial.perimeter.depth := later
  let additional := radial.perimeter.depth - oldDepth
  have depthRead : oldDepth + additional = radial.perimeter.depth :=
    (Nat.add_comm oldDepth additional).trans (Nat.sub_add_cancel depthLater)
  let coarseTargets := ComponentSampling.PaidVertices.targets saved.radius payments.branch vertices
  have coarseWord : coarseTargets = Subdivision.dyadicTargets oldDepth zero one :=
    ComponentSampling.PaidVertices.targets_dyadic saved.radius payments.branch vertices
  have fineWord : row.actual.targets = Subdivision.dyadicTargets radial.perimeter.depth zero one :=
    row.targets_dyadic
  have edgesRead := (congrArg (Subdivision.parameterEdgesFrom zero) coarseWord).trans
    (Subdivision.parameterEdgesFrom_dyadicTargets oldDepth zero one)
  have word : row.actual.targets = (Subdivision.parameterEdgesFrom zero coarseTargets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right) :=
    fineWord.trans ((congrArg (fun depth => Subdivision.dyadicTargets depth zero one) depthRead.symm).trans
      ((Subdivision.dyadicTargets_refine oldDepth additional zero one).trans
        (congrArg (fun parts : List Subdivision.ParameterEdge => parts.flatMap
          (fun edge => Subdivision.dyadicTargets additional edge.left edge.right)) edgesRead.symm)))
  exact ComponentPoint.ParameterTransport.matching_refinedTargets payments.bank
    (ComponentSampling.PaidVertices.degree_read saved.radius payments.branch vertices) q originals
    budget row.program_eq fineLower (row.nodes.get 0) row.actual row.endpoint_one fineUpper
    additional word rowOriginals.1 rowOriginals.2 label

/-- The original source-payment cache internally pays the comparison at every retained physical sheet. -/
public theorem source_matching (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (index : Fin saved.sources.keys.length) (sheet : Fin sheets) (label : Fin payments.bank.degree.val.value) :
    (radial.perimeter.sourceMatching index).forward label = (payments.qMatching index sheet).forward label := by
  let source := ReciprocalReflection.sourceAt index
  let node := (payments.get source).2.get sheet
  have later := (radial.required_lower index sheet).trans (radial.perimeter.depth_lower index).2
  exact source_matching_at_node payments radial index (payments.get source).1 sheet node later label

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
