module

import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.ReverseLine
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.AtProgram

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.Localized
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.MovesTrace.PointFibre
public import Purelib.Approximation.Gaussian.Equivalence

/-! # The numerical row of the original paid upper reverse chord -/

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
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Data.Gaussian.Norm.Basic (normSq)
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

/-- The actual paid upper row at the original reversed affine chord. -/
@[expose] public def SuffixTrace
    (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length) {depth : Nat}
    {first : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)}
    {last : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last)}
    {grid : FibreGrid radial.budget depth (reference.suffixParameterAt row ordinal) first last}
    (moves : FibreGrid.Moves grid) : Type 2 :=
    let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
    let inverse := reference.inverse.val
    FibreGrid.Moves.RowTrace moves moves.original.word.last
      (Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse))

/-- Prepare the retained fine move row on the exact reversed upper affine polynomial.

The row consumes the original complete paid moves. Its last mix
occurrence keeps the actual reverse endpoint readings, point caches and
ordered actions of the supplied comparison grid.
-/
public def prepareSuffixReferenceTrace
    (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length) {depth : Nat}
    {first : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)}
    {last : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last)}
    {grid : FibreGrid radial.budget depth (reference.suffixParameterAt row ordinal) first last}
    (moves : FibreGrid.Moves grid)
    (paid : FibreGrid.CellSmall radial.budget depth (reference.suffixParameterAt row ordinal)) :
    reference.SuffixTrace row ordinal moves := by
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let inverse := reference.inverse.val
  let program := Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse)
  let word := moves.original.word
  have pointRead (time : Subdivision.Endpoint) :
      program time.parameter = reference.suffixParameterAt row ordinal time (word.get word.last) :=
    ((congrArg (reference.suffixParameterAt row ordinal time) word.get_last).trans
      (reference.suffixParameter_reverseLine row ordinal time)).symm
  have lowerBound (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      radial.reflection.floor ≤ normSq (program time) :=
    (reference.suffixParameter_bounds row ordinal ⟨time, inside⟩ Subdivision.Endpoint.last).1.trans_eq
      (congrArg normSq (reference.suffixParameter_reverseLine row ordinal ⟨time, inside⟩))
  exact FibreGrid.Moves.RowTrace.prepare moves word.last program pointRead lowerBound paid

/-- The original reference trace starts at its same complete source column. -/
public theorem prepareSuffixReferenceTrace_source_data
    (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length) {depth : Nat}
    {first : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)}
    {last : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last)}
    {grid : FibreGrid radial.budget depth (reference.suffixParameterAt row ordinal) first last}
    (moves : FibreGrid.Moves grid)
    (paid : FibreGrid.CellSmall radial.budget depth (reference.suffixParameterAt row ordinal)) :
    (reference.prepareSuffixReferenceTrace row ordinal moves paid).sourceData =
      (first moves.original.word moves.original.word.last).data := by
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let inverse := reference.inverse.val
  let program := Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse)
  let word := moves.original.word
  have pointRead (time : Subdivision.Endpoint) :
      program time.parameter = reference.suffixParameterAt row ordinal time (word.get word.last) :=
    ((congrArg (reference.suffixParameterAt row ordinal time) word.get_last).trans
      (reference.suffixParameter_reverseLine row ordinal time)).symm
  have lowerBound (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      radial.reflection.floor ≤ normSq (program time) :=
    (reference.suffixParameter_bounds row ordinal ⟨time, inside⟩ Subdivision.Endpoint.last).1.trans_eq
      (congrArg normSq (reference.suffixParameter_reverseLine row ordinal ⟨time, inside⟩))
  exact FibreGrid.Moves.RowTrace.prepare_source_data moves word.last program pointRead lowerBound paid
    (reference.prepareSuffixReferenceTrace row ordinal moves paid) rfl

/-- The original reference trace retains its full terminal column data. -/
public theorem prepareSuffixReferenceTrace_terminal_data
    (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length) {depth : Nat}
    {first : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)}
    {last : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last)}
    {grid : FibreGrid radial.budget depth (reference.suffixParameterAt row ordinal) first last}
    (moves : FibreGrid.Moves grid)
    (paid : FibreGrid.CellSmall radial.budget depth (reference.suffixParameterAt row ordinal)) :
    let actual := reference.prepareSuffixReferenceTrace row ordinal moves paid
    let trace := actual.actual
    (⟨actual.program trace.endpoint.parameter,
      actual.parameter_lower trace.endpoint.parameter trace.endpoint.inside, trace.lastFibre⟩ :
      (parameter : Canonical) × PSigma fun paid : radial.reflection.floor ≤ normSq parameter =>
        ParameterBudget.FibreAt radial.budget parameter paid) =
      (last moves.original.word moves.original.word.last).data := by
  let edge := (lowerSuffixEdges lower suffix).get ordinal.rev
  let inverse := reference.inverse.val
  let program := Affine.line (edge.2 * inverse) (edge.1 * inverse - edge.2 * inverse)
  let word := moves.original.word
  have pointRead (time : Subdivision.Endpoint) :
      program time.parameter = reference.suffixParameterAt row ordinal time (word.get word.last) :=
    ((congrArg (reference.suffixParameterAt row ordinal time) word.get_last).trans
      (reference.suffixParameter_reverseLine row ordinal time)).symm
  have lowerBound (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      radial.reflection.floor ≤ normSq (program time) :=
    (reference.suffixParameter_bounds row ordinal ⟨time, inside⟩ Subdivision.Endpoint.last).1.trans_eq
      (congrArg normSq (reference.suffixParameter_reverseLine row ordinal ⟨time, inside⟩))
  exact FibreGrid.Moves.RowTrace.prepare_terminal_data moves word.last program pointRead lowerBound paid
    (reference.prepareSuffixReferenceTrace row ordinal moves paid) rfl

/-- Equality of the two retained clock-word headers preserves the same complete column entry. -/
private theorem last_data_of_word_eq {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget floor ceiling degree} {depth : Nat} {values : Subdivision.Endpoint → Canonical}
    (column : Column budget depth values) {first last : ClockWord depth} (read : first = last) :
    (column first first.last).data = (column last last.last).data := by
  cases read
  rfl

/-- The fine reference trace retains the selected carried name at its exact cached terminal label.

The complete right column comes from the same saved localization and
chosen name. Its original word readback and complete point data transport
that name to the actual trace after pointwise parameter retagging.
-/
public def suffixReferenceTrace_terminalName
    (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (ordinal : Fin (lowerSuffixEdges lower suffix).length)
    {depth : Nat} (word : ClockWord depth) (product : CoherentNamed)
    (terminal : reference.LocalizedSuffixColumn row ordinal word product)
    {first : Column radial.budget depth (reference.suffixParameterAt row ordinal Subdivision.Endpoint.first)}
    {grid : FibreGrid radial.budget depth (reference.suffixParameterAt row ordinal) first terminal.2.2.val}
    (moves : FibreGrid.Moves grid) (sameWord : moves.original.word = word)
    (paid : FibreGrid.CellSmall radial.budget depth (reference.suffixParameterAt row ordinal)) :
    let actual := reference.prepareSuffixReferenceTrace row ordinal moves paid
    let lowerAt time inside :=
      (actual.parameter_lower time inside).trans_eq (congrArg normSq (actual.program_eq time))
    let mapped := ParameterBudget.Trace.atValues lowerAt actual.program_eq Subdivision.Endpoint.first
      (actual.nodes.get ⟨0, Nat.zero_lt_succ actual.targets.length⟩) actual.actual
    let ends : mapped.endpoint = Subdivision.Endpoint.last :=
      (ParameterBudget.Trace.atValues_endpoint lowerAt actual.program_eq actual.actual).trans actual.endpoint_one
    NamedEquivalent product.name
      ((mapped.fibreAt Subdivision.Endpoint.last ends).preparedCache terminal.2.1.index).approximation.val.toNamed := by
  let actual := reference.prepareSuffixReferenceTrace row ordinal moves paid
  let lowerAt time inside :=
    (actual.parameter_lower time inside).trans_eq (congrArg normSq (actual.program_eq time))
  let column := terminal.2.2.val
  let last := Subdivision.Endpoint.last
  have samePoint := congrArg (reference.suffixParameterAt row ordinal last) word.get_last
  have columnData : (column word word.last).data = terminal.1.data :=
    ReciprocalReflection.pointData_of_heq samePoint _ _ terminal.2.2.property.2
  have owned := (reference.prepareSuffixReferenceTrace_terminal_data row ordinal moves paid).trans
    ((last_data_of_word_eq column sameWord).trans columnData)
  exact PointFibre.atValues_terminalName lowerAt actual.program_eq actual.actual last actual.endpoint_one
    terminal.1 owned terminal.2.1

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
