module

import Purelib.Curves.Superelliptic.Infinity.Radial.Seeds
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.SourcePoint
public import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Prepare a retained radial perimeter

One pass retains the original source rows, the per-source maximum depth,
and the radial seeds used to prepare the same moving-column perimeter.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

section SourceRadialTransport

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace SourcePayments

/-- Construct the actual all-source radial comparison without changing any original q/H request or word.

The original raw points, H inverses and q realizations are passed as
values. New seeds prepare only the distinct radial budget; each native
column and its MovePairs are then materialized once before grid queries.
Every old physical-sheet depth contributes to the new refinement floor.
-/
public def prepareRadial (payments : SourcePayments saved initial requested) : Radial payments := by
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let rawBase := payments.bank.original.get zero
  have sourceRead : ReciprocalReflection.sourceAt zero = saved.occurrences.firstSource := Fin.ext rfl
  have baseRead : rawBase.1.val = (saved.occurrences.get saved.occurrences.firstSource).point 0 :=
    (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank
      (ReciprocalReflection.sourceAt zero)).trans
        (congrArg (fun source => (saved.occurrences.get source).point 0) sourceRead)
  let reflection := ReciprocalReflection.ofBase saved.occurrences rawBase.1.val baseRead
  let budget := reflection.prepareBudget payments.bank.degree.val
  let seeds := DependentVector.ofFn (RadialSeed.prepare payments reflection budget)
  let first := DependentVector.ofFn fun index : Fin saved.sources.keys.length => (seeds.get index).val
  have firstRead (index : Fin saved.sources.keys.length) : first.get index = (seeds.get index).val :=
    DependentVector.ofFn_get _ index
  let scales := DependentVector.ofFn fun index : Fin saved.sources.keys.length =>
    (payments.paid (ReciprocalReflection.sourceAt index)
      (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).coefficient
  let required := DependentVector.ofFn fun index : Fin saved.sources.keys.length =>
    let outcomes := (payments.get (ReciprocalReflection.sourceAt index)).2
    outcomes.maximum fun _ value => ComponentSampling.PaidVertices.depth saved.radius payments.branch value.values
  have requiredRead (index : Fin saved.sources.keys.length) (sheet : Fin sheets) :
      ComponentSampling.PaidVertices.depth saved.radius payments.branch
        (payments.paid (ReciprocalReflection.sourceAt index) sheet) ≤ required.get index := by
    let source : Fin saved.sources.positions.length := ReciprocalReflection.sourceAt index
    let sourceRow :
        (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) ×
          DependentVector (fun sheet : Fin sheets =>
            SourceVertexPayments saved payments.branch source coordinates sheet initial requested payments.bank) :=
      SourcePayments.get payments source
    let outcomeFamily : Fin sheets → Type _ := fun sheet =>
      SourceVertexPayments saved payments.branch source sourceRow.1 sheet initial requested payments.bank
    let outcomes : DependentVector outcomeFamily := sourceRow.2
    let readDepth : (sheet : Fin sheets) → outcomeFamily sheet → Nat := fun sheet value =>
      ComponentSampling.PaidVertices.depth
        (saved := saved) (source := source) (coordinates := sourceRow.1) (sheet := sheet)
        (initial := initial) (requested := requested)
        (degree := payments.bank.degree.val) (budget := payments.bank.budget)
        saved.radius payments.branch (SourceVertexPayments.values
          (saved := saved) (branch := payments.branch) (source := source) (coordinates := sourceRow.1)
          (sheet := sheet) (initial := initial) (requested := requested) (bank := payments.bank) value)
    have bounded : readDepth sheet (outcomes.get sheet) ≤ outcomes.maximum readDepth :=
      DependentVector.get_le_maximum (family := outcomeFamily) readDepth outcomes sheet
    have scalar : required.get index = outcomes.maximum readDepth :=
      DependentVector.ofFn_get _ index
    have selected : ComponentSampling.PaidVertices.depth saved.radius payments.branch
        (payments.paid source sheet) = readDepth sheet (outcomes.get sheet) := by
      unfold paid
      rfl
    exact selected.trans_le (bounded.trans_eq scalar.symm)
  let physical := DependentVector.ofFn fun index : Fin saved.sources.keys.length =>
    let source := ReciprocalReflection.sourceAt index
    let raw := payments.bank.original.get index
    (⟨raw.1.val, Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source⟩ :
      {value : Canonical // value = (saved.occurrences.get source).point 0})
  let perimeter := reflection.preparePerimeter budget scales required physical first initial
  exact Radial.ofValues payments reflection budget seeds first firstRead scales required requiredRead physical perimeter

end SourcePayments

end SourceRadialTransport

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
