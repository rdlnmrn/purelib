module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport.BankFrames
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.RootIsolation.Power.Frame.TraceComparison.Refinement
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Refined matching of a retained q transport

The supplied coarse bank transport and fine trace determine the same
endpoint action on the retained refined word.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace ComponentPoint.ParameterTransport

/-- The same bank-owned q transport agrees with an actual fine trace on its retained refined word.

The fine fibres and trace are supplied values. Their original endpoint
frames are read against the same source and cyclic-target bank frames.
Pointwise retagging preserves both actual actions; the original
independent-budget refinement theorem then compares those traces without
rebuilding a Point, frame, fibre, move or continuation.
-/
public theorem matching_refinedTargets
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {anchor : ComponentPoint saved payment source coordinates sheet requested zero}
    {rightPoint : ComponentPoint saved payment source coordinates sheet requested one}
    (bank : Fibres.ParameterBank saved requested)
    (degree_eq : anchor.roots.degree.val = bank.degree.val)
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : ComponentPoint.WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (actual : ParameterTransport anchor rightPoint bank.degree.val degree_eq bank.budget parameterAt
      parameter_eq targets points allowance)
    (originals : BankOriginals bank degree_eq actual)
    {fineLowerBound fineCeiling : Rational}
    (fineBudget : ParameterBudget fineLowerBound fineCeiling bank.degree.val)
    {fineParameter : Rational → Canonical}
    {fineParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → fineLowerBound ≤ normSq (fineParameter time)}
    (fineRead : ∀ time, fineParameter time = ((saved.occurrences.get source).point time)⁻¹)
    (fineLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      fineLowerBound ≤ normSq (((saved.occurrences.get source).point time)⁻¹))
    (fineFirst : ParameterBudget.Fibre fineBudget fineParameter fineParameterLower zero)
    (fineTrace : ParameterBudget.Trace fineBudget fineParameter fineParameterLower zero fineFirst)
    (fineEnd : fineTrace.endpoint = one)
    (fineUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (((saved.occurrences.get source).point time)⁻¹) ≤ fineBudget.upper)
    (additional : Nat)
    (word : fineTrace.targets = (Subdivision.parameterEdgesFrom zero targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right))
    (fineSourceOriginal :
      let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
      let canonicalLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
      let index := Fin.cast saved.sources.positions_length source
      (ParameterBudget.FibreAt.atValue fineFirst (canonical 0) (fineRead 0)
        (fineLower 0 (by constructor <;> decide))).original =
      (ParameterBudget.FibreAt.atValue (bank.get index).1 (canonical 0)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained bank source))
        (canonicalLower 0 (by constructor <;> decide))).original)
    (fineTargetOriginal :
      let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
      let canonicalLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
      let fine := ParameterBudget.Trace.atValues fineLower fineRead zero fineFirst fineTrace
      let ends : fine.endpoint = one :=
        (ParameterBudget.Trace.atValues_endpoint fineLower fineRead fineTrace).trans fineEnd
      let index := Fin.cast saved.sources.positions_length source
      let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
      (fine.fibreAt one ends).original =
      (ParameterBudget.FibreAt.atValue (bank.get next).1 (canonical 1)
        (congrArg (fun point : Canonical => point⁻¹)
          (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained bank source))
        (canonicalLower 1 (by constructor <;> decide))).original)
    (label : Fin bank.degree.val.value) :
    fineTrace.matching.forward label = (matching actual).forward label := by
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let canonicalLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
  let packed : PackedData actual := packedData actual
  let coarse := ParameterBudget.Trace.atValues canonicalLower parameter_eq zero (sourceFibre actual) packed.trace
  let fine := ParameterBudget.Trace.atValues fineLower fineRead zero fineFirst fineTrace
  have coarseEnd : coarse.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint canonicalLower parameter_eq packed.trace).trans packed.endpoint
  have mappedFineEnd : fine.endpoint = one :=
    (ParameterBudget.Trace.atValues_endpoint fineLower fineRead fineTrace).trans fineEnd
  have sourceOriginal :
      (ParameterBudget.FibreAt.atValue (sourceFibre actual) (canonical 0) (parameter_eq 0)
        (canonicalLower 0 (by constructor <;> decide))).original =
      (ParameterBudget.FibreAt.atValue fineFirst (canonical 0) (fineRead 0)
        (fineLower 0 (by constructor <;> decide))).original :=
    originals.1.trans fineSourceOriginal.symm
  have targetOriginal : (coarse.fibreAt one coarseEnd).original = (fine.fibreAt one mappedFineEnd).original :=
    (bank_terminal_atValues_original bank degree_eq actual originals).trans fineTargetOriginal.symm
  have coarseWord : coarse.targets = targets :=
    (ParameterBudget.Trace.atValues_targets canonicalLower parameter_eq packed.trace).trans (packed_targets actual)
  have fineWord : fine.targets = (Subdivision.parameterEdgesFrom zero targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right) :=
    (ParameterBudget.Trace.atValues_targets fineLower fineRead fineTrace).trans word
  have refinedWord : fine.targets = (Subdivision.parameterEdgesFrom zero coarse.targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right) :=
    fineWord.trans (congrArg (fun values : List Subdivision.Endpoint =>
      (Subdivision.parameterEdgesFrom zero values).flatMap
        (fun edge => Subdivision.dyadicTargets additional edge.left edge.right)) coarseWord.symm)
  have coarseUpper (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      normSq (canonical time) ≤ bank.budget.upper :=
    ComponentPoint.parameter_upper bank.budget canonical (fun _ => rfl) time inside
  have compared := ParameterBudget.Trace.matching_refinedTargets_of_original_at
    (budget := bank.budget) (other := fineBudget) (degree := bank.degree.val)
    (parameterAt := canonical) (parameterLower := canonicalLower) (otherParameterLower := fineLower)
    (left := zero)
    (first := ParameterBudget.FibreAt.atValue (sourceFibre actual) (canonical 0) (parameter_eq 0)
      (canonicalLower 0 (by constructor <;> decide)))
    (otherFirst := ParameterBudget.FibreAt.atValue fineFirst (canonical 0) (fineRead 0)
      (fineLower 0 (by constructor <;> decide)))
    coarseUpper fineUpper coarse fine additional refinedWord one coarseEnd mappedFineEnd
    sourceOriginal targetOriginal label
  have fineMatching := ParameterBudget.Trace.atValues_matching
    (budget := fineBudget) (degree := bank.degree.val)
    (parameterAt := fineParameter) (otherParameterAt := canonical) (parameterLower := fineParameterLower)
    fineLower fineRead fineTrace label
  have coarseMatching := ParameterBudget.Trace.atValues_matching
    (budget := bank.budget) (degree := bank.degree.val)
    (parameterAt := parameterAt) (otherParameterAt := canonical) (parameterLower := lower_bound actual)
    canonicalLower parameter_eq packed.trace label
  exact fineMatching.symm.trans (compared.trans (coarseMatching.trans (packed_matching actual label)))

end ComponentPoint.ParameterTransport

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
