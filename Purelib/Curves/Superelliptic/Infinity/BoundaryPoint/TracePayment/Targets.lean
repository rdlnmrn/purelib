module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep
public import Purelib.Data.List.DependentProduct

/-! # Original fibres at retained q-trace targets -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

namespace TracePayment

variable
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time)}
  {allowance : Rational}

/-- Read the retained fibre of one bounded target Point in its actual native trace.

The target ordinal follows the same original trace and Point spines.
The output's frame law refers to the original cached target entry.
-/
public def readTargetFibre :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
      current entry fibre trace entries →
    (index : Fin trace.targets.length) →
    let endpoint := trace.targets.get index
    let point := DependentProduct.get trace.targets entries index
    {value : ParameterBudget.Fibre budget parameterAt parameterLower endpoint //
      NativeStep.OriginalFrame anchor degree degree_eq point budget parameterAt parameter_eq parameterLower value}
  | _, _, _, .nil _ _, _, _, index => Fin.elim0 index
  | _current, _entry, _fibre, .cons next nextFibre _ _ _ remaining, entries, paid, ⟨0, _⟩ =>
    ⟨nextFibre, tracePayment_original anchor degree degree_eq budget parameterAt parameter_eq parameterLower
      allowance next entries.1 nextFibre remaining entries.2 paid.2.2⟩
  | _, _, _, .cons next nextFibre _ _ _ remaining, entries, paid, ⟨index + 1, bound⟩ =>
    readTargetFibre next entries.1 nextFibre remaining entries.2 paid.2.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end TracePayment
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
