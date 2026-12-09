module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial

/-! # Retained parameter comparisons of the same native transport steps -/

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
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
namespace ComponentPoint

open NativeStep (PaidParameterChord)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}

/-- Both original named W endpoint comparisons of every actual stored transport step.

The original trace, point spine and native-index payments remain the
indices. Each paid comparison uses its original Move and original
physical stage. The empty native suffix has no comparison to store.
-/
@[expose] public def NativeSteps.Chords
    (anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (allowance : Rational) (firstStart sourceStart continuedStart lastStart : Nat) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    NativeSteps anchor degree degree_eq budget parameterAt parameterLower current entry fibre trace entries → Type _
  | _current, _entry, _fibre, .nil _ _, _entries, _steps => Unit
  | _current, entry, fibre, .cons next nextFibre _ordered _small move remaining, entries, steps =>
      {chord : PaidParameterChord entry.boundaryParameter entries.1.boundaryParameter fibre nextFibre move
        (entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq))
        allowance firstStart sourceStart continuedStart lastStart // chord.2.CoveredAt steps.1.floor} ×
        NativeSteps.Chords anchor degree degree_eq budget parameterAt parameterLower allowance
          firstStart sourceStart continuedStart lastStart next entries.1 nextFibre remaining entries.2 steps.2

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
