module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep

/-! # The retained signed Point and native move at a bounded q-trace edge -/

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

set_option genInjectivity false in
/-- The original endpoint points and fibres of one retained trace edge, with their paid move.

The supplied edge fixes both endpoints. Each fibre retains the exact
frame of its signed Point and the stored move retains those same fibres.
The original whole-image and native displacement bounds describe this
one directed occurrence.
-/
public structure Edge
    (anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first)
    (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (allowance : Rational) (edge : Subdivision.ParameterEdge) where
  /-- The signed component point retained at the left endpoint of the trace edge. -/
  first : ComponentPoint saved payment source coordinates sheet requested edge.left
  /-- The signed component point retained at the right endpoint of the trace edge. -/
  last : ComponentPoint saved payment source coordinates sheet requested edge.right
  /-- The prepared parameter fibre at the left endpoint with its original-frame certificate. -/
  sourceFibre : {value : ParameterBudget.Fibre budget parameterAt parameterLower edge.left //
    NativeStep.OriginalFrame anchor degree degree_eq first budget parameterAt parameter_eq parameterLower value}
  /-- The prepared parameter fibre at the right endpoint with its original-frame certificate. -/
  targetFibre : {value : ParameterBudget.Fibre budget parameterAt parameterLower edge.right //
    NativeStep.OriginalFrame anchor degree degree_eq last budget parameterAt parameter_eq parameterLower value}
  /-- The frame move between the retained endpoint fibres with ordering, image and allowance bounds. -/
  move : {_move : Frame.Move sourceFibre.val.frame targetFibre.val.frame //
    edge.left.parameter ≤ edge.right.parameter ∧
      ParameterBudget.ImageSmall budget parameterAt edge.left edge.right ∧
      normSq (parameterAt edge.left.parameter - parameterAt edge.right.parameter) ≤ allowance}

/-- Read a bounded edge by following the actual trace and its original signed Point spine together.

The current Point, next Point, prepared fibres and stored move come
from the original trace row at that occurrence. Its retained payment
supplies the two exact frame readbacks and the original edge bounds.
-/
public def readEdge :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets) →
    TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
      current entry fibre trace entries →
    (index : Fin (Subdivision.parameterEdgesFrom current trace.targets).length) →
    Edge anchor degree_eq budget parameterAt parameter_eq parameterLower allowance
      ((Subdivision.parameterEdgesFrom current trace.targets).get index)
  | _, _, _, .nil _ _, _, _, index => Fin.elim0 index
  | _current, entry, fibre, .cons next nextFibre ordered small moving remaining, entries, paid, ⟨0, _⟩ =>
    let last := entries.1
    have lastOriginal := tracePayment_original anchor degree degree_eq budget parameterAt parameter_eq
      parameterLower allowance next last nextFibre remaining entries.2 paid.2.2
    ⟨entry, last, ⟨fibre, paid.1⟩, ⟨nextFibre, lastOriginal⟩, ⟨moving, ordered, small, paid.2.1⟩⟩
  | _, _, _, .cons next nextFibre _ _ _ remaining, entries, paid, ⟨index + 1, bound⟩ =>
    readEdge next entries.1 nextFibre remaining entries.2 paid.2.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end TracePayment
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
