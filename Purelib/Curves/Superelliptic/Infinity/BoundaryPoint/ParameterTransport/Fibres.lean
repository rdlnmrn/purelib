module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment.Targets
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair

/-! # Original paired fibres at the retained q transport clocks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.ParameterTransport

open Purelib.Data
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat}
  {anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first}
  {rightPoint : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.last}
  {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  {parameterAt : Rational → Canonical}
  {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
  {targets : List Subdivision.Endpoint}
  {points : WordEntries (saved := saved) (payment := payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
  {allowance : Rational}

local notation "Transport" => ParameterTransport anchor rightPoint degree degree_eq budget
  parameterAt parameter_eq targets points allowance
local notation "EntryAt" => QEntry (saved := saved) (payment := payment) (source := source)
  (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget parameterAt parameter_eq

/-- The source Point and its original fine-trace source fibre form the retained pair at zero. -/
public def firstQEntry (actual : Transport) : EntryAt Subdivision.Endpoint.first :=
  ⟨anchor, actual.firstFibre, ⟨degree_eq, actual.2.2.2.2.1.property.trans actual.2.1.property⟩⟩

/-- The cyclic terminal Point and its original packed terminal fibre form the retained pair at one. -/
public def lastQEntry (actual : Transport) : EntryAt Subdivision.Endpoint.last :=
  ⟨rightPoint, actual.terminalFibre,
    ⟨(rightPoint.roots.degree_eq anchor.roots).trans degree_eq,
      (ParameterBudget.Transport.terminal_original actual.packedData).trans actual.2.2.2.1.property⟩⟩

/-- The source paired entry keeps the original complete anchor Point. -/
public theorem firstQEntry_point (actual : Transport) : (firstQEntry actual).1 = anchor := (rfl)

/-- The terminal paired entry keeps the original complete cyclic Point. -/
public theorem lastQEntry_point (actual : Transport) : (lastQEntry actual).1 = rightPoint := (rfl)

/-- Align the retained trace fibre read to the original target word without changing its original Point or frame. -/
private def onWord
    {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time)}
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower Subdivision.Endpoint.first)
    (trace : ParameterBudget.Trace budget parameterAt parameterLower Subdivision.Endpoint.first fibre)
    (same : trace.targets = targets)
    (paid : TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
      Subdivision.Endpoint.first anchor fibre trace (castWord same.symm points))
    (index : Fin targets.length) :
    let point := DependentProduct.get targets points index
    {value : ParameterBudget.Fibre budget parameterAt parameterLower (targets.get index) //
      NativeStep.OriginalFrame anchor degree degree_eq point budget parameterAt parameter_eq parameterLower value} := by
  cases same
  exact TracePayment.readTargetFibre Subdivision.Endpoint.first anchor fibre trace points paid index

/-- Read the original q fibre for the bounded cached target Point from the same retained trace.

The target ordinal and complete old point are the supplied word's own.
The trace's target equation transports their index and the original
TracePayment frame law, preserving the fibre and both original names.
-/
public def targetQEntry (actual : Transport) (index : Fin targets.length) : EntryAt (targets.get index) :=
  let trace := actual.fineTrace
  have geometry : FineAgreement actual trace := actual.2.2.2.2.2.1.property
  let fibre := onWord (firstFibre actual) trace geometry.1 (geometry.2 geometry.1) index
  let point := DependentProduct.get targets points index
  ⟨point, fibre.val, ⟨(point.roots.degree_eq anchor.roots).trans degree_eq, fibre.property⟩⟩

/-- The bounded paired lookup reads the same complete original target Point. -/
public theorem targetQEntry_point (actual : Transport) (index : Fin targets.length) :
    (targetQEntry actual index).1 = DependentProduct.get targets points index := by
  unfold targetQEntry
  rfl

end ParameterTransport
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
