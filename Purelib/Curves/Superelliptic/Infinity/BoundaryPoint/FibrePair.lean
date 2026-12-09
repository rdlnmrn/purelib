module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Nat.Positive

/-!
# Original point and fibre pairs

A paired entry retains the same actual point and prepared fibre at one
endpoint, with their common degree and original frame agreement.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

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

/-- One actual Point and its same-budget prepared q fibre with complete original-frame ownership.

The two numerical values are retained together. The scalar degree equality
transports only the original realization's index; it does not identify
different preparation budgets or reconstruct either retained cache.
-/
@[expose] def QEntry
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (endpoint : Subdivision.Endpoint) : Type _ :=
  (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) ×
    {fibre : ParameterBudget.Fibre budget parameterAt (parameter_lower parameterAt parameter_eq) endpoint //
      ∃ same : entry.roots.degree.val = degree,
        fibre.original = entry.frameAt degree same (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter)}

namespace QEntry

variable {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  {parameterAt : Rational → Canonical}
  {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
  {endpoint : Subdivision.Endpoint}

/-- Read the original Point's degree equality retained by its actual paired q-fibre ownership. -/
theorem degree_eq
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) : entry.1.roots.degree.val = degree := by
  rcases entry.2.property with ⟨same, _owned⟩
  exact same

/-- The pair's complete prepared q fibre retains that same Point's original realization at the common degree.

The named degree readback extracts only a proposition. The stored actual
frame relation is reused under proof irrelevance, without choosing data
from an existential proof or preparing another owner.
-/
theorem original
    (entry : QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) :
    ParameterBudget.FibreAt.original entry.2.val =
      entry.1.frameAt degree (degree_eq entry) (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter) := by
  rcases entry.2.property with ⟨_same, owned⟩
  exact owned

/-- Transport the same complete paired cache to the actual saved radius payment.

The supplied equality identifies the original ParameterRadius value,
including its extra-width index. The saved payment equation then changes
only the OuterRadius type index. No scalar radius inequality, new width
payment, budget cast or fieldwise cache reconstruction is used.
-/
def forRadius
    (radius : ParameterRadius retained movementStart) (read : saved.radius = radius)
    (entry : QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) :
    QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint := by
  cases read
  exact Eq.mp (congrArg (fun payment : OuterRadius retained saved.radius.extraWidths =>
    QEntry (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) saved.payment_eq) entry

/-- Changing only the actual payment index preserves the whole identical prepared q fibre value. -/
theorem forRadius_fibre
    (radius : ParameterRadius retained movementStart) (read : saved.radius = radius)
    (entry : QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) : (forRadius radius read entry).2.val = entry.2.val := by
  cases read
  have unchanged {extra : Option (List Rational)} (first last : OuterRadius retained extra) (same : first = last)
      (value : QEntry (saved := saved) (payment := first) (source := source)
        (coordinates := coordinates) (sheet := sheet) (requested := requested)
        degree budget parameterAt parameter_eq endpoint) :
      (Eq.mp (congrArg (fun payment : OuterRadius retained extra =>
        QEntry (saved := saved) (payment := payment) (source := source)
          (coordinates := coordinates) (sheet := sheet) (requested := requested)
          degree budget parameterAt parameter_eq endpoint) same) value).2.val = value.2.val := by
    cases same
    rfl
  exact unchanged saved.payment saved.radius.payment saved.payment_eq entry

/-- Changing the actual radius payment preserves the complete original cache header.

The retained radius equality and saved payment equation transport the
original Point, roots, inputs, matching and realization together. The
heterogeneous equality records only this change of dependent payment
index; no cache field, q fibre or signed observation is reconstructed.
-/
theorem forRadius_cacheHeader
    (radius : ParameterRadius retained movementStart) (read : saved.radius = radius)
    (entry : QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameterAt parameter_eq endpoint) :
    HEq (ComponentPoint.cacheHeader (forRadius radius read entry).1)
      (ComponentPoint.cacheHeader entry.1) := by
  cases read
  have unchanged {extra : Option (List Rational)} (first last : OuterRadius retained extra) (same : first = last)
      (value : QEntry (saved := saved) (payment := first) (source := source)
        (coordinates := coordinates) (sheet := sheet) (requested := requested)
        degree budget parameterAt parameter_eq endpoint) :
      HEq (ComponentPoint.cacheHeader
        (Eq.mp (congrArg (fun payment : OuterRadius retained extra =>
          QEntry (saved := saved) (payment := payment) (source := source)
            (coordinates := coordinates) (sheet := sheet) (requested := requested)
            degree budget parameterAt parameter_eq endpoint) same) value).1)
        (ComponentPoint.cacheHeader value.1) := by
    cases same
    rfl
  exact unchanged saved.payment saved.radius.payment saved.payment_eq entry

end QEntry

end ComponentPoint

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
