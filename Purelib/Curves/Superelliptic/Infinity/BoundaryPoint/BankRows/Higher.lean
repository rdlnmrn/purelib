module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Transport
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Signed points from retained global parameter rows

Each branch uses the same actual point, roots, matching and prepared
q fibre from its supplied row. Only the scalar frame indices are transported.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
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
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

section SignedPointProducer

variable (curve prepared charts rows retained)

/-- Add a higher signed Point using the supplied original parameter and prepared-fibre values.

The original point, roots, input bank, matching, q fibre and saved
realization are value arguments. The existing ParameterData view keeps
its original higher-branch tag and degree/frame ownership. One Point and
one scalar retag use these same caches; no root or fibre is prepared.
-/
def prepareHigherSignedPointAt
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) {start : Nat}
    (retained : ReciprocalPreparation charts rows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : saved.payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (two : 2 ≤ saved.payment.power.val)
    (roots : saved.payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq point⁻¹)
    (fibre : ParameterBudget.FibreAt budget point⁻¹ lower)
    (actual : ParameterData (requested := requested) saved.payment point outside
      (PSum.inr ⟨two, roots, inputs⟩) degree budget lower fibre) :
    ComponentPoint.QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree.val budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint := by
  let parameterAt := fun time => ((saved.occurrences.get source).point time)⁻¹
  have parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹ := fun _ => rfl
  have paid := ComponentPoint.parameter_lower parameterAt parameter_eq endpoint.parameter endpoint.inside
  have parameterRead := congrArg (fun point : Canonical => point⁻¹) point_eq
  have originalOwnership := actual.property
  let entry := prepareComponentPoint curve prepared charts rows retained saved saved.payment source coordinates
    sheet requested endpoint point outside point_eq roots inputs matched actual.val
  let retagged := ParameterBudget.FibreAt.atValue fibre (parameterAt endpoint.parameter) parameterRead paid
  have entryOwned : ∃ entrySame : entry.roots.degree.val = degree.val,
      ParameterBudget.FibreAt.original retagged =
        entry.frameAt degree.val entrySame (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter) := by
    rcases originalOwnership with ⟨same, owned⟩
    have entrySame : entry.roots.degree.val = degree.val :=
      (prepareComponentPoint_degree curve prepared charts rows retained saved saved.payment source coordinates
        sheet requested endpoint point outside point_eq roots inputs matched actual.val).trans same
    have original := ParameterBudget.FibreAt.atValue_original fibre
      (parameterAt endpoint.parameter) parameterRead paid
    have readback := congrArg (fun value : Frame.Realization point⁻¹ degree.val =>
      Eq.mp (congrArg (fun parameter : Canonical => Frame.Realization parameter degree.val) parameterRead) value)
        owned
    have frameRead := prepareComponentPoint_frameAt curve prepared charts rows retained saved saved.payment
      source coordinates sheet requested endpoint point outside point_eq roots inputs matched
      actual.val degree.val same
    exact ⟨entrySame, original.trans (readback.trans frameRead.symm)⟩
  exact ⟨entry, retagged, entryOwned⟩

/-- Read the same supplied whole q fibre through the signed row's original scalar retag. -/
theorem prepareHigherSignedPointAt_fibre
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) {start : Nat}
    (retained : ReciprocalPreparation charts rows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : saved.payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (two : 2 ≤ saved.payment.power.val)
    (roots : saved.payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq point⁻¹)
    (fibre : ParameterBudget.FibreAt budget point⁻¹ lower)
    (actual : ParameterData (requested := requested) saved.payment point outside
      (PSum.inr ⟨two, roots, inputs⟩) degree budget lower fibre) :
    (prepareHigherSignedPointAt curve prepared charts rows retained saved source coordinates
      sheet requested endpoint point outside point_eq two roots inputs matched degree budget lower fibre actual).2.val =
      ParameterBudget.FibreAt.atValue fibre
        ((saved.occurrences.get source).point endpoint.parameter)⁻¹
        (congrArg (fun value : Canonical => value⁻¹) point_eq)
        (ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
          (fun _ => rfl) endpoint.parameter endpoint.inside) :=
  (rfl)

/-- Read the same complete supplied cache header of the signed point retained in this row. -/
theorem prepareHigherSignedPointAt_cacheHeader
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) {start : Nat}
    (retained : ReciprocalPreparation charts rows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : saved.payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (two : 2 ≤ saved.payment.power.val)
    (roots : saved.payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq point⁻¹)
    (fibre : ParameterBudget.FibreAt budget point⁻¹ lower)
    (actual : ParameterData (requested := requested) saved.payment point outside
      (PSum.inr ⟨two, roots, inputs⟩) degree budget lower fibre) :
    ComponentPoint.cacheHeader (prepareHigherSignedPointAt curve prepared charts rows retained saved source coordinates
      sheet requested endpoint point outside point_eq two roots inputs matched degree budget lower fibre actual).1 =
      ComponentPoint.CacheHeader.ofData (requested := requested)
        ⟨point, point_eq, outside⟩ (PSum.inr roots) inputs matched
        actual.val :=
  prepareComponentPoint_cacheHeader curve prepared charts rows retained saved saved.payment
    source coordinates sheet requested endpoint point outside point_eq roots inputs matched actual.val

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
