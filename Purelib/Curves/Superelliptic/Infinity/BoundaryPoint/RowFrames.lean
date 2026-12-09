module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowFrames.Originals
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.LinearAlgebra.Gaussian.Energy

/-! Frame identities of the supplied native parameter row. -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section NativeRowFrameHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace ComponentPoint.CacheHeader

/-- The degree and point transports keep the same original header frame. -/
private theorem frameAt_original_heq
    {source : Fin saved.sources.positions.length} {endpoint : Subdivision.Endpoint}
    (header : CacheHeader saved saved.payment source requested endpoint)
    (commonDegree : Nat.Positive.RootDegree) (degreeRead : header.degree.val = commonDegree) :
    HEq (header.frameAt commonDegree degreeRead
      ((saved.occurrences.get source).point endpoint.parameter)⁻¹ rfl) header.original := by
  let degreeEq := congrArg (fun value : Nat.Positive.RootDegree =>
    Frame.Realization header.point.val⁻¹ value) degreeRead
  let byDegree := Eq.mp degreeEq header.original
  let pointEq := congrArg (fun value : Canonical => Frame.Realization value commonDegree)
    (congrArg (fun value : Canonical => value⁻¹) header.point.property.1)
  have pointFrame : HEq (header.frameAt commonDegree degreeRead
      ((saved.occurrences.get source).point endpoint.parameter)⁻¹ rfl) byDegree :=
    cast_heq pointEq byDegree
  exact pointFrame.trans (cast_heq degreeEq header.original)

end ComponentPoint.CacheHeader

namespace Fibres

/-- The exact raw-row header retains its same supplied original q realization at the signed point index.

Only the original raw Parameters and retained ParameterData are eliminated.
The higher branch uses its stored complete-frame equation; the reciprocal
branch projects the supplied whole q fibre. No preparation is rerun.
-/
private theorem headerOfRow_frameAt
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (commonDegree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ commonDegree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw commonDegree budget lower)
    (source : Fin saved.sources.positions.length) (endpoint : Subdivision.Endpoint)
    (pointRead : raw.1.val = (saved.occurrences.get source).point endpoint.parameter)
    (degreeRead :
      (headerOfRow curve prepared charts rows retained saved index raw commonDegree budget lower data
        source endpoint pointRead).degree.val = commonDegree.val) :
    (headerOfRow curve prepared charts rows retained saved index raw commonDegree budget lower data
      source endpoint pointRead).frameAt commonDegree.val degreeRead
        ((saved.occurrences.get source).point endpoint.parameter)⁻¹ rfl =
      (ParameterBudget.FibreAt.atValue data.1 ((saved.occurrences.get source).point endpoint.parameter)⁻¹
        (congrArg (fun point : Canonical => point⁻¹) pointRead)
        (ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
          (fun _ => rfl) endpoint.parameter endpoint.inside)).original := by
  let header := headerOfRow curve prepared charts rows retained saved index raw commonDegree
    budget lower data source endpoint pointRead
  let parameter := ((saved.occurrences.get source).point endpoint.parameter)⁻¹
  let pointEq := congrArg (fun point : Canonical => point⁻¹) pointRead
  let paid := ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
    (fun _ => rfl) endpoint.parameter endpoint.inside
  have headerRead := header.frameAt_original_heq commonDegree.val degreeRead
  have originalRead := headerOfRow_original_heq index raw commonDegree budget lower data source endpoint pointRead
  have fibreRead : HEq (ParameterBudget.FibreAt.atValue data.1 parameter pointEq paid).original data.1.original :=
    (heq_of_eq (ParameterBudget.FibreAt.atValue_original data.1 parameter pointEq paid)).trans
      (cast_heq _ data.1.original)
  exact eq_of_heq (headerRead.trans (originalRead.trans fibreRead.symm))

end Fibres

end NativeRowFrameHeaders

section NativePointRowFrames

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace ComponentPoint

/-- An actual endpoint's complete retained header identifies its same original raw-row q realization.

The saved payment equality transports the whole Point before its header
is compared. The raw ParameterRow supplies the original realization in
both actual branches; no ordinary matching, root or fibre is reconstructed.
-/
public theorem frameAt_of_row
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : Fibres.ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (endpoint : Subdivision.Endpoint)
    (pointRead : raw.1.val = (saved.occurrences.get source).point endpoint.parameter)
    (entry : ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint)
    (degreeRead : entry.roots.degree.val = degree.val)
    (owned : HEq (cacheHeader entry)
      (Fibres.headerOfRow curve prepared charts rows retained saved index raw degree budget lower data
        source endpoint pointRead))
    (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    Eq.mp (congrArg (fun point : Canonical => Frame.Realization point degree.val) parameterRead)
        (entry.frameAt degree.val degreeRead parameter parameterRead) =
      (ParameterBudget.FibreAt.atValue data.1
        ((saved.occurrences.get source).point endpoint.parameter)⁻¹
        (congrArg (fun point : Canonical => point⁻¹) pointRead)
        (parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
          (fun _ => rfl) endpoint.parameter endpoint.inside)).original := by
  cases parameterRead
  let transported := atPayment saved.payment_eq.symm entry
  let header := Fibres.headerOfRow curve prepared charts rows retained saved index raw degree budget lower data
    source endpoint pointRead
  have transportedDegree : transported.roots.degree.val = degree.val :=
    (atPayment_degree saved.payment_eq.symm entry).trans degreeRead
  have sameHeader : cacheHeader transported = header :=
    eq_of_heq ((atPayment_cacheHeader saved.payment_eq.symm entry).trans owned)
  have headerDegree : header.degree.val = degree.val :=
    (congrArg (fun actual => actual.degree.val) sameHeader).symm.trans transportedDegree
  have paymentFrame := atPayment_frameAt saved.payment_eq.symm entry degree.val
    degreeRead transportedDegree ((saved.occurrences.get source).point endpoint.parameter)⁻¹ rfl
  have headerFrame := frameAt_of_header transported header sameHeader degree.val
    transportedDegree headerDegree ((saved.occurrences.get source).point endpoint.parameter)⁻¹ rfl
  have rowFrame := Fibres.headerOfRow_frameAt index raw degree budget lower data source endpoint pointRead headerDegree
  exact paymentFrame.symm.trans (headerFrame.trans rowFrame)

end ComponentPoint

end NativePointRowFrames

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
