module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame

/-!
# Native labels of a retained boundary point

The original cached occurrence name and local position survive transport
through the retained point's frame and component identities.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- Scalar frame-index transport preserves the same saved Point realization's original occurrence name. -/
private theorem frameAt_name
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree)
    (parameter : Canonical)
    (parameter_eq : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹)
    (index : Fin entry.roots.degree.val.value) :
    let actual := entry.frameAt degree same parameter parameter_eq
    ((actual.2.val.owners (Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) same) index)).value
      actual.1).name = ((entry.original.2.val.owners index).value entry.original.1).name := by
  cases same
  let original := entry.original
  have pointRead := congrArg (fun point : Canonical => point⁻¹) entry.point.property.1
  let mapped := Eq.mp (congrArg (fun point : Canonical => Frame.Realization point entry.roots.degree.val)
    pointRead) original
  have scalar {first last : Canonical} (same : first = last)
      (actual : Frame.Realization first entry.roots.degree.val) (index : Fin entry.roots.degree.val.value) :
      let transported := Eq.mp (congrArg (fun point : Canonical =>
        Frame.Realization point entry.roots.degree.val) same) actual
      ((transported.2.val.owners index).value transported.1).name =
        ((actual.2.val.owners index).value actual.1).name := by
    cases same
    rfl
  have firstRead := scalar pointRead original index
  have lastRead := scalar parameter_eq.symm mapped index
  exact lastRead.trans firstRead

/-- Read a retained point's original occurrence name through a supplied frame and index identity.

The frame realization and finite label remain supplied values. Equality
elimination reduces them to the original frameAt scalar readback; no
frame, owner, coherent name or sampling program is constructed.
-/
theorem original_name
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree)
    (parameter : Canonical)
    (parameter_eq : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹)
    (actual : Frame.Realization parameter degree)
    (actual_eq : actual = entry.frameAt degree same parameter parameter_eq)
    (index : Fin entry.roots.degree.val.value) (label : Fin degree.value)
    (label_eq : label = Fin.cast (congrArg (fun value : Nat.Positive.RootDegree => value.value) same) index) :
    ((actual.2.val.owners label).value actual.1).name =
      ((entry.original.2.val.owners index).value entry.original.1).name := by
  cases actual_eq
  cases label_eq
  exact frameAt_name entry degree same parameter parameter_eq index

/-- Transport the original selected position to a proved equal component without changing its local index value. -/
def positionAt
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (component : Fin prepared.components.components.length) (same : entry.component = component) :
    {position : Fin (prepared.components.component component).2.labels.length //
      entry.position.val = (⟨component, position⟩ : Position prepared.components.decomposition)} := by
  let actual := entry.position.val
  have componentRead : actual.1 = component := entry.position_component.trans same
  let position := Fin.cast (congrArg (fun index : Fin prepared.components.components.length =>
    (prepared.components.component index).2.labels.length) componentRead) actual.2
  have scalar (first last : Fin prepared.components.components.length)
      (position : Fin (prepared.components.component first).2.labels.length) (equal : first = last) :
      (⟨first, position⟩ : Position prepared.components.decomposition) =
        ⟨last, Fin.cast (congrArg (fun index : Fin prepared.components.components.length =>
          (prepared.components.component index).2.labels.length) equal) position⟩ := by
    cases equal
    rfl
  exact ⟨position, scalar actual.1 component actual.2 componentRead⟩

/-- The common-degree index reads the original selected position after its exact scalar transport. -/
theorem nativeIndex_position
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree)
    (position : Position prepared.components.decomposition) (selected : entry.position.val = position) :
    entry.nativeIndex degree same =
      Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) same)
        (Roots.nativeIndex entry.roots position.1 position.2) := by
  apply Fin.ext
  change entry.position.val.2.val = position.2.val
  exact congrArg (fun actual : Position prepared.components.decomposition => actual.2.val)
    selected

end ComponentPoint

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
