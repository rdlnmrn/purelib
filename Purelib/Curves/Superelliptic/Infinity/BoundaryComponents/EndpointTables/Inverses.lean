module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Sheets

/-!
# Inverse readbacks for retained boundary endpoint tables

The two reads of the same retained matching give its exact correspondence
between infinity positions and physical sheets.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace Fibre

/-- Reading an actual physical sheet's retained infinity position and back preserves that sheet. -/
public theorem tableSheet_tablePosition {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) (source : Fin saved.sources.positions.length)
    {member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member) (sheet : Fin sheets) :
    tableSheet raw source table (tablePosition raw source table sheet) = sheet := by
  rcases raw with ⟨_point, parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨_one, _inputs⟩
    exact table.bijection.forward_backward sheet
  | inr higherParameters =>
    rcases higherParameters with ⟨_two, _roots, _inputs⟩
    exact (congrArg table.bijection.forward
      (matched.matching.positions.read_get (table.bijection.backward sheet))).trans
        (table.bijection.forward_backward sheet)

/-- Every original infinity position is recovered through this same actual physical table.

The higher branch uses its cached position readback. In the reciprocal
branch the original component-length theorem and genuine base-power-one
proof force the retained local index to zero; no physical sheet is
identified by a count cast.
-/
public theorem tablePosition_tableSheet {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) (source : Fin saved.sources.positions.length)
    {member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member)
    (position : Position prepared.components.decomposition) :
    tablePosition raw source table (tableSheet raw source table position) = position := by
  rcases raw with ⟨_point, parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨one, _inputs⟩
    rcases position with ⟨component, localIndex⟩
    have small : localIndex.val < 1 :=
      localIndex.isLt.trans_eq ((prepared.components.component_length component).trans one)
    have zero : localIndex.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    have sameIndex : localIndex = (ComponentPoint.reciprocalPosition (prepared := prepared) one component).2 :=
      Fin.ext zero
    have actual : ComponentPoint.reciprocalPosition (prepared := prepared) one component =
        (⟨component, localIndex⟩ : Position prepared.components.decomposition) :=
      congrArg (fun value : Fin (prepared.components.component component).2.labels.length =>
        (⟨component, value⟩ : Position prepared.components.decomposition)) sameIndex.symm
    exact (congrArg (ComponentPoint.reciprocalPosition (prepared := prepared) one)
      (table.bijection.backward_forward component)).trans actual
  | inr higherParameters =>
    rcases higherParameters with ⟨_two, _roots, _inputs⟩
    apply prepared.components.decomposition.read_injective
    exact (matched.matching.positions.read_get _).trans
      (table.bijection.backward_forward (prepared.components.decomposition.read position))

end Fibre

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
