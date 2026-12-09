module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPositions.Source
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPositions.Target
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointHeaders
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Endpoint positions of the original incoming sheet

The paid source and target Points read the same saved bank rows and
physical endpoint tables at the sheet selected by the incoming action.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {width : Nat} {width_eq : width = 2 ^ saved.meshes.refined.depth}
  {regulars : DependentVector (fun row : Fin saved.sources.entries.length =>
    {face : Fin saved.meshes.faces.regulars.length //
      (saved.meshes.faces.regularAt face).cell = (saved.sources.entries[row.val]'row.isLt).1})}
  {words : DependentVector (fun row : Fin saved.sources.entries.length =>
    saved.sources.Word width width_eq row (regulars.get row))}
  {actions : saved.sources.Actions regulars}
  {coarse : FrameSources.Prefixes actions}
  {native : DependentVector (fun row => (words.get row).Prefixes)}

namespace SourcePayments

/-- The actual propagated source Point reads its same original endpoint table position and component.

The strengthened result supplies its complete source-row header. Only
the original payment equality transports the whole Point; its existing
signed comparison consumes the same physical table and incoming sheet.
-/
public theorem atIncoming_source_position
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {width : Nat} {width_eq : width = 2 ^ saved.meshes.refined.depth}
    {regulars : DependentVector (fun row : Fin saved.sources.entries.length =>
      {face : Fin saved.meshes.faces.regulars.length //
        (saved.meshes.faces.regularAt face).cell = (saved.sources.entries[row.val]'row.isLt).1})}
    {words : DependentVector (fun row : Fin saved.sources.entries.length =>
      saved.sources.Word width width_eq row (regulars.get row))}
    {actions : saved.sources.Actions regulars}
    {coarse : FrameSources.Prefixes actions}
    {native : DependentVector (fun row => (words.get row).Prefixes)}
    (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (incoming : FrameSources.Incoming words coarse native) (source : Fin saved.sources.positions.length)
    (sheet : Fin sheets) :
    let entry := (atIncoming payments incoming sheet source).values.endpoints.val.1
    let selected := sourceTablePosition payments endpoints source ((incoming.values source).forward sheet)
    entry.position.val = selected ∧ entry.component = selected.1 := by
  let index := Fin.cast saved.sources.positions_length source
  let row := SourcePayments.get payments source
  let actual := atIncoming payments incoming sheet source
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  exact Fibres.source_position_of_row curve prepared charts rows retained saved index
    (payments.bank.original.get index) payments.bank.degree payments.bank.budget
    (Fibres.parameter_lower payments.bank.original index) (payments.bank.get index)
    source row.1 ((incoming.values source).forward sheet)
    (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source)
    actual.values.endpoints.val.1 actual.property.1 tables.firstTable

/-- The actual propagated target Point reads its same original cyclic-successor table position and component.

The complete target header comes from the retained source payment. The
existing endpoint law applies this occurrence's signed matching once;
both the cyclic-next raw row and the complete physical table stay fixed.
-/
public theorem atIncoming_target_position
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {width : Nat} {width_eq : width = 2 ^ saved.meshes.refined.depth}
    {regulars : DependentVector (fun row : Fin saved.sources.entries.length =>
      {face : Fin saved.meshes.faces.regulars.length //
        (saved.meshes.faces.regularAt face).cell = (saved.sources.entries[row.val]'row.isLt).1})}
    {words : DependentVector (fun row : Fin saved.sources.entries.length =>
      saved.sources.Word width width_eq row (regulars.get row))}
    {actions : saved.sources.Actions regulars}
    {coarse : FrameSources.Prefixes actions}
    {native : DependentVector (fun row => (words.get row).Prefixes)}
    (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (incoming : FrameSources.Incoming words coarse native) (source : Fin saved.sources.positions.length)
    (sheet : Fin sheets) :
    let entry := (atIncoming payments incoming sheet source).values.endpoints.val.2
    let selected := targetTablePosition payments endpoints source ((incoming.values source).forward sheet)
    entry.position.val = selected ∧ entry.component = selected.1 := by
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let row := SourcePayments.get payments source
  let actual := atIncoming payments incoming sheet source
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  exact Fibres.target_position_of_row curve prepared charts rows retained saved next
    (payments.bank.original.get next) payments.bank.degree payments.bank.budget
    (Fibres.parameter_lower payments.bank.original next) (payments.bank.get next)
    source row.1 ((incoming.values source).forward sheet)
    (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained payments.bank source)
    actual.values.endpoints.val.2 actual.property.2 tables.lastTable

end SourcePayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
