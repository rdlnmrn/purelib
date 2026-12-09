module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Components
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
import Purelib.RootIsolation.Power.Mesh.Transport

/-!
# Incoming sheets and endpoint positions of retained source payments

The original incoming action selects the same stored physical-sheet payment.
Both endpoint positions read its original tables at the signed sheet labels.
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

/-- Read the retained source payment at its actual propagated local physical sheet.

The original incoming cache includes the coarse prefix, original corner
classification and signed native prefix. The source position and complete
all-sheet row remain unchanged; this operation only reads that row's
stored outcome and never prepares a Point, q fibre, inverse or transport.
-/
@[expose] public def atIncoming (payments : SourcePayments saved initial requested)
    (incoming : FrameSources.Incoming words coarse native) (sheet : Fin sheets)
    (source : Fin saved.sources.positions.length) :
    SourceVertexPayments saved payments.branch source (SourcePayments.get payments source).1
      ((FrameSources.Incoming.values incoming source).forward sheet) initial requested payments.bank :=
  let actual := SourcePayments.get payments source
  actual.2.get ((FrameSources.Incoming.values incoming source).forward sheet)

/-- The actual incoming physical sheet retains both complete original endpoint-row owners.

The source is the same bounded signed occurrence. The target header is
its actual cyclic successor, including the closing occurrence; no next
source or local sheet is recovered from scalar coordinate equality.
-/
private theorem atIncoming_headers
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
    (incoming : FrameSources.Incoming words coarse native) (sheet : Fin sheets)
    (source : Fin saved.sources.positions.length) :
    HEq (ComponentPoint.cacheHeader (atIncoming payments incoming sheet source).values.endpoints.val.1)
      (Fibres.ParameterBank.sourceHeader curve prepared charts rows retained payments.bank source) ∧
    HEq (ComponentPoint.cacheHeader (atIncoming payments incoming sheet source).values.endpoints.val.2)
      (Fibres.ParameterBank.targetHeader curve prepared charts rows retained payments.bank source) :=
  (atIncoming payments incoming sheet source).property

/-- The propagated incoming sheet's actual paid word preserves its endpoint component.

The original retained word and genuine branch payments supply the
component equation. The same returned endpoints also retain the complete
source and cyclic-target row ownership; no native or corner agreement is
assumed from their q budgets or scalar coordinates.
-/
public theorem atIncoming_component_eq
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
    (incoming : FrameSources.Incoming words coarse native) (sheet : Fin sheets)
    (source : Fin saved.sources.positions.length) :
    (atIncoming payments incoming sheet source).values.endpoints.val.1.component =
      (atIncoming payments incoming sheet source).values.endpoints.val.2.component :=
  ComponentSampling.PaidVertices.component_eq saved.radius payments.branch
    (atIncoming payments incoming sheet source).values

/-- The original signed-source vector is nonempty because its retained key word is nonempty. -/
public theorem positions_positive : 0 < saved.sources.positions.length :=
  saved.sources.keys_positive.trans_eq saved.sources.positions_length.symm

/-- The first original signed occurrence, with its retained native position bound. -/
@[expose] public def firstSource : Fin saved.sources.positions.length := ⟨0, positions_positive⟩

/-- The last original signed occurrence, including the actual closing edge. -/
@[expose] public def lastSource : Fin saved.sources.positions.length :=
  ⟨saved.sources.positions.length - 1, Nat.sub_lt positions_positive (by decide)⟩

/-- Read one source table's original physical inverse position without preparing another table.

The whole endpoint tuple is transported only along the original bounded
source-index identity. The actual source row, physical vertex programs
and matching cache remain those retained by the supplied Endpoints value.
-/
@[expose] public def sourceTablePosition
    (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (source : Fin saved.sources.positions.length) (localSheet : Fin sheets) :
    Position prepared.components.decomposition := by
  let index := Fin.cast saved.sources.positions_length source
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  exact Fibre.tablePosition (payments.bank.original.get index) source tables.firstTable localSheet

/-- Read the cyclic target table at this same occurrence's actual signed outgoing physical label.

The infinity matching is the original next row. The physical table stays
on this occurrence's face, and the original signed matching acts once;
no second source-sheet map or corner lookup is inserted.
-/
@[expose] public def targetTablePosition
    (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (source : Fin saved.sources.positions.length) (localSheet : Fin sheets) :
    Position prepared.components.decomposition := by
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := by
    apply Fin.ext
    rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  exact Fibre.tablePosition (payments.bank.original.get next) source tables.lastTable
    ((Mesh.EdgeBank.signedMatching
      (saved.occurrences.get source).entry.1 (saved.occurrences.get source).entry.2).forward localSheet)

end SourcePayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
