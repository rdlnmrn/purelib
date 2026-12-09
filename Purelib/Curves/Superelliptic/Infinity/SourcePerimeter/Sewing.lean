module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Sewing
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.EndpointPositions
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Polygon.Stokes

/-!
# Physical sewing of the retained source perimeter

Adjacent and closing edges identify the original infinity-table positions.
The ordered component equalities then preserve the starting component at
the actual returned physical sheet.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

section PhysicalSheetAttachment

open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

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

/-- Actual source payments and local physical table joins preserve the returned anchor component.

The readback arguments are the scalar consequences of the retained
complete-header invariant and the original endpoint-label laws. The two
corner arguments concern only adjacent original physical tables, with
the closing table evaluated at the actual returned initial sheet. No
all-sheet return preservation, native-index agreement or phase action is
an argument. The proof retains the original source order and each actual
incoming physical-sheet value.
-/
private theorem perimeter_components_of_corner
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
    (incoming : FrameSources.Incoming words coarse native)
    (sourceRead : ∀ source sheet,
      (atIncoming payments incoming sheet source).values.endpoints.val.1.component =
        (sourceTablePosition payments endpoints source ((incoming.values source).forward sheet)).1)
    (targetRead : ∀ source sheet,
      (atIncoming payments incoming sheet source).values.endpoints.val.2.component =
        (targetTablePosition payments endpoints source ((incoming.values source).forward sheet)).1)
    (corner : ∀ (source : Fin saved.sources.positions.length)
      (later : source.val + 1 < saved.sources.positions.length) (sheet : Fin sheets),
      targetTablePosition payments endpoints source ((incoming.values source).forward sheet) =
        sourceTablePosition payments endpoints ⟨source.val + 1, later⟩
          ((incoming.values ⟨source.val + 1, later⟩).forward sheet))
    (closing : ∀ sheet,
      targetTablePosition payments endpoints lastSource ((incoming.values lastSource).forward sheet) =
        sourceTablePosition payments endpoints firstSource
          ((incoming.values firstSource).forward ((FrameSources.Prefixes.returned coarse).forward sheet)))
    (sheet : Fin sheets) :
    ((sourceTablePosition payments endpoints firstSource
      ((incoming.values firstSource).forward ((FrameSources.Prefixes.returned coarse).forward sheet))).1 =
        (sourceTablePosition payments endpoints firstSource ((incoming.values firstSource).forward sheet)).1) ∧
      ∀ source : Fin saved.sources.positions.length,
        (atIncoming payments incoming sheet source).values.endpoints.val.1.component =
          (sourceTablePosition payments endpoints firstSource ((incoming.values firstSource).forward sheet)).1 := by
  have localComponent (source : Fin saved.sources.positions.length) :
      (sourceTablePosition payments endpoints source ((incoming.values source).forward sheet)).1 =
        (targetTablePosition payments endpoints source ((incoming.values source).forward sheet)).1 :=
    (sourceRead source sheet).symm.trans
      ((atIncoming_component_eq payments incoming sheet source).trans (targetRead source sheet))
  have initialComponent : ∀ (index : Nat) (bounded : index < saved.sources.positions.length),
      (sourceTablePosition payments endpoints ⟨index, bounded⟩
        ((incoming.values ⟨index, bounded⟩).forward sheet)).1 =
      (sourceTablePosition payments endpoints firstSource ((incoming.values firstSource).forward sheet)).1 := by
    intro index
    induction index with
    | zero =>
      intro bounded
      rfl
    | succ index previous =>
      intro bounded
      have earlier : index < saved.sources.positions.length :=
        (Nat.lt_succ_self index).trans bounded
      let source : Fin saved.sources.positions.length := ⟨index, earlier⟩
      have joined := congrArg (fun position : Position prepared.components.decomposition => position.1)
        (corner source bounded sheet)
      exact joined.symm.trans ((localComponent source).symm.trans (previous earlier))
  have closed := congrArg (fun position : Position prepared.components.decomposition => position.1)
    (closing sheet)
  exact ⟨closed.symm.trans ((localComponent lastSource).symm.trans
    (initialComponent lastSource.val lastSource.isLt)),
    fun source => (sourceRead source sheet).trans (initialComponent source.val source.isLt)⟩

/-- The retained native and corner sewing identifies consecutive actual infinity-table positions.

The original sheet word provides its mapped endpoint equality internally.
Both complete endpoint tuples remain the supplied Endpoints values, and
the native successor equation transports their same raw matching owner.
-/
public theorem table_positions_adjacent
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
    (incoming : FrameSources.Incoming words coarse native)
    (stored : FrameSources.SheetWords saved.occurrences incoming.values)
    (source : Fin saved.sources.positions.length)
    (later : source.val + 1 < saved.sources.positions.length) (sheet : Fin sheets) :
    targetTablePosition payments endpoints source ((incoming.values source).forward sheet) =
      sourceTablePosition payments endpoints ⟨source.val + 1, later⟩
        ((incoming.values ⟨source.val + 1, later⟩).forward sheet) := by
  let index := Fin.cast saved.sources.positions_length source
  let nextSource : Fin saved.sources.positions.length := ⟨source.val + 1, later⟩
  have sourceCast (position : Fin saved.sources.positions.length) :
      Fin.cast saved.sources.positions_length.symm (Fin.cast saved.sources.positions_length position) = position := by
    apply Fin.ext
    rfl
  let firstTables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) (sourceCast source))
      (BoundaryGrid.Endpoints.get endpoints index)
  let lastTables : EndpointTables.AtSource payments.bank.original
      (Fin.cast saved.sources.positions_length nextSource) nextSource :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original
      (Fin.cast saved.sources.positions_length nextSource)) (sourceCast nextSource))
      (BoundaryGrid.Endpoints.get endpoints (Fin.cast saved.sources.positions_length nextSource))
  have below : index.val + 1 < saved.sources.keys.length := later.trans_eq saved.sources.positions_length
  have nextIndex : Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index =
      Fin.cast saved.sources.positions_length nextSource := by
    apply Fin.ext
    exact congrArg Fin.val
      (Fin.Cyclic.Successor.cyclicSuccessor_of_lt saved.sources.keys_positive index below)
  have firstBound : source.val < (stored.get sheet).length :=
    source.isLt.trans_eq (stored.length sheet).symm
  have nextBound : nextSource.val < (stored.get sheet).length :=
    nextSource.isLt.trans_eq (stored.length sheet).symm
  have firstRead := stored.get_source sheet source firstBound
  have nextRead := stored.get_source sheet nextSource nextBound
  have joined := (FrameSources.SheetWords.endpoints incoming stored sheet).get_adjacent source.val
    (later.trans_eq (stored.length sheet).symm)
  have sewn : (saved.realized.identified.occurrenceEdge (saved.occurrences.get source)
        ((incoming.values source).forward sheet)).finish =
      (saved.realized.identified.occurrenceEdge (saved.occurrences.get nextSource)
        ((incoming.values nextSource).forward sheet)).start :=
    (congrArg OrientedEdge.finish firstRead).symm.trans
      (joined.trans (congrArg OrientedEdge.start nextRead))
  exact EndpointTables.position_join payments.bank.original source nextSource nextIndex firstTables lastTables
    ((incoming.values source).forward sheet) ((incoming.values nextSource).forward sheet) sewn

/-- The actual closing physical seam identifies its infinity table with the first at the returned sheet.

The original last-edge and returned-sheet first-edge readbacks meet at
one retained common anchor. The complete first and cyclic-target tables
retain their original raw row and all physical root-program caches.
-/
public theorem table_positions_closing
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
    (incoming : FrameSources.Incoming words coarse native)
    (stored : FrameSources.SheetWords saved.occurrences incoming.values) (sheet : Fin sheets) :
    targetTablePosition payments endpoints lastSource ((incoming.values lastSource).forward sheet) =
      sourceTablePosition payments endpoints firstSource
        ((incoming.values firstSource).forward ((FrameSources.Prefixes.returned coarse).forward sheet)) := by
  let index := Fin.cast saved.sources.positions_length lastSource
  let firstIndex := Fin.cast saved.sources.positions_length firstSource
  have sourceCast (position : Fin saved.sources.positions.length) :
      Fin.cast saved.sources.positions_length.symm (Fin.cast saved.sources.positions_length position) = position := by
    apply Fin.ext
    rfl
  let firstTables : EndpointTables.AtSource payments.bank.original index lastSource :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) (sourceCast lastSource))
      (BoundaryGrid.Endpoints.get endpoints index)
  let lastTables : EndpointTables.AtSource payments.bank.original firstIndex firstSource :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original firstIndex) (sourceCast firstSource))
      (BoundaryGrid.Endpoints.get endpoints firstIndex)
  have lastRead : lastSource.val + 1 = saved.sources.positions.length :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt positions_positive)
  have lastKey : index.val + 1 = saved.sources.keys.length := lastRead.trans saved.sources.positions_length
  have notBelow : ¬ index.val + 1 < saved.sources.keys.length := by
    intro below
    exact (Nat.lt_irrefl saved.sources.keys.length)
      (Eq.mp (congrArg (fun value : Nat => value < saved.sources.keys.length) lastKey) below)
  have nextIndex : Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index = firstIndex := by
    apply Fin.ext
    exact congrArg Fin.val
      (Fin.Cyclic.Successor.cyclicSuccessor_of_not_lt saved.sources.keys_positive index notBelow)
  let returned := (FrameSources.Prefixes.returned coarse).forward sheet
  have lastBound : lastSource.val < (stored.get sheet).length :=
    lastSource.isLt.trans_eq (stored.length sheet).symm
  have firstBound : firstSource.val < (stored.get returned).length :=
    firstSource.isLt.trans_eq (stored.length returned).symm
  have lastEdge := stored.get_source sheet lastSource lastBound
  have firstEdge := stored.get_source returned firstSource firstBound
  have lastEndpoint := (FrameSources.SheetWords.endpoints incoming stored sheet).get_last
    ⟨lastSource.val, lastBound⟩ (lastRead.trans (stored.length sheet).symm)
  have firstEndpoint := (FrameSources.SheetWords.endpoints incoming stored returned).get_first
    ⟨firstSource.val, firstBound⟩ rfl
  have sewn : (saved.realized.identified.occurrenceEdge (saved.occurrences.get lastSource)
        ((incoming.values lastSource).forward sheet)).finish =
      (saved.realized.identified.occurrenceEdge (saved.occurrences.get firstSource)
        ((incoming.values firstSource).forward returned)).start :=
    (congrArg OrientedEdge.finish lastEdge).symm.trans
      (lastEndpoint.trans (firstEndpoint.symm.trans (congrArg OrientedEdge.start firstEdge)))
  exact EndpointTables.position_join payments.bank.original lastSource firstSource nextIndex firstTables lastTables
    ((incoming.values lastSource).forward sheet)
    ((incoming.values firstSource).forward ((FrameSources.Prefixes.returned coarse).forward sheet)) sewn

/-- The actual retained perimeter return preserves every original anchor component.

The original payments supply endpoint component equality and complete
row ownership. Their scalar endpoint readbacks consume the same physical
tables, while the retained SheetWords path supplies adjacent and closing
seams. The final initial-sheet argument is the actual coarse returned
sheet. No geometric sewing, component preservation or phase-action proof
is supplied by a caller.
-/
private theorem perimeter_components_preserved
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
    (incoming : FrameSources.Incoming words coarse native)
    (stored : FrameSources.SheetWords saved.occurrences incoming.values)
    (sheet : Fin sheets) :
    ((sourceTablePosition payments endpoints firstSource
      ((incoming.values firstSource).forward ((FrameSources.Prefixes.returned coarse).forward sheet))).1 =
        (sourceTablePosition payments endpoints firstSource ((incoming.values firstSource).forward sheet)).1) ∧
      ∀ source : Fin saved.sources.positions.length,
        (atIncoming payments incoming sheet source).values.endpoints.val.1.component =
          (sourceTablePosition payments endpoints firstSource ((incoming.values firstSource).forward sheet)).1 := by
  exact perimeter_components_of_corner payments endpoints incoming
    (fun source sheet => (atIncoming_source_position payments endpoints incoming source sheet).2)
    (fun source sheet => (atIncoming_target_position payments endpoints incoming source sheet).2)
    (fun source later sheet => table_positions_adjacent payments endpoints incoming stored source later sheet)
    (fun sheet => table_positions_closing payments endpoints incoming stored sheet) sheet

/-- The original automatically prepared perimeter return preserves each anchor component.

All physical endpoint tables, words, action prefixes, incoming sheets and
materialized paths are read from this same retained SourcePayments value.
The existing endpoint-header and physical sewing laws supply every proof
internally; no caller certificate or second preparation is needed.
-/
public theorem returned_component (payments : SourcePayments saved initial requested) (sheet : Fin sheets) :
    (sourceTablePosition payments payments.endpoints firstSource
      ((payments.incoming.values firstSource).forward
        ((FrameSources.Prefixes.returned payments.coarse).forward sheet))).1 =
      (sourceTablePosition payments payments.endpoints firstSource
        ((payments.incoming.values firstSource).forward sheet)).1 := by
  exact (perimeter_components_preserved
    (width := 2 ^ saved.meshes.refined.depth) (width_eq := rfl)
    (regulars := payments.regulars) (words := payments.words) (actions := payments.actions)
    (coarse := payments.coarse) (native := payments.native)
    payments payments.endpoints payments.incoming payments.sheetWords sheet).1

/-- The actual source Point at any bounded frame position has the same component as its initial sheet.

The saved ordered physical word and original endpoint tables supply the
successive joins. The selected Point stays at its actual propagated sheet
and retained position.
-/
public theorem source_component (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (source : Fin saved.sources.positions.length) :
    (atIncoming payments payments.incoming sheet source).values.endpoints.val.1.component =
      (sourceTablePosition payments payments.endpoints firstSource
        ((payments.incoming.values firstSource).forward sheet)).1 :=
  (perimeter_components_preserved
    (width := 2 ^ saved.meshes.refined.depth) (width_eq := rfl)
    (regulars := payments.regulars) (words := payments.words) (actions := payments.actions)
    (coarse := payments.coarse) (native := payments.native)
    payments payments.endpoints payments.incoming payments.sheetWords sheet).2 source

end SourcePayments

end PhysicalSheetAttachment

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
