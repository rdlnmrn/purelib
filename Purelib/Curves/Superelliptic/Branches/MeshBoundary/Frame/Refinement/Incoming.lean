module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Prefixes
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.Words
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Separation

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Branches
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {sheets depth extra : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {coarse : Refinement cells depth} {fine : Refinement cells (depth + extra)}
  {coarseExteriors : Exteriors coarse} {fineExteriors : Exteriors fine}
  {coarseSewing : coarseExteriors.Sewing} {fineSewing : fineExteriors.Sewing}
  {coarseVertices : VertexBank coarse} {fineVertices : VertexBank fine}
  {coarseIdentified : coarseSewing.Vertices coarseVertices}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {coarseMeshes : coarseIdentified.Meshes} {fineMeshes : fineIdentified.Meshes}
  {coarseAssembly : Incidence coarseMeshes} {fineAssembly : Incidence fineMeshes}
  {coarseNeighbors fineNeighbors : faces.NeighborBank}
  {coarseSides : coarseSewing.Sides coarseNeighbors} {fineSides : fineSewing.Sides fineNeighbors}
  {coarseBoundary : coarseAssembly.BoundaryPreparation coarseSides}
  {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
  {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

variable {original : coarseBoundary.FrameSources frame walk}
  {refined : fineBoundary.FrameSources frame walk}
  {originalRegulars : DependentVector (fun row : Fin original.entries.length =>
    {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (original.entries[row.val]'row.isLt).1})}
  {refinedRegulars : DependentVector (fun row : Fin refined.entries.length =>
    {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (refined.entries[row.val]'row.isLt).1})}
  {originalActions : original.Actions originalRegulars} {refinedActions : refined.Actions refinedRegulars}

/-- Retain the same ordered cell-side table at both native refinement depths. -/
private theorem same_entries (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) : refined.entries = original.entries := by
  rw [refined.entries_eq, original.entries_eq, refined.endpoints_eq, original.endpoints_eq]

/-- The matched row has the identical original regular face and orientation. -/
private theorem same_row (originalRegulars : DependentVector (fun row : Fin original.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (original.entries[row.val]'row.isLt).1}))
    (refinedRegulars : DependentVector (fun row : Fin refined.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (refined.entries[row.val]'row.isLt).1}))
    (originalRow : Fin original.entries.length) (refinedRow : Fin refined.entries.length)
    (same : refinedRow.val = originalRow.val) :
    (refinedRegulars.get refinedRow).val = (originalRegulars.get originalRow).val ∧
      (refined.entries[refinedRow.val]'refinedRow.isLt).2 =
        (original.entries[originalRow.val]'originalRow.isLt).2 := by
  have entry := getElem_congr (same_entries original refined) same refinedRow.isLt
  have cell := (refinedRegulars.get refinedRow).property.trans
    ((congrArg Prod.fst entry).trans (originalRegulars.get originalRow).property.symm)
  refine ⟨?_, congrArg Prod.snd entry⟩
  by_cases face : (refinedRegulars.get refinedRow).val = (originalRegulars.get originalRow).val
  · exact face
  · have separated := faces.regularAt_separated _ _ face
    exact (separated.ne (faces.regularAt (refinedRegulars.get refinedRow).val).cell.box_proper
      (congrArg ClearGrid.Cell.box cell)).elim

/-- Both cached coarse-action words read the same original grid moves in order. -/
private theorem same_actions (originalActions : original.Actions originalRegulars)
    (refinedActions : refined.Actions refinedRegulars) : refinedActions.values = originalActions.values := by
  refine refinedActions.values_eq.trans ((OfFn.Basic.ofFn_congr_size
    (congrArg List.length (same_entries original refined)) _ _ ?_).trans originalActions.values_eq.symm)
  intro fineRow coarseRow same
  have owners := same_row originalRegulars refinedRegulars coarseRow fineRow same
  exact congrArg₂ (Side.matching fine) owners.1 owners.2

/-- The stored fine return is the same bijection as the stored original return.

Both prefix tables use the same ordered original faces and side actions.
This equality relates their retained return values with the original sheet
labels and has no premise about the lengths of their stored components.
-/
public theorem refinement_returned_eq (originalPrefixes : Prefixes originalActions)
    (refinedPrefixes : Prefixes refinedActions) : refinedPrefixes.returned = originalPrefixes.returned :=
  refinedPrefixes.2.1.property.1.trans
    ((congrArg (Fin.Bijection.along id) (same_actions originalActions refinedActions)).trans
      originalPrefixes.2.1.property.1.symm)

variable {originalWords : DependentVector (fun row =>
    original.Word (2 ^ depth) rfl row (originalRegulars.get row))}
  {refinedWords : DependentVector (fun row =>
    refined.Word (2 ^ (depth + extra)) rfl row (refinedRegulars.get row))}
  {originalPrefixes : Prefixes originalActions} {refinedPrefixes : Prefixes refinedActions}
  {originalNative : DependentVector (fun row => (originalWords.get row).Prefixes)}
  {refinedNative : DependentVector (fun row => (refinedWords.get row).Prefixes)}

/-- The fine cached incoming label is the retained subdivision's label at the actual bounded child.

Both incoming tables read the same ordered coarse-side actions and start
corner. Inside the row, complete prior descendant blocks preserve the
original coarse prefix and the selected block uses its saved strict prefix.
-/
public theorem subdivision_incoming (originalOccurrences : original.SourceOccurrences)
    (originalIncoming : Incoming originalWords originalPrefixes originalNative)
    (refinedIncoming : Incoming refinedWords refinedPrefixes refinedNative)
    (refines : RefinesSides coarse fine) (row : Fin original.entries.length)
    (source : Fin (2 ^ depth)) (start : Fin degree.value)
    {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors
      (originalOccurrences.get (original.sourceIndex (2 ^ depth) rfl row source)) extra
      ((originalIncoming.values (original.sourceIndex (2 ^ depth) rfl row source)).forward start) intervals)
    (child : Fin (2 ^ extra)) :
    (refinedIncoming.values
      (refinementSource original refined (original.sourceIndex (2 ^ depth) rfl row source) child)).forward start =
      word.incoming (Fin.cast word.edges_length.symm child) := by
  let oldIndex := original.sourceIndex (2 ^ depth) rfl row source
  let occurrence := originalOccurrences.get oldIndex
  let fineRow := Fin.cast (congrArg List.length (same_entries original refined)).symm row
  have fineWidth : 2 ^ extra * 2 ^ depth = 2 ^ (depth + extra) :=
    (Nat.mul_comm (2 ^ extra) (2 ^ depth)).trans (Nat.pow_add 2 depth extra).symm
  let fineChild := Fin.cast fineWidth (Fin.Product.Code.encode source child)
  have cut : fineChild.val = source.val * 2 ^ extra + child.val :=
    congrArg (fun value => value + child.val) (Nat.mul_comm (2 ^ extra) source.val)
  have position : refined.sourceIndex (2 ^ (depth + extra)) rfl fineRow fineChild =
      refinementSource original refined oldIndex child := by
    apply Fin.ext
    refine Eq.trans ?_ (refinementSource_val original refined oldIndex child).symm
    change row.val * 2 ^ (depth + extra) + (2 ^ extra * source.val + child.val) =
      2 ^ extra * (row.val * 2 ^ depth + source.val) + child.val
    rw [Nat.pow_add, Nat.mul_add, Nat.add_assoc]
    exact congrArg (fun value => value + (2 ^ extra * source.val + child.val))
      ((Nat.mul_assoc row.val (2 ^ depth) (2 ^ extra)).symm.trans (Nat.mul_comm _ _))
  let side := (original.entries[row.val]'row.isLt).2
  let oldFace := (originalRegulars.get row).val
  let fineFace := (refinedRegulars.get fineRow).val
  let fineSide := (refined.entries[fineRow.val]'fineRow.isLt).2
  have owners := same_row originalRegulars refinedRegulars row fineRow (Eq.refl row.val)
  have occurrenceFace : occurrence.face = oldFace :=
    (congrArg Occurrence.face (originalOccurrences.get_eq oldIndex)).trans
      (original.occurrenceAt_face (2 ^ depth) rfl row (originalRegulars.get row) source)
  have fineOwner : fineFace = occurrence.face := owners.1.trans occurrenceFace.symm
  let oldSeed := (Side.startCorner coarse oldFace side).label
    ((Fin.Bijection.along id (originalActions.values.take row.val)).forward start)
  let fineSeed := (Side.startCorner fine fineFace fineSide).label
    ((Fin.Bijection.along id (refinedActions.values.take fineRow.val)).forward start)
  have wholeSeed : fineSeed = oldSeed :=
    (congrArg (Side.startCorner fine fineFace fineSide).label
      (congrArg (fun actions : List (Fin.Bijection degree.value degree.value) =>
        (Fin.Bijection.along id (actions.take row.val)).forward start)
        (same_actions originalActions refinedActions))).trans
      (congrArg₂ (fun face orientation => (Side.startCorner coarse face orientation).label
        ((Fin.Bijection.along id (originalActions.values.take row.val)).forward start)) owners.1 owners.2)
  let keys := side.edges depth (faces.regularAt occurrence.face).cell.box
  let nativeSource : Fin keys.length :=
    ⟨source.val, source.isLt.trans_eq
      (side.edges_length depth (faces.regularAt occurrence.face).cell.box).symm⟩
  have cellRead : (faces.regularAt occurrence.face).cell = (original.entries[row.val]'row.isLt).1 :=
    (congrArg (fun face => (faces.regularAt face).cell) occurrenceFace).trans (originalRegulars.get row).property
  have keyRead : keys[nativeSource.val]'nativeSource.isLt = occurrence.key :=
    (getElem_congr (congrArg (fun cell : ClearGrid.Cell curve.polynomial bank.ambient =>
      side.edges depth cell.box) cellRead)
      (Eq.refl source.val) nativeSource.isLt).trans
      (((congrArg Occurrence.key (originalOccurrences.get_eq oldIndex)).trans
        ((original.occurrenceAt_key (2 ^ depth) rfl row source).trans
          (original.nativeIndex_key (2 ^ depth) rfl row source))).symm)
  let oldWord := originalWords.get row
  let fineWord := refinedWords.get fineRow
  have oldKeys : oldWord.keys = keys :=
    oldWord.keys_side.trans
      (congrArg (fun face => side.edges depth (faces.regularAt face).cell.box) occurrenceFace.symm)
  have fineKeys : fineWord.keys = side.edges (depth + extra) (faces.regularAt occurrence.face).cell.box :=
    fineWord.keys_side.trans
      (congrArg₂ (fun face (direction : GridSide) => direction.edges (depth + extra) (faces.regularAt face).cell.box)
        fineOwner owners.2)
  have oldLabel :=
    ((originalIncoming.source_forward row source start).trans
      (oldWord.located.matching_take oldSeed source.val)).trans
      (congrArg₂ (fun face (keys : List PreparedBoxBoundary.Edge) =>
        (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (coarse.moves face).entries)
          (keys.take source.val)).forward oldSeed) occurrenceFace.symm oldKeys)
  have fineLabel :=
    ((refinedIncoming.source_forward fineRow fineChild start).trans
      (fineWord.located.matching_take fineSeed fineChild.val)).trans
      (congrArg₂ (fun face (keys : List PreparedBoxBoundary.Edge) =>
        (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves face).entries)
          (keys.take fineChild.val)).forward fineSeed) fineOwner fineKeys)
  have within := word.incoming_side_prefix refines side nativeSource child oldSeed keyRead oldLabel.symm
  let finePrefix := fun count label =>
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries)
      ((side.edges (depth + extra) (faces.regularAt occurrence.face).cell.box).take count)).forward label
  exact (congrArg (fun index => (refinedIncoming.values index).forward start) position.symm).trans
    (fineLabel.trans ((congrArg₂ finePrefix cut wholeSeed).trans within))

/-- Read the retained fine incoming label at a bounded child of a supplied original source.

The original source is decoded at its stored row and native slot.
The same signed occurrence, starting sheet and subdivision remain the
inputs to the original row-indexed matching law.
-/
public theorem subdivision_incoming_at (originalOccurrences : original.SourceOccurrences)
    (originalIncoming : Incoming originalWords originalPrefixes originalNative)
    (refinedIncoming : Incoming refinedWords refinedPrefixes refinedNative)
    (refines : RefinesSides coarse fine) (source : Fin original.positions.length)
    (start : Fin degree.value)
    {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra
      ((originalIncoming.values source).forward start) intervals)
    (child : Fin (2 ^ extra)) :
    (refinedIncoming.values (refinementSource original refined source child)).forward start =
      word.incoming (Fin.cast word.edges_length.symm child) := by
  let coordinate := original.coordinate (2 ^ depth) rfl source
  have transport (picked : Fin original.positions.length)
      (read : original.sourceIndex (2 ^ depth) rfl coordinate.1 coordinate.2 = picked)
      (pickedWord : Occurrence.Subdivision fineExteriors (originalOccurrences.get picked) extra
        ((originalIncoming.values picked).forward start) intervals) :
      (refinedIncoming.values (refinementSource original refined picked child)).forward start =
        pickedWord.incoming (Fin.cast pickedWord.edges_length.symm child) := by
    subst picked
    exact subdivision_incoming originalOccurrences originalIncoming refinedIncoming refines
      coordinate.1 coordinate.2 start pickedWord child
  exact transport source (original.sourceIndex_coordinate (2 ^ depth) rfl source) word

/-- The original initial sheet reaches the child through its retained fine incoming action.

The supplied subdivision links the pointed child's native strict prefix to
the actual fine source cache. Both actions therefore read the same
physical incoming sheet at that signed child.
-/
public theorem subdivision_child_incoming (originalOccurrences : original.SourceOccurrences)
    (originalIncoming : Incoming originalWords originalPrefixes originalNative)
    (refinedIncoming : Incoming refinedWords refinedPrefixes refinedNative)
    (refines : RefinesSides coarse fine) (source : Fin original.positions.length)
    (start : Fin degree.value)
    {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra
      ((originalIncoming.values source).forward start) intervals)
    (child : Fin (2 ^ extra)) :
    (refinedIncoming.values (refinementSource original refined source child)).forward start =
      ((originalOccurrences.get source).childSheetTransport fine child).forward
        ((originalIncoming.values source).forward start) :=
  (subdivision_incoming_at originalOccurrences originalIncoming refinedIncoming refines source start word child).trans
    (word.incoming_child_eq child)

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
