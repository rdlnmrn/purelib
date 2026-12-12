module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath.Bottom
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Data.List.Attach
import Purelib.Data.List.Attach.Words
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells

/-! # The actual cached frame prefix ending at an original bottom interval boundary -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid
open ClearGrid (Cell Interval VerticalLine)
open FramedClearGrid (AmbientFrame)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Roots.Power.Grid (EdgeBank FrameBank)

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)} {saved : prepared.FrameSources frame walk}
  {regulars : DependentVector (fun row : Fin saved.entries.length =>
    {face : Fin faces.regulars.length // (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}

/-- The actual retained coarse prefix uses the same original bottom-cell action.

The supplied interval split is an equality of the original axis list.
The retained table first reads those same bottom cells, so taking its
original strict prefix changes neither their rows nor the stored actions.
-/
public theorem Actions.bottom_prefix (actions : saved.Actions regulars)
    (before after : List (Interval (VerticalLine.coordinate (polynomial := curve.polynomial)
      (ambient := bank.ambient)))) (split : bank.grid.xIntervals = before ++ after)
    (included : ∀ interval ∈ before, interval ∈ bank.grid.xIntervals) (sheet : Fin degree.value) :
    (Bijection.along id (actions.values.take before.length)).forward sheet =
      (Framed.bottomMatching edges saved.endpoints.2.2.1 before included).forward sheet := by
  let bottom := saved.endpoints.2.2.1
  let makeBottom := fun interval =>
    ((⟨interval, bottom.interval⟩ : Cell curve.polynomial bank.ambient), GridSide.bottom)
  let left := saved.endpoints.1.interval
  let right := saved.endpoints.2.1.interval
  let top := saved.endpoints.2.2.2.interval
  let other : List (Cell curve.polynomial bank.ambient × GridSide) :=
    bank.grid.yIntervals.map (fun interval => (⟨right, interval⟩, GridSide.right)) ++
      (bank.grid.xIntervals.reverse.map (fun interval => (⟨interval, top⟩, GridSide.top)) ++
        bank.grid.yIntervals.reverse.map (fun interval => (⟨left, interval⟩, GridSide.left)))
  let leading := before.map makeBottom
  let later := after.map makeBottom ++ other
  have shape : saved.entries = leading ++ later := saved.entries_eq.trans
    ((congrArg (fun intervals => intervals.map makeBottom ++ other) split).trans
      ((congrArg (fun cells => cells ++ other) (Map.map_append makeBottom before after)).trans
        (Append.append_assoc _ _ _)))
  let valid := fun entry member => ((saved.mem_entries entry).mp member).1
  let validAll := fun entry (member : entry ∈ leading ++ later) => valid entry (shape.symm ▸ member)
  let validLead := fun entry member => validAll entry (Membership.mem_append.mpr (.inl member))
  let validLater := fun entry member => validAll entry (Membership.mem_append.mpr (.inr member))
  let step := fun entry : {value : Cell curve.polynomial bank.ambient × GridSide //
      value.1 ∈ bank.grid.cells} => edges.sideMatching entry.val.1 entry.property entry.val.2
  let attached := saved.entries.attachWith (fun entry => entry.1 ∈ bank.grid.cells) valid
  let first := leading.attachWith (fun entry => entry.1 ∈ bank.grid.cells) validLead
  let rest := later.attachWith (fun entry => entry.1 ∈ bank.grid.cells) validLater
  have table := (congrArg (List.map step) (attachWith_ofFn saved.entries valid)).trans
    (OfFn.Basic.map_ofFn (function := fun row : Fin saved.entries.length =>
      ⟨saved.entries[row.val]'row.isLt, valid _ (List.getElem_mem row.isLt)⟩) (transform := step))
  have valuesRead : actions.values = attached.map step := by
    refine actions.values_eq.trans ((OfFn.Basic.ofFn_congr ?_).trans table.symm)
    intro row
    exact edges.sideMatching_congr (regulars.get row).property
      (faces.regularAt (regulars.get row).val).member (valid _ (List.getElem_mem row.isLt))
      (saved.entries[row.val]'row.isLt).2
  have attachedRead : attached = first ++ rest :=
    (attachWith_congr shape valid validAll).trans (attachWith_append leading later validAll)
  have actionsRead : actions.values = first.map step ++ rest.map step := valuesRead.trans
    ((congrArg (List.map step) attachedRead).trans (Map.map_append step first rest))
  have extent : (first.map step).length = before.length :=
    (Map.length_map step first).trans ((Map.length_map Subtype.val first).symm.trans
      ((congrArg List.length (attachWith_map_subtype_val leading validLead)).trans (Map.length_map _ _)))
  have prefixRead : actions.values.take before.length = first.map step :=
    (congrArg₂ (fun entries count => entries.take count) actionsRead extent.symm).trans
      (Append.take_length_append _ _)
  let lift := fun interval : {value // value ∈ bank.grid.xIntervals} =>
    (⟨makeBottom interval.val, Cell.mem_of_intervals _ _ interval.property bottom.member⟩ :
      {entry : Cell curve.polynomial bank.ambient × GridSide // entry.1 ∈ bank.grid.cells})
  let original := before.attachWith (fun interval => interval ∈ bank.grid.xIntervals) included
  have attachedPrefix : original.map lift = first :=
    attachWith_map before makeBottom included validLead
      (fun interval member => Cell.mem_of_intervals interval bottom.interval member bottom.member)
  exact (congrArg (fun values => (Bijection.along id values).forward sheet) prefixRead).trans
    ((Bijection.along_map id step first sheet).trans
      ((congrArg (fun values => (Bijection.along step values).forward sheet) attachedPrefix.symm).trans
        (Bijection.along_map step lift original sheet)))

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
