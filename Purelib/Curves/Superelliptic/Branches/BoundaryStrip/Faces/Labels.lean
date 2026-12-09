module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Points
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Product
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Filter
import Purelib.Data.List.Reverse
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Exact native labels and direct complementary-index lookup read the
same actual materialized new outer-point bank without another producer. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

/-- Filtering actual retained entries commutes with their exact original scalar key readings. -/
private theorem entry_filter_keys {polygon : Polygon path} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count interior : Nat) (entries : List (RefinedEntry polygon extra saved))
    (readings : ∀ entry ∈ entries, entry.parent.count = interior + 1 ∧
      entry.parent.index.val = count - (entry.parent.slot.val + 1)) :
    (entries.filter (fun entry => decide (entry.index.val + 1 < entry.parent.count))).map
        (fun entry => interior * entry.parent.index.val + entry.index.val) =
      ((entries.map (fun entry => (entry.parent.slot.val, entry.index.val))).filter
        (fun pair => decide (pair.2 + 1 < interior + 1))).map
          (fun pair => interior * (count - (pair.1 + 1)) + pair.2) := by
  revert readings
  induction entries with
  | nil => intro _readings; rfl
  | cons entry remaining previous =>
      intro readings
      have head := readings entry (List.Mem.head remaining)
      have tail := previous (fun value member => readings value (List.Mem.tail entry member))
      have value : interior * entry.parent.index.val + entry.index.val =
          interior * (count - (entry.parent.slot.val + 1)) + entry.index.val :=
        congrArg (fun index => interior * index + entry.index.val) head.2
      cases chosen : decide (entry.index.val + 1 < entry.parent.count) with
      | false =>
          have rejected : ¬ decide (entry.index.val + 1 < entry.parent.count) = true :=
            fun accepted => Bool.noConfusion (chosen.symm.trans accepted)
          have chosenKey : decide (entry.index.val + 1 < interior + 1) = false :=
            (congrArg (fun size => decide (entry.index.val + 1 < size)) head.1).symm.trans chosen
          have rejectedKey : ¬ decide (entry.index.val + 1 < interior + 1) = true :=
            fun accepted => Bool.noConfusion (chosenKey.symm.trans accepted)
          exact (congrArg
            (List.map (fun value : RefinedEntry polygon extra saved =>
              interior * value.parent.index.val + value.index.val))
            (Filter.filter_cons_of_neg rejected)).trans
              (tail.trans (congrArg
                (List.map (fun pair : Nat × Nat => interior * (count - (pair.1 + 1)) + pair.2))
                (Filter.filter_cons_of_neg rejectedKey)).symm)
      | true =>
          have chosenKey : decide (entry.index.val + 1 < interior + 1) = true :=
            (congrArg (fun size => decide (entry.index.val + 1 < size)) head.1).symm.trans chosen
          exact (congrArg
            (List.map (fun value : RefinedEntry polygon extra saved =>
              interior * value.parent.index.val + value.index.val))
            (Filter.filter_cons_of_pos chosen)).trans
              ((congrArg₂ List.cons value tail).trans
                (congrArg
                  (List.map (fun pair : Nat × Nat => interior * (count - (pair.1 + 1)) + pair.2))
                  (Filter.filter_cons_of_pos
                    (predicate := fun pair : Nat × Nat => decide (pair.2 + 1 < interior + 1))
                    (head := (entry.parent.slot.val, entry.index.val)) chosenKey)).symm)

/-- The same original entry spine has its retained native count, reversed parent coordinates and rectangle word. -/
private theorem entry_indices {polygon : Polygon path} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved) :
    (∀ entry ∈ indexed.2.val, entry.parent.count = width ∧
      entry.parent.index.val = count - (entry.parent.slot.val + 1)) ∧
    indexed.2.val.map (fun entry => (entry.parent.slot.val, entry.index.val)) =
      (List.ofFn (fun slot : Fin count =>
        List.ofFn (fun position : Fin width => (slot.val, position.rev.val)))).flatten := by
  have parentCount (parent : RefinedParent polygon extra saved) : parent.count = width :=
    parent.count_eq.trans ((congrArg List.length parent.children_eq).trans
      ((Subdivision.dyadicEdges_length extra parent.original.2.left parent.original.2.right).trans
        width_eq.symm))
  have savedCount : saved.val.length = count :=
    (congrArg List.length saved.property).trans
      ((Reverse.length_reverse _).trans
        ((OfFn.Basic.length_ofFn (function := subdivision polygon)).trans count_eq.symm))
  have readings : ∀ entry ∈ indexed.2.val, entry.parent.count = width ∧
      entry.parent.index.val = count - (entry.parent.slot.val + 1) := by
    intro entry member
    have parent := indexed.2.property.2 entry member
    have actual : ((indexed.1.val entry.parent.slot).index).val =
        (((prepareOuterSubdivision polygon extra saved).1.val entry.parent.slot).index).val :=
      congrArg (fun retained : OuterSubdivision polygon extra saved =>
        ((retained.1.val entry.parent.slot).index).val) indexed_eq
    have source := prepareOuterSubdivision_parent_index polygon extra saved entry.parent.slot
    exact ⟨parentCount entry.parent,
      (congrArg (fun value : RefinedParent polygon extra saved => value.index.val) parent).trans
        (actual.trans (source.trans
          (congrArg (fun size => size - (entry.parent.slot.val + 1)) count_eq).symm))⟩
  have rectangle : indexed.2.val.map (fun entry => (entry.parent.slot.val, entry.index.val)) =
      (List.ofFn (fun slot : Fin count =>
        List.ofFn (fun position : Fin (width) => (slot.val, position.rev.val)))).flatten := by
    refine indexed.2.property.1.trans (congrArg List.flatten ?_)
    apply OfFn.Basic.ofFn_congr_size savedCount
    intro first last sameSlot
    apply OfFn.Basic.ofFn_congr_size (parentCount (indexed.1.val first))
    intro firstPosition lastPosition samePosition
    apply Prod.ext
    · exact sameSlot
    · change (indexed.1.val first).count - (firstPosition.val + 1) =
        width - (lastPosition.val + 1)
      exact congrArg₂ (fun size position : Nat => size - (position + 1))
        (parentCount (indexed.1.val first)) samePosition
  exact ⟨readings, rectangle⟩

/-- The actual produced original entry bank has exactly the complementary row-major interior code word. -/
private theorem filtered_entry_keys {polygon : Polygon path} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved) :
    (indexed.2.val.filter (fun entry => decide (entry.index.val + 1 < entry.parent.count))).map
        (fun entry => interior * entry.parent.index.val + entry.index.val) =
      List.ofFn (fun code : Fin (interior * count) => code.rev.val) := by
  have indices := entry_indices count count_eq (interior + 1) interior_eq indexed indexed_eq
  exact (entry_filter_keys count interior indexed.2.val indices.1).trans
    ((congrArg
      (fun keys : List (Nat × Nat) =>
        (keys.filter (fun pair => decide (pair.2 + 1 < interior + 1))).map
          (fun pair => interior * (count - (pair.1 + 1)) + pair.2)) indices.2).trans
      (OfFn.filter_last_reversed_product count interior))

namespace OuterSubdivision

/-- The full saved child-entry spine enumerates its exact complementary native row-major keys.

The same original parent and child spines supply their retained dimensions
and reversed coordinates. Mapping those actual scalar readings preserves
every occurrence, including the final child removed by the point filter.
-/
public theorem entries_keys
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    : indexed.2.val.map (fun entry => width * entry.parent.index.val + entry.index.val) =
      List.ofFn (fun code : Fin (width * count) => code.rev.val) := by
  have indices := entry_indices count count_eq width width_eq indexed indexed_eq
  let reading : Nat × Nat → Nat := fun pair => width * (count - (pair.1 + 1)) + pair.2
  let rows := fun slot : Fin count =>
    List.ofFn (fun position : Fin width => (slot.val, position.rev.val))
  have adjusted : indexed.2.val.map (fun entry => width * entry.parent.index.val + entry.index.val) =
      (indexed.2.val.map (fun entry => (entry.parent.slot.val, entry.index.val))).map reading :=
    (Map.map_congr_left (fun entry member =>
      congrArg (fun row => width * row + entry.index.val) (indices.1 entry member).2)).trans
        (Map.map_map reading (fun entry => (entry.parent.slot.val, entry.index.val)) indexed.2.val).symm
  have mapped : ((List.ofFn rows).flatten).map reading =
      (List.ofFn (fun row : Fin count =>
        List.ofFn (fun column : Fin width => width * row.rev.val + column.rev.val))).flatten :=
    (Flatten.map_flatten reading (List.ofFn rows)).trans
      (congrArg List.flatten
        ((OfFn.Basic.map_ofFn (function := rows) (transform := List.map reading)).trans
          (OfFn.Basic.ofFn_congr (fun row => OfFn.Basic.map_ofFn
            (function := fun position : Fin width => (row.val, position.rev.val)) (transform := reading)))))
  exact adjusted.trans ((congrArg (List.map reading) indices.2).trans
    (mapped.trans (OfFn.reversed_product_codes count width)))

/-- The same full saved entry bank has one original occurrence for each retained native child. -/
public theorem entries_length
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    : indexed.2.val.length = width * count :=
  (Map.length_map (fun entry => width * entry.parent.index.val + entry.index.val) indexed.2.val).symm.trans
    ((congrArg List.length (entries_keys polygon count count_eq width width_eq indexed indexed_eq)).trans
      OfFn.Basic.length_ofFn)

/-- Read one original full saved child entry at its complementary native code without preparing or searching.

Both original dimensions are actual supplied values. Only the bound proof
uses the produced-bank identity; the result is the same complete retained
list entry, with its original parent, interval and normalized scalars.
-/
public def entryAtCode
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (code : Fin (width * count)) : RefinedEntry polygon extra saved :=
  indexed.2.val[code.rev.val]'(code.rev.isLt.trans_eq
    (entries_length polygon count count_eq width width_eq indexed indexed_eq).symm)

/-- The direct full-entry lookup reads its exact original native row-major scalar key. -/
public theorem entryAtCode_key
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (code : Fin (width * count)) :
    let selected := entryAtCode polygon count count_eq width width_eq indexed indexed_eq code
    width * selected.parent.index.val + selected.index.val = code.val := by
  let key : RefinedEntry polygon extra saved → Nat :=
    fun entry => width * entry.parent.index.val + entry.index.val
  have length := entries_length polygon count count_eq width width_eq indexed indexed_eq
  have bound : code.rev.val < indexed.2.val.length := code.rev.isLt.trans_eq length.symm
  have mappedBound : code.rev.val < (indexed.2.val.map key).length :=
    bound.trans_eq (Map.length_map key indexed.2.val).symm
  have targetBound : code.rev.val < (List.ofFn (fun index : Fin (width * count) => index.rev.val)).length :=
    code.rev.isLt.trans_eq OfFn.Basic.length_ofFn.symm
  have reading := (Map.getElem_map key indexed.2.val code.rev.val bound mappedBound).symm.trans
    ((getElem_congr (entries_keys polygon count count_eq width width_eq indexed indexed_eq) rfl mappedBound).trans
      (OfFn.Basic.getElem_ofFn (fun index : Fin (width * count) => index.rev.val) code.rev targetBound))
  have reversed : code.rev.rev.val = code.val := by
    have upper := code.isLt
    change width * count - (width * count - (code.val + 1) + 1) = code.val
    omega0
  exact reading.trans reversed

/-- An encoded direct lookup preserves its original bounded row and native child coordinates. -/
public theorem entryAtCode_indices
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (row : Fin count) (child : Fin width) :
    let selected := entryAtCode polygon count count_eq width width_eq indexed indexed_eq (Code.encode row child)
    selected.parent.index.val = row.val ∧ selected.index.val = child.val := by
  let selected := entryAtCode polygon count count_eq width width_eq indexed indexed_eq (Code.encode row child)
  have childCount : selected.parent.count = width :=
    selected.parent.count_eq.trans ((congrArg List.length selected.parent.children_eq).trans
      ((Subdivision.dyadicEdges_length extra selected.parent.original.2.left
        selected.parent.original.2.right).trans width_eq.symm))
  let actualRow : Fin count :=
    ⟨selected.parent.index.val, selected.parent.index.isLt.trans_eq count_eq.symm⟩
  let actualChild : Fin width := ⟨selected.index.val, selected.index.isLt.trans_eq childCount⟩
  have key := entryAtCode_key polygon count count_eq width width_eq indexed indexed_eq (Code.encode row child)
  have equal : (actualRow, actualChild) = (row, child) :=
    Code.pairCode_injective (by
      change actualRow.val * width + actualChild.val = row.val * width + child.val
      exact (congrArg (fun value => value + actualChild.val) (Nat.mul_comm actualRow.val width)).trans
        (key.trans (congrArg (fun value => value + child.val) (Nat.mul_comm width row.val))))
  exact ⟨congrArg (fun pair : Fin count × Fin width => pair.1.val) equal,
    congrArg (fun pair : Fin count × Fin width => pair.2.val) equal⟩

/-- The direct lookup retains the same complete original parent cache from the saved parent vector. -/
public theorem entryAtCode_parent
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (code : Fin (width * count)) :
    let selected := entryAtCode polygon count count_eq width width_eq indexed indexed_eq code
    selected.parent = indexed.1.val selected.parent.slot := by
  have length := entries_length polygon count count_eq width width_eq indexed indexed_eq
  have bound : code.rev.val < indexed.2.val.length := code.rev.isLt.trans_eq length.symm
  exact indexed.2.property.2 _ (List.getElem_mem bound)

/-- The direct lookup is the same actual retained list entry at its unchanged complementary position. -/
public theorem entryAtCode_eq
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (width : Nat) (width_eq : width = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (code : Fin (width * count)) (bound : code.rev.val < indexed.2.val.length) :
    entryAtCode polygon count count_eq width width_eq indexed indexed_eq code =
      indexed.2.val[code.rev.val]'bound := by
  unfold entryAtCode
  rfl

/-- The original fan face reads its exact reversed native child and the same physical entry-list position.

The local fan face is the original castSucc face in the same retained row.
Its child is interior minus that original face coordinate. The direct saved
lookup reverses only its row-major code; no second interval list is built.
-/
public theorem entryAtCode_fan_indices
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (row : Fin count) (face : Fin (interior + 1)) :
    let child : Fin (interior + 1) := ⟨interior - face.val, by have bound := face.isLt; omega0⟩
    let code := Code.encode row child
    let selected := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq code
    selected.parent.index.val = row.val ∧ selected.index.val = interior - face.val ∧
      selected.parent.slot.val = count - (row.val + 1) ∧
      code.rev.val = (interior + 1) * (count - (row.val + 1)) + face.val := by
  let child : Fin (interior + 1) := ⟨interior - face.val, by have bound := face.isLt; omega0⟩
  let code := Code.encode row child
  let selected := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq code
  have native := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq indexed indexed_eq row child
  have length := entries_length polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
  have bound : code.rev.val < indexed.2.val.length := code.rev.isLt.trans_eq length.symm
  have readings := (entry_indices count count_eq (interior + 1) interior_eq indexed indexed_eq).1 selected
    (List.getElem_mem bound)
  have savedCount : saved.val.length = count :=
    (congrArg List.length saved.property).trans ((Reverse.length_reverse _).trans
      ((OfFn.Basic.length_ofFn (function := subdivision polygon)).trans count_eq.symm))
  have slotBound := selected.parent.slot.isLt.trans_eq savedCount
  have rowBound := row.isLt
  have faceBound := face.isLt
  have nativeRow : selected.parent.index.val = row.val := native.1
  have slotRow : selected.parent.index.val = count - (selected.parent.slot.val + 1) := readings.2
  have slot : selected.parent.slot.val = count - (row.val + 1) := by omega0
  have splitRows : count = (count - (row.val + 1)) + (row.val + 1) := by omega0
  have splitTotal : (interior + 1) * count =
      (interior + 1) * (count - (row.val + 1)) + (interior + 1) * row.val +
        (interior - face.val) + 1 + face.val := by
    calc
      _ = (interior + 1) * ((count - (row.val + 1)) + (row.val + 1)) :=
        congrArg (Nat.mul (interior + 1)) splitRows
      _ = (interior + 1) * (count - (row.val + 1)) + (interior + 1) * row.val + (interior + 1) := by
        rewrite [Nat.mul_add, Nat.mul_succ]
        exact (Nat.add_assoc _ _ _).symm
      _ = _ := by omega0
  have position : code.rev.val = (interior + 1) * (count - (row.val + 1)) + face.val := by
    change (interior + 1) * count - ((interior + 1) * row.val + (interior - face.val) + 1) =
      (interior + 1) * (count - (row.val + 1)) + face.val
    omega0
  exact ⟨native.1, native.2, slot, position⟩

/-- The same saved new outer points enumerate every original row-major interior label in complementary order.

The actual indexed-bank identity supplies only its original scalar parent
readback. Projection of the same stored point pairs supplies the same
filtered entry list; no point, image, interval bank or search is produced.
-/
public theorem newPoints_keys
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial) :
    points.val.map (fun value => interior * value.1.parent.index.val + value.1.index.val) =
      List.ofFn (fun code : Fin (interior * count) => code.rev.val) := by
  let key : RefinedEntry polygon extra saved → Nat :=
    fun entry => interior * entry.parent.index.val + entry.index.val
  have entries := filtered_entry_keys (polygon := polygon) count count_eq interior interior_eq indexed indexed_eq
  exact (Map.map_map key (fun value => value.1) points.val).symm.trans
    ((congrArg (List.map key) points.property).trans entries)

/-- The actual retained point bank has exactly one entry for each original interior row-major label. -/
public theorem newPoints_length
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial) : points.val.length = interior * count :=
  (Map.length_map (fun value => interior * value.1.parent.index.val + value.1.index.val) points.val).symm.trans
    ((congrArg List.length
      (newPoints_keys polygon count count_eq interior interior_eq indexed indexed_eq spatial points)).trans
        OfFn.Basic.length_ofFn)

/-- Read the same stored original point at the complementary code without preparing or searching again.

Both bank dimensions are retained value arguments. The original row and
native child determine the same reversed bounded list position; only its
bounds use the actual produced-bank identity.
-/
public def pointAtCode
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (code : Fin (interior * count)) :
    (entry : RefinedEntry polygon extra saved) × RefinedEntry.OuterPoint polygon spatial entry :=
  points.val[code.rev.val]'(code.rev.isLt.trans_eq
    (newPoints_length polygon count count_eq interior interior_eq indexed indexed_eq spatial points).symm)

/-- Direct code lookup reads the same retained point's exact original scalar row-major key. -/
public theorem pointAtCode_key
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (code : Fin (interior * count)) :
    let selected := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points code
    interior * selected.1.parent.index.val + selected.1.index.val = code.val := by
  let key := fun value :
      (entry : RefinedEntry polygon extra saved) × RefinedEntry.OuterPoint polygon spatial entry =>
    interior * value.1.parent.index.val + value.1.index.val
  have length := newPoints_length polygon count count_eq interior interior_eq indexed indexed_eq spatial points
  have bound : code.rev.val < points.val.length := code.rev.isLt.trans_eq length.symm
  have mappedBound : code.rev.val < (points.val.map key).length :=
    bound.trans_eq (Map.length_map key points.val).symm
  have targetBound : code.rev.val < (List.ofFn (fun index : Fin (interior * count) => index.rev.val)).length :=
    code.rev.isLt.trans_eq OfFn.Basic.length_ofFn.symm
  have reading := (Map.getElem_map key points.val code.rev.val bound mappedBound).symm.trans
    ((getElem_congr (newPoints_keys polygon count count_eq interior interior_eq indexed indexed_eq spatial points)
      rfl mappedBound).trans
        (OfFn.Basic.getElem_ofFn (fun index : Fin (interior * count) => index.rev.val) code.rev targetBound))
  have reversed : code.rev.rev.val = code.val := by
    have upper := code.isLt
    change interior * count - (interior * count - (code.val + 1) + 1) = code.val
    omega0
  exact reading.trans reversed

/-- The direct saved-point lookup retains both original bounded row and native child coordinates. -/
public theorem pointAtCode_indices
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
    {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ extra)
    (indexed : OuterSubdivision polygon extra saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon extra saved)
    (spatial : path.SpatialRefinement extra)
    (points : NewOuterPoints polygon indexed spatial)
    (row : Fin count) (child : Fin interior) :
    let selected := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      (Code.encode row child)
    selected.1.parent.index.val = row.val ∧ selected.1.index.val = child.val := by
  let selected := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    (Code.encode row child)
  have length := newPoints_length polygon count count_eq interior interior_eq indexed indexed_eq spatial points
  have bound : (Code.encode row child).rev.val < points.val.length :=
    (Code.encode row child).rev.isLt.trans_eq length.symm
  have member : selected ∈ points.val := List.getElem_mem bound
  have source : selected.1 ∈ indexed.2.val.filter
      (fun entry => decide (entry.index.val + 1 < entry.parent.count)) :=
    Eq.mp (congrArg (fun entries => selected.1 ∈ entries) points.property)
      (Map.mem_map.mpr ⟨selected, member, rfl⟩)
  have accepted : selected.1.index.val + 1 < selected.1.parent.count :=
    of_decide_eq_true (Filter.mem_filter.mp source).2
  have childCount : selected.1.parent.count = interior + 1 :=
    selected.1.parent.count_eq.trans ((congrArg List.length selected.1.parent.children_eq).trans
      ((Subdivision.dyadicEdges_length extra selected.1.parent.original.2.left
        selected.1.parent.original.2.right).trans interior_eq.symm))
  have childBound : selected.1.index.val < interior := by omega0
  let actualRow : Fin count :=
    ⟨selected.1.parent.index.val, selected.1.parent.index.isLt.trans_eq count_eq.symm⟩
  let actualChild : Fin interior := ⟨selected.1.index.val, childBound⟩
  have key := pointAtCode_key polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    (Code.encode row child)
  have equal : (actualRow, actualChild) = (row, child) :=
    Code.pairCode_injective (by
      change actualRow.val * interior + actualChild.val = row.val * interior + child.val
      exact (congrArg (fun value => value + actualChild.val) (Nat.mul_comm actualRow.val interior)).trans
        (key.trans (congrArg (fun value => value + child.val) (Nat.mul_comm interior row.val))))
  exact ⟨congrArg (fun pair : Fin count × Fin interior => pair.1.val) equal,
    congrArg (fun pair : Fin count × Fin interior => pair.2.val) equal⟩

end OuterSubdivision

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
