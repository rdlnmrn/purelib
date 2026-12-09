module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision
import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters.Refinement
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Reverse.Flatten
import Purelib.Data.Nat.Subtraction
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Refinement
import Purelib.Tactic.Ring
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Data.Rat.Fraction

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Actual child intervals retain their original saved outer occurrence,
joined edge index and local-time normalization. Shared parent arithmetic
and dyadic banks are materialized before child entries; the same parent
objects remain values in every child and the returned parent bank. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

universe u

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {originalGrid : BranchGrid neighborhoods higher}
  {domains : ChartDomains originalGrid} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

set_option genInjectivity false in
/-- An actual saved outer occurrence with its original joined index and shared interval arithmetic.

The original payload is read from the supplied saved table. Its strictly
positive width, inverse width, complete child interval list and child count
are materialized once before any child entry is produced.
-/
public structure RefinedParent (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) :
    Type where
  /-- The same bounded original position in the saved reversed outer table. -/
  slot : Fin saved.val.length
  /-- The original bounded joined occurrence controlling all child curve preparations. -/
  index : Fin polygon.joinedReadings.length
  /-- The retained coarse lifted source and parameter edge with its saved-table and subdivision equalities. -/
  originalData : {label : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge //
    label = saved.val[slot.val]'slot.isLt ∧ label = subdivision polygon index}
  /-- The retained positive width of the parent parameter interval. -/
  widthData : {value : Fraction.Rational //
    value = originalData.val.2.right.parameter - originalData.val.2.left.parameter ∧ 0 < value}
  /-- The retained inverse width of the parent parameter interval. -/
  inverseData : {value : Fraction.Rational // value = widthData.val⁻¹}
  /-- The materialized dyadic child intervals of the parent parameter edge. -/
  childrenData : {entries : List Subdivision.ParameterEdge //
    entries = Subdivision.dyadicEdges extra originalData.val.2.left originalData.val.2.right}
  /-- The retained length of the materialized child interval list. -/
  countData : {count : Nat // count = childrenData.val.length}

namespace RefinedParent

variable {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- The actual retained lifted source and its same original coarse parameter interval. -/
@[expose] public def original (parent : RefinedParent polygon extra saved) :
    boundary.LiftedOccurrence identified × Subdivision.ParameterEdge := parent.originalData.val

/-- The retained coarse label is exactly the same selected saved table entry. -/
public theorem original_saved (parent : RefinedParent polygon extra saved) :
    parent.original = saved.val[parent.slot.val]'parent.slot.isLt := parent.originalData.property.1

/-- The retained coarse label belongs to the same original joined occurrence. -/
public theorem original_subdivision (parent : RefinedParent polygon extra saved) :
    parent.original = subdivision polygon parent.index := parent.originalData.property.2

/-- The shared positive width of the same retained parent interval. -/
@[expose] public def width (parent : RefinedParent polygon extra saved) : Fraction.Rational := parent.widthData.val

/-- The retained width is the difference of the same original endpoint values. -/
public theorem width_eq (parent : RefinedParent polygon extra saved) :
    parent.width = parent.original.2.right.parameter - parent.original.2.left.parameter := parent.widthData.property.1

/-- The same original strict interval pays the retained normalization denominator. -/
public theorem width_pos (parent : RefinedParent polygon extra saved) : 0 < parent.width := parent.widthData.property.2

/-- The shared original inverse width is read without dividing again for every child. -/
@[expose] public def inverse (parent : RefinedParent polygon extra saved) : Fraction.Rational := parent.inverseData.val

/-- The retained inverse belongs to the same shared width. -/
public theorem inverse_eq (parent : RefinedParent polygon extra saved) : parent.inverse = parent.width⁻¹ :=
  parent.inverseData.property

/-- The complete materialized child intervals of this same original occurrence. -/
@[expose] public def children (parent : RefinedParent polygon extra saved) : List Subdivision.ParameterEdge :=
  parent.childrenData.val

/-- The saved children are the original dyadic refinement of the actual original parent endpoints. -/
public theorem children_eq (parent : RefinedParent polygon extra saved) :
    parent.children = Subdivision.dyadicEdges extra parent.original.2.left parent.original.2.right :=
  parent.childrenData.property

/-- The retained number of children is read before bounded entry callbacks. -/
@[expose] public def count (parent : RefinedParent polygon extra saved) : Nat := parent.countData.val

/-- The saved count belongs to the same materialized child bank. -/
public theorem count_eq (parent : RefinedParent polygon extra saved) : parent.count = parent.children.length :=
  parent.countData.property

end RefinedParent

/-- Read an original finite table's saved reversed position at its same complementary bounded index. -/
private theorem reversed_saved_get {Value : Type u} {count : Nat}
    (reading : Fin count → Value) (saved : List Value)
    (same : saved = (List.ofFn reading).reverse) (count_eq : saved.length = count)
    (position : Fin saved.length) :
    saved[position.val]'position.isLt = reading (Fin.cast count_eq position).rev := by
  have table : saved = List.ofFn (fun index : Fin count => reading index.rev) :=
    same.trans (List.OfFn.reverse_ofFn reading)
  have retained := getElem_congr table (Eq.refl position.val) position.isLt
  exact retained.trans
    (List.OfFn.Basic.getElem_ofFn (fun index : Fin count => reading index.rev)
      (Fin.cast count_eq position) _)

/-- Materialize one actual parent and its shared arithmetic and child bank from its original saved occurrence.

The supplied cached count pays reversal of its original bounded position;
only its equality proof refers to the polygon word length.
-/
private def prepareRefinedParent (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse})
    (count : Nat) (savedCount : saved.val.length = count)
    (count_eq : count = polygon.joinedReadings.length)
    (position : Fin saved.val.length) : RefinedParent polygon extra saved :=
  let index := Fin.cast count_eq (Fin.cast savedCount position).rev
  have index_eq : index = (Fin.cast (savedCount.trans count_eq) position).rev := by
    apply Fin.ext
    change count - (position.val + 1) = polygon.joinedReadings.length - (position.val + 1)
    exact congrArg (fun size : Nat => size - (position.val + 1)) count_eq
  let original := saved.val[position.val]'position.isLt
  have reading : original = subdivision polygon index :=
    (reversed_saved_get (subdivision polygon) saved.val saved.property
      (savedCount.trans count_eq) position).trans
        (congrArg (subdivision polygon) index_eq.symm)
  have ordered : original.2.left.parameter < original.2.right.parameter :=
    Eq.mpr (congrArg (fun label : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge =>
      label.2.left.parameter < label.2.right.parameter) reading) (subdivision_strict polygon index)
  let width := original.2.right.parameter - original.2.left.parameter
  let inverse := width⁻¹
  let children := Subdivision.dyadicEdges extra original.2.left original.2.right
  let count := children.length
  ⟨position, index, ⟨original, rfl, reading⟩, ⟨width, rfl, Arithmetic.sub_pos_direct ordered⟩,
    ⟨inverse, rfl⟩, ⟨children, rfl⟩, ⟨count, rfl⟩⟩
set_option genInjectivity false in
/-- A child retains its actual parent cache, original child position and the two normalized local times. -/
public structure RefinedEntry (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) :
    Type where
  /-- The same actual parent cache shared with all sibling children. -/
  parent : RefinedParent polygon extra saved
  /-- The original bounded position in the parent's saved forward child interval bank. -/
  index : Fin parent.count
  /-- The retained child parameter interval with its lookup equality in the parent bank. -/
  intervalData : {actual : Subdivision.ParameterEdge //
    actual = parent.children[index.val]'(index.isLt.trans_eq parent.count_eq)}
  /-- The retained left normalized local time with its defining equation. -/
  leftData : {value : Fraction.Rational //
    value = (intervalData.val.left.parameter - parent.original.2.left.parameter) * parent.inverse}
  /-- The retained right normalized local time with its defining equation. -/
  rightData : {value : Fraction.Rational //
    value = (intervalData.val.right.parameter - parent.original.2.left.parameter) * parent.inverse}

namespace RefinedEntry

variable {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- The exact child interval read once from the actual saved parent bank. -/
@[expose] public def interval (entry : RefinedEntry polygon extra saved) : Subdivision.ParameterEdge :=
  entry.intervalData.val

/-- The retained child is the same selected original dyadic interval. -/
public theorem interval_eq (entry : RefinedEntry polygon extra saved) :
    entry.interval = entry.parent.children[entry.index.val]'(entry.index.isLt.trans_eq entry.parent.count_eq) :=
  entry.intervalData.property

/-- The child belongs to the actual original refinement of its same saved coarse endpoints. -/
public theorem interval_mem (entry : RefinedEntry polygon extra saved) :
    entry.interval ∈ Subdivision.dyadicEdges extra entry.parent.original.2.left entry.parent.original.2.right :=
  entry.parent.children_eq ▸ (entry.interval_eq.symm ▸
    List.getElem_mem (entry.index.isLt.trans_eq entry.parent.count_eq))

/-- The left local BoundaryCurve time is read without repeating the parent's inverse calculation. -/
@[expose] public def left (entry : RefinedEntry polygon extra saved) : Fraction.Rational := entry.leftData.val

/-- The right local BoundaryCurve time uses that same original parent interval and shared inverse. -/
@[expose] public def right (entry : RefinedEntry polygon extra saved) : Fraction.Rational := entry.rightData.val

/-- The saved left local time uses the retained child's exact left parameter. -/
public theorem left_eq (entry : RefinedEntry polygon extra saved) :
    entry.left = (entry.interval.left.parameter - entry.parent.original.2.left.parameter) * entry.parent.inverse :=
  entry.leftData.property

/-- The saved right local time uses the retained child's exact right parameter. -/
public theorem right_eq (entry : RefinedEntry polygon extra saved) :
    entry.right = (entry.interval.right.parameter - entry.parent.original.2.left.parameter) * entry.parent.inverse :=
  entry.rightData.property

end RefinedEntry

/-- Produce one bounded actual child using its shared parent cache and retain both local scalar readings. -/
private def prepareRefinedEntry {polygon : Polygon path} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (parent : RefinedParent polygon extra saved) (index : Fin parent.count) : RefinedEntry polygon extra saved :=
  let interval := parent.children[index.val]'(index.isLt.trans_eq parent.count_eq)
  let left := (interval.left.parameter - parent.original.2.left.parameter) * parent.inverse
  let right := (interval.right.parameter - parent.original.2.left.parameter) * parent.inverse
  ⟨parent, index, ⟨interval, rfl⟩, ⟨left, rfl⟩, ⟨right, rfl⟩⟩
/-- Strictly ordered original endpoints give strictly ordered actual list children by their retained displacement. -/
private theorem dyadic_child_strict (depth : Nat) (left right : Subdivision.Endpoint)
    (ordered : left.parameter < right.parameter) {child : Subdivision.ParameterEdge}
    (member : child ∈ Subdivision.dyadicEdges depth left right) :
    child.left.parameter < child.right.parameter := by
  have between := Subdivision.dyadicEdges_between depth left right ordered.le member
  refine ⟨between.2.1, ?_⟩
  intro reverse
  have same := Basic.le_antisymm _ _ between.2.1 reverse
  have zero : (child.left.parameter - child.right.parameter) ^ 2 = 0 := by
    rewrite [same]
    ring1
  have sourceSquare : (left.parameter - right.parameter) ^ 2 =
      (right.parameter - left.parameter) ^ 2 := by ring1
  have paid := quarterRadius_pos
    (Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct ordered) 2) depth
  have displacement := (Subdivision.dyadicEdges_displacement depth left right member).trans
    (congrArg (fun value : Fraction.Rational =>
      quarterRadius value depth) sourceSquare)
  exact paid.ne' (displacement.symm.trans zero)

/-- One retained positive interval and shared inverse normalize its actual ordered subinterval. -/
private theorem normalized_interval (first last left right inverse : Fraction.Rational)
    (positive : 0 < last - first) (inverse_eq : inverse = (last - first)⁻¹)
    (leftBounds : first ≤ left ∧ left ≤ last) (rightBounds : first ≤ right ∧ right ≤ last)
    (ordered : left < right) :
    (0 ≤ (left - first) * inverse ∧ (left - first) * inverse ≤ 1) ∧
    (0 ≤ (right - first) * inverse ∧ (right - first) * inverse ≤ 1) ∧
    (left - first) * inverse < (right - first) * inverse ∧
    first + (last - first) * ((left - first) * inverse) = left ∧
    first + (last - first) * ((right - first) * inverse) = right := by
  have unit (value : Fraction.Rational) (within : first ≤ value ∧ value ≤ last) :
      0 ≤ (value - first) * inverse ∧ (value - first) * inverse ≤ 1 := by
    have ratioUnit : 0 ≤ (value - first) / (last - first) ∧
        (value - first) / (last - first) ≤ 1 :=
      ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct within.1) positive.le,
        (Field.div_le_iff_pos positive).mpr
          ((Arithmetic.sub_le_sub_right_direct within.2 first).trans_eq
            (Fraction.Field.one_mul (last - first)).symm)⟩
    have read : (value - first) * inverse = (value - first) / (last - first) :=
      (congrArg (fun factor : Fraction.Rational => (value - first) * factor) inverse_eq).trans
        (Fraction.Field.div_eq_mul_inv_direct _ _).symm
    exact Eq.mpr (congrArg (fun time : Fraction.Rational => 0 ≤ time ∧ time ≤ 1) read) ratioUnit
  have inversePositive : 0 < inverse := (Field.inv_pos_direct positive).trans_eq inverse_eq.symm
  have product : (last - first) * inverse = 1 :=
    (congrArg (fun factor : Fraction.Rational => (last - first) * factor) inverse_eq).trans
      (Fraction.Field.mul_inv_cancel _ positive.ne')
  have read (value : Fraction.Rational) :
      first + (last - first) * ((value - first) * inverse) = value := by
    calc
      _ = first + (value - first) * ((last - first) * inverse) := by ring1
      _ = first + (value - first) * 1 := congrArg (fun factor => first + (value - first) * factor) product
      _ = value := by ring1
  exact ⟨unit left leftBounds, unit right rightBounds,
    Arithmetic.mul_lt_mul_of_pos_right_direct (Arithmetic.sub_lt_sub_right_direct ordered first) inversePositive,
    read left, read right⟩

namespace RefinedEntry

variable {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- The two saved local times stay unit, strictly ordered, and read their same actual child endpoint parameters. -/
@[expose] public def Bounds (entry : RefinedEntry polygon extra saved) : Prop :=
  (0 ≤ entry.left ∧ entry.left ≤ 1) ∧ (0 ≤ entry.right ∧ entry.right ≤ 1) ∧
    entry.left < entry.right ∧
    parameter polygon entry.parent.index entry.left = entry.interval.left.parameter ∧
    parameter polygon entry.parent.index entry.right = entry.interval.right.parameter

/-- Normalize the actual retained child without changing its original joined occurrence or packet parameter. -/
public theorem bounds (entry : RefinedEntry polygon extra saved) : Bounds entry := by
  have parentPositive := entry.parent.width_pos.trans_eq entry.parent.width_eq
  have parentOrder := Arithmetic.lt_of_sub_pos_direct parentPositive
  have between := Subdivision.dyadicEdges_between extra entry.parent.original.2.left
    entry.parent.original.2.right parentOrder.le entry.interval_mem
  have ordered := dyadic_child_strict extra entry.parent.original.2.left entry.parent.original.2.right
    parentOrder entry.interval_mem
  have inverseRead := entry.parent.inverse_eq.trans
    (congrArg (fun width : Fraction.Rational => width⁻¹) entry.parent.width_eq)
  have normalized := normalized_interval entry.parent.original.2.left.parameter
    entry.parent.original.2.right.parameter entry.interval.left.parameter entry.interval.right.parameter
    entry.parent.inverse parentPositive inverseRead
    ⟨between.1, between.2.1.trans between.2.2⟩
    ⟨between.1.trans between.2.1, between.2.2⟩ ordered
  have firstRead := congrArg (fun label : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge =>
    label.2.left.parameter) entry.parent.original_subdivision.symm
  have lastRead := congrArg (fun label : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge =>
    label.2.right.parameter) entry.parent.original_subdivision.symm
  have localRead (time value : Fraction.Rational)
      (read : time = (value - entry.parent.original.2.left.parameter) * entry.parent.inverse)
      (normalizedRead : entry.parent.original.2.left.parameter +
        (entry.parent.original.2.right.parameter - entry.parent.original.2.left.parameter) *
          ((value - entry.parent.original.2.left.parameter) * entry.parent.inverse) = value) :
      parameter polygon entry.parent.index time = value :=
    (subdivision_parameter polygon entry.parent.index time).trans
      ((congrArg₂ (fun first last : Fraction.Rational => first + (last - first) * time)
        firstRead lastRead).trans
        ((congrArg (fun localTime : Fraction.Rational => entry.parent.original.2.left.parameter +
          (entry.parent.original.2.right.parameter - entry.parent.original.2.left.parameter) * localTime) read).trans
            normalizedRead))
  refine ⟨?_, ?_, ?_, localRead entry.left _ entry.left_eq normalized.2.2.2.1,
    localRead entry.right _ entry.right_eq normalized.2.2.2.2⟩
  · exact Eq.mpr (congrArg (fun time : Fraction.Rational => 0 ≤ time ∧ time ≤ 1) entry.left_eq) normalized.1
  · exact Eq.mpr (congrArg (fun time : Fraction.Rational => 0 ≤ time ∧ time ≤ 1) entry.right_eq) normalized.2.1
  · exact Eq.mpr (congrArg₂ (fun left right : Fraction.Rational => left < right)
      entry.left_eq entry.right_eq) normalized.2.2.1

end RefinedEntry
/-- Restricting one retained affine scalar reading preserves the exact reversed child interval. -/
private theorem affine_subinterval (origin width left right source target time : Fraction.Rational)
    (sourceRead : origin + width * left = source) (targetRead : origin + width * right = target) :
    origin + width * (right + (left - right) * time) = target + (source - target) * time :=
  (show origin + width * (right + (left - right) * time) =
      (origin + width * right) + ((origin + width * left) - (origin + width * right)) * time by ring1).trans
    (congrArg₂ (fun source target : Fraction.Rational => target + (source - target) * time)
      sourceRead targetRead)

namespace RefinedEntry

variable {polygon : Polygon path} {extra : Nat}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- Every actual retained child gives a positive outer parameter triangle without another request. -/
public theorem triangle_positive (entry : RefinedEntry polygon extra saved) :
    0 < Triangle.determinant (⟨entry.right, 1⟩ : Canonical) ⟨entry.left, 1⟩ ⟨0, 0⟩ :=
  outerTriangleParameters_positive entry.bounds.2.2.1

/-- The actual refined outer side reads the same original signed affine child from right to left. -/
public theorem outer_parameter (entry : RefinedEntry polygon extra saved) (time : Fraction.Rational) :
    parameter polygon entry.parent.index (outerTriangleParameters entry.left entry.right time 0).1 =
      entry.interval.right.parameter + (entry.interval.left.parameter - entry.interval.right.parameter) * time := by
  have firstRead := (subdivision_parameter polygon entry.parent.index entry.left).symm.trans entry.bounds.2.2.2.1
  have lastRead := (subdivision_parameter polygon entry.parent.index entry.right).symm.trans entry.bounds.2.2.2.2
  exact (congrArg (parameter polygon entry.parent.index)
    (congrArg Prod.fst (outerTriangleParameters_outer entry.left entry.right time))).trans
      ((subdivision_parameter polygon entry.parent.index (entry.right + (entry.left - entry.right) * time)).trans
        (affine_subinterval (subdivision polygon entry.parent.index).2.left.parameter
          ((subdivision polygon entry.parent.index).2.right.parameter -
            (subdivision polygon entry.parent.index).2.left.parameter)
          entry.left entry.right entry.interval.left.parameter entry.interval.right.parameter time firstRead lastRead))

end RefinedEntry
/-- The actual indexed outer child table retains its shared original parent bank and complete occurrence order. -/
@[expose] public def OuterSubdivision (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) :
    Type :=
  (parents : {values : Data.Vector (RefinedParent polygon extra saved) saved.val.length //
    ∀ slot, (values slot).slot = slot}) ×
  {entries : List (RefinedEntry polygon extra saved) //
    entries.map (fun entry => (entry.parent.slot.val, entry.index.val)) =
      (List.ofFn fun slot : Fin saved.val.length =>
        List.ofFn fun position : Fin (parents.val slot).count => (slot.val, position.rev.val)).flatten ∧
    ∀ entry ∈ entries, entry.parent = parents.val entry.parent.slot}

/-- Materialize each original parent once, then expand its actual children in the same reversed outer traversal.

Each child reads the same retained parent object and original interval bank.
Its original joined occurrence and normalized local times stay attached;
no index search, curve preparation, collar builder or packet sample runs.
-/
public def prepareOuterSubdivision (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) :
    OuterSubdivision polygon extra saved := by
  let count := saved.val.length
  have count_eq : count = polygon.joinedReadings.length :=
    (congrArg List.length saved.property).trans
      ((List.Reverse.length_reverse _).trans (List.OfFn.Basic.length_ofFn (function := subdivision polygon)))
  let makeParent := fun position : Fin saved.val.length =>
    prepareRefinedParent polygon extra saved count rfl count_eq position
  let parents := Vector.Basic.vectorOfFn makeParent
  have parentSlot : ∀ slot : Fin saved.val.length, (parents slot).slot = slot := by
    intro slot
    exact congrArg RefinedParent.slot (Vector.Basic.vectorOfFn_apply makeParent slot)
  let makeGroup := fun slot : Fin saved.val.length =>
    let parent := parents slot
    List.ofFn fun position : Fin parent.count => prepareRefinedEntry parent position.rev
  let groups := List.ofFn makeGroup
  let entries := groups.flatten
  let key := fun entry : RefinedEntry polygon extra saved => (entry.parent.slot.val, entry.index.val)
  have word : entries.map key =
      (List.ofFn fun slot : Fin saved.val.length =>
        List.ofFn fun position : Fin (parents slot).count => (slot.val, position.rev.val)).flatten := by
    have blocks : groups.map (List.map key) =
        List.ofFn (fun slot : Fin saved.val.length =>
          List.ofFn fun position : Fin (parents slot).count => (slot.val, position.rev.val)) := by
      refine (List.OfFn.Basic.map_ofFn (function := makeGroup) (transform := List.map key)).trans ?_
      apply List.OfFn.Basic.ofFn_congr
      intro slot
      refine (List.OfFn.Basic.map_ofFn
        (function := fun position : Fin (parents slot).count => prepareRefinedEntry (parents slot) position.rev)
        (transform := key)).trans ?_
      apply List.OfFn.Basic.ofFn_congr
      intro position
      exact congrArg (fun outer => (outer, position.rev.val)) (congrArg Fin.val (parentSlot slot))
    exact (List.Flatten.map_flatten key groups).trans (congrArg List.flatten blocks)
  have retained : ∀ entry ∈ entries, entry.parent = parents entry.parent.slot := by
    intro entry member
    have original : entry ∈ groups.flatMap (fun group => group) :=
      List.Flatten.flatten_eq_flatMap groups ▸ member
    rcases List.Flatten.mem_flatMap.mp original with ⟨group, groupMember, entryMember⟩
    rcases List.OfFn.Basic.mem_ofFn.mp groupMember with ⟨slot, sameGroup⟩
    have inGroup : entry ∈ makeGroup slot :=
      Eq.mpr (congrArg (fun values => entry ∈ values) sameGroup) entryMember
    rcases List.OfFn.Basic.mem_ofFn.mp inGroup with ⟨position, sameEntry⟩
    have parentRead : parents slot = entry.parent := congrArg RefinedEntry.parent sameEntry
    have slotRead : slot = entry.parent.slot :=
      (parentSlot slot).symm.trans (congrArg RefinedParent.slot parentRead)
    exact parentRead.symm.trans (congrArg parents slotRead)
  exact ⟨⟨parents, parentSlot⟩, entries, word, retained⟩

/-- The materialized saved parent keeps its complementary original joined-occurrence index. -/
public theorem prepareOuterSubdivision_parent_index (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse})
    (slot : Fin saved.val.length) :
    (((prepareOuterSubdivision polygon extra saved).1.val slot).index).val =
      polygon.joinedReadings.length - (slot.val + 1) := by
  let count := saved.val.length
  have count_eq : count = polygon.joinedReadings.length :=
    (congrArg List.length saved.property).trans
      ((List.Reverse.length_reverse _).trans (List.OfFn.Basic.length_ofFn (function := subdivision polygon)))
  let makeParent := fun position : Fin saved.val.length =>
    prepareRefinedParent polygon extra saved count rfl count_eq position
  change ((Vector.Basic.vectorOfFn makeParent) slot).index.val = _
  exact (congrArg (fun parent : RefinedParent polygon extra saved => parent.index.val)
    (Vector.Basic.vectorOfFn_apply makeParent slot)).trans
      (congrArg (fun size : Nat => size - (slot.val + 1)) count_eq)

/-- The actual forward child entries read the same saved source and interval bank. -/
private theorem refined_child_labels_forward {polygon : Polygon path} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (parent : RefinedParent polygon extra saved) :
    (List.ofFn (prepareRefinedEntry parent)).map
        (fun entry => (entry.parent.original.1, entry.interval)) =
      parent.children.map (fun interval => (parent.original.1, interval)) := by
  refine (List.OfFn.Basic.map_ofFn
    (function := prepareRefinedEntry parent)
    (transform := fun entry => (entry.parent.original.1, entry.interval))).trans ?_
  have selected :
      (List.ofFn fun index : Fin parent.count =>
        (parent.original.1, parent.children[index.val]'(index.isLt.trans_eq parent.count_eq))) =
      List.ofFn (fun index : Fin parent.children.length =>
        (parent.original.1, parent.children[index.val]'index.isLt)) := by
    apply List.OfFn.Basic.ofFn_congr_size parent.count_eq
    intro first second same
    exact congrArg (Prod.mk parent.original.1)
      (getElem_congr (Eq.refl parent.children) same
        (first.isLt.trans_eq parent.count_eq))
  exact selected.trans
    ((List.OfFn.Basic.map_ofFn
      (function := fun index : Fin parent.children.length => parent.children[index.val]'index.isLt)
      (transform := Prod.mk parent.original.1)).symm.trans
        (congrArg (List.map (Prod.mk parent.original.1))
          (List.OfFn.Basic.ofFn_getElem parent.children)))

/-- The actual reversed child table reverses that same original saved child-label block. -/
private theorem refined_child_labels_reverse {polygon : Polygon path} {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (parent : RefinedParent polygon extra saved) :
    (List.ofFn fun position : Fin parent.count => prepareRefinedEntry parent position.rev).map
        (fun entry => (entry.parent.original.1, entry.interval)) =
      (parent.children.map (fun interval => (parent.original.1, interval))).reverse :=
  (congrArg (List.map (fun entry : RefinedEntry polygon extra saved =>
    (entry.parent.original.1, entry.interval)))
      (List.OfFn.reverse_ofFn (prepareRefinedEntry parent)).symm).trans
    ((List.Reverse.map_reverse
      (fun entry : RefinedEntry polygon extra saved => (entry.parent.original.1, entry.interval))
      (List.ofFn (prepareRefinedEntry parent))).trans
        (congrArg List.reverse (refined_child_labels_forward parent)))

/-- The actual saved child entries retain the complete reversed original source word at the summed depth.

Both the outer saved occurrence order and each original child bank are reversed.
The same lifted source records and actual child endpoint records occur in the
result; no parameter, cache, curve preparation or sample is reconstructed.
-/
public theorem prepareOuterSubdivision_labels (polygon : Polygon path) (extra : Nat)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) :
    (prepareOuterSubdivision polygon extra saved).2.val.map
        (fun entry => (entry.parent.original.1, entry.interval)) =
      (cycle.sources.flatMap (fun source =>
        (Subdivision.dyadicEdges (path.sampling.depth + extra)
          path.first.endpoint path.last.endpoint).map (fun interval => (source, interval)))).reverse := by
  let count := saved.val.length
  have count_eq : count = polygon.joinedReadings.length :=
    (congrArg List.length saved.property).trans
      ((List.Reverse.length_reverse _).trans (List.OfFn.Basic.length_ofFn (function := subdivision polygon)))
  let makeParent := fun position : Fin saved.val.length =>
    prepareRefinedParent polygon extra saved count rfl count_eq position
  let parents := Vector.Basic.vectorOfFn makeParent
  let makeGroup := fun slot : Fin saved.val.length =>
    let parent := parents slot
    List.ofFn fun position : Fin parent.count => prepareRefinedEntry parent position.rev
  let label := fun entry : RefinedEntry polygon extra saved =>
    (entry.parent.original.1, entry.interval)
  let expand := fun original : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge =>
    (Subdivision.dyadicEdges extra original.2.left original.2.right).map
      (fun interval => (original.1, interval))
  have parentSlot (slot : Fin saved.val.length) : (parents slot).slot = slot :=
    congrArg RefinedParent.slot (Vector.Basic.vectorOfFn_apply makeParent slot)
  have parentOriginal (slot : Fin saved.val.length) :
      (parents slot).original = saved.val[slot.val]'slot.isLt :=
    (RefinedParent.original_saved (parents slot)).trans
      (getElem_congr (Eq.refl saved.val) (congrArg Fin.val (parentSlot slot))
        (parents slot).slot.isLt)
  have block (slot : Fin saved.val.length) :
      (makeGroup slot).map label = (expand (saved.val[slot.val]'slot.isLt)).reverse := by
    refine (refined_child_labels_reverse (parents slot)).trans (congrArg List.reverse ?_)
    have sameChildren : (parents slot).children = Subdivision.dyadicEdges extra
        (saved.val[slot.val]'slot.isLt).2.left (saved.val[slot.val]'slot.isLt).2.right :=
      (parents slot).children_eq.trans
        (congrArg (fun original : boundary.LiftedOccurrence identified × Subdivision.ParameterEdge =>
          Subdivision.dyadicEdges extra original.2.left original.2.right) (parentOriginal slot))
    refine (congrArg (List.map (fun interval => ((parents slot).original.1, interval))) sameChildren).trans ?_
    apply List.Map.map_congr_left
    intro interval _member
    exact congrArg (fun source => (source, interval)) (congrArg Prod.fst (parentOriginal slot))
  have blocks : (List.ofFn makeGroup).map (List.map label) =
      saved.val.map (fun original => (expand original).reverse) := by
    refine (List.OfFn.Basic.map_ofFn (function := makeGroup) (transform := List.map label)).trans ?_
    refine (List.OfFn.Basic.ofFn_congr block).trans ?_
    exact (List.OfFn.Basic.map_ofFn
      (function := fun slot : Fin saved.val.length => saved.val[slot.val]'slot.isLt)
      (transform := fun original => (expand original).reverse)).symm.trans
        (congrArg (List.map (fun original => (expand original).reverse))
          (List.OfFn.Basic.ofFn_getElem saved.val))
  change ((List.ofFn makeGroup).flatten).map label = _
  calc
    _ = (saved.val.map (fun original => (expand original).reverse)).flatten :=
      (List.Flatten.map_flatten label (List.ofFn makeGroup)).trans (congrArg List.flatten blocks)
    _ = saved.val.flatMap (fun original => (expand original).reverse) :=
      (List.Flatten.flatMap_eq saved.val (fun original => (expand original).reverse)).symm
    _ = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse.flatMap
        (fun original => (expand original).reverse) :=
      congrArg (fun originals : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) =>
        originals.flatMap (fun original => (expand original).reverse)) saved.property
    _ = ((List.ofFn (fun index : Fin polygon.joinedReadings.length =>
        subdivision polygon index)).flatMap expand).reverse :=
      (List.Reverse.reverse_flatMap expand
        (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index))).symm
    _ = _ := congrArg List.reverse (refined_subdivision_word polygon extra)

/-- The actual cached child table has the exact common-depth word when the saved row depth is bounded by it.

Only the scalar equality between the summed and chosen depths is transported.
The retained child table is the same original producer at the remaining depth.
-/
public theorem prepareOuterSubdivision_labels_at_depth (polygon : Polygon path) (common : Nat)
    (within : path.sampling.depth ≤ common)
    (saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}) :
    (prepareOuterSubdivision polygon (common - path.sampling.depth) saved).2.val.map
        (fun entry => (entry.parent.original.1, entry.interval)) =
      (cycle.sources.flatMap (fun source =>
        (Subdivision.dyadicEdges common path.first.endpoint path.last.endpoint).map
          (fun interval => (source, interval)))).reverse :=
  (prepareOuterSubdivision_labels polygon (common - path.sampling.depth) saved).trans
    (congrArg (fun depth : Nat =>
      (cycle.sources.flatMap (fun source =>
        (Subdivision.dyadicEdges depth path.first.endpoint path.last.endpoint).map
          (fun interval => (source, interval)))).reverse)
      (Purelib.Data.Nat.Subtraction.add_sub_of_le within))

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
