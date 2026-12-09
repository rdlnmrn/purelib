module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
public import Purelib.RootIsolation.Power.Frame.Preparation.Region.Corners
public import Purelib.RootIsolation.Grid.FrameBank
public import Purelib.Data.List.Deduplicate
public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Data.Fin.Product.Code
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Refinement
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.RootIsolation.Power.Frame
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Shared original power fibres at computed leaf vertices

Duplicate removal retains each actual coordinate once before root
construction. Exact lookup reads its same stored prepared fibre, so
neighbouring leaves use the same original corner frames.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Fin.Product
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- The exact original corner occurrences of the computed dyadic leaf bank in counterclockwise order. -/
@[expose] def cornerPoints (budget : Budget cell clearance degree) : List Gaussian.Basic.Canonical :=
  PreparedBoxPartitions.cornerPoints budget.depth cell.box

/-- Every retained original leaf-corner occurrence belongs to the same original cleared cell. -/
theorem cornerPoints_inside (budget : Budget cell clearance degree) {point : Gaussian.Basic.Canonical}
    (member : point ∈ budget.cornerPoints) : cell.box.Contains point := by
  rcases Flatten.mem_flatMap.mp member with ⟨leaf, leafMember, cornerMember⟩
  rcases Membership.mem_cons.mp cornerMember with same | remaining
  · subst point
    exact budget.leaf_contains leafMember (Box.Gaussian.Corners.lowerLeft_inside leaf)
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · subst point
      exact budget.leaf_contains leafMember (Box.Gaussian.Corners.lowerRight_inside leaf)
    · rcases Membership.mem_cons.mp remaining with same | remaining
      · subst point
        exact budget.leaf_contains leafMember (Box.Gaussian.Corners.upperRight_inside leaf)
      · rcases Membership.mem_cons.mp remaining with same | remaining
        · subst point
          exact budget.leaf_contains leafMember (Box.Gaussian.Corners.upperLeft_inside leaf)
        · exact (List.not_mem_nil remaining).elim

/-- Each original computed leaf retains all four corner occurrences in the same complete point spine. -/
theorem corners_mem (budget : Budget cell clearance degree) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) :
    Box.Gaussian.Corners.lowerLeft leaf ∈ budget.cornerPoints ∧
      Box.Gaussian.Corners.lowerRight leaf ∈ budget.cornerPoints ∧
      Box.Gaussian.Corners.upperRight leaf ∈ budget.cornerPoints ∧
        Box.Gaussian.Corners.upperLeft leaf ∈ budget.cornerPoints := by
  refine ⟨Flatten.mem_flatMap.mpr ⟨leaf, member, ?_⟩,
    Flatten.mem_flatMap.mpr ⟨leaf, member, ?_⟩,
    Flatten.mem_flatMap.mpr ⟨leaf, member, ?_⟩,
    Flatten.mem_flatMap.mpr ⟨leaf, member, ?_⟩⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- An actual contained cell coordinate with its same original complete and prepared fibre. -/
@[expose] def PointFibre (budget : Budget cell clearance degree) (point : Gaussian.Basic.Canonical) : Type 1 :=
  PSigma fun inside : cell.box.Contains point => Fibre budget point inside

set_option genInjectivity false in
/-- A shared prepared-fibre bank indexed by the same original cell budget and exact computed corner point spine.

The stored coordinates are the original point spine's ordered duplicate
removal. The materialized entry bank reads exactly those coordinates, and
each entry keeps its own original cell containment and retained fibre.
-/
structure Vertices (budget : Budget cell clearance degree) : Type 1 where
  /-- The retained ordered distinct coordinates of the original computed corner spine. -/
  coordinates : List Gaussian.Basic.Canonical
  /-- The coordinates are exactly the same original spine's duplicate removal. -/
  coordinates_eq : coordinates = Deduplicate.deduplicateCandidates budget.cornerPoints
  /-- Every retained coordinate's materialized same-original-root fibre. -/
  entries : List (Grid.FrameBank.Entry (PointFibre budget))
  /-- The stored entry spine reads back those exact same retained coordinates. -/
  entries_eq : entries.map Grid.FrameBank.Entry.point = coordinates

constructive_injectivity Vertices

namespace Vertices

/-- Materialize one original contained coordinate's complete cached fibre in the shared entry datatype. -/
@[expose] def entryOfPoint (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (point : {point : Gaussian.Basic.Canonical // point ∈ Deduplicate.deduplicateCandidates budget.cornerPoints})
    (cache : List (Grid.FrameBank.Entry (PointFibre budget)) := []) :
    Grid.FrameBank.Entry (PointFibre budget) :=
  have inside := budget.cornerPoints_inside ((Deduplicate.mem_deduplicateCandidates point.val _).mp point.property)
  let fibre := Grid.FrameBank.Entry.lookupOrBuild point.val cache (fun _ =>
    ⟨inside, budget.fibreAt point.val inside atLeastTwo⟩)
  ⟨point.val, fibre⟩

/-- Retain one complete fibre at each distinct original computed corner, reusing supplied same-budget cached fibres.

The distinct coordinate spine is materialized once. Exact cache lookup
preserves an existing fibre; only a certified missing point constructs its
original frame and prepared root bank. The default empty cache preserves
the original automatic constructor.
-/
def ofBudget (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (cache : List (Grid.FrameBank.Entry (PointFibre budget)) := []) : Vertices budget := by
  let coordinates := Deduplicate.deduplicateCandidates budget.cornerPoints
  let make := fun point member => (entryOfPoint budget atLeastTwo ⟨point, member⟩ cache).frame
  let entries := Grid.FrameBank.Entry.ofPoints coordinates make
  exact ⟨coordinates, rfl, entries, Grid.FrameBank.Entry.ofPoints_points coordinates make⟩

/-- Every original computed leaf-corner occurrence has its same coordinate in the retained distinct bank. -/
theorem member (vertices : Vertices budget) {point : Gaussian.Basic.Canonical}
    (original : point ∈ budget.cornerPoints) : point ∈ vertices.coordinates := by
  rewrite [vertices.coordinates_eq]
  exact (Deduplicate.mem_deduplicateCandidates point _).mpr original

/-- The original cell's four corners occur in every retained dyadic vertex bank. -/
theorem corners_mem (vertices : Vertices budget) :
    Box.Gaussian.Corners.lowerLeft cell.box ∈ vertices.coordinates ∧
      Box.Gaussian.Corners.lowerRight cell.box ∈ vertices.coordinates ∧
        Box.Gaussian.Corners.upperRight cell.box ∈ vertices.coordinates ∧
          Box.Gaussian.Corners.upperLeft cell.box ∈ vertices.coordinates := by
  have retained (point : Gaussian.Basic.Canonical)
      (member : point ∈ [Box.Gaussian.Corners.lowerLeft cell.box, Box.Gaussian.Corners.lowerRight cell.box,
        Box.Gaussian.Corners.upperRight cell.box, Box.Gaussian.Corners.upperLeft cell.box]) :
      point ∈ vertices.coordinates := by
    apply vertices.member
    exact PreparedBoxPartitions.cornerPoints_mono (Nat.zero_le budget.depth) cell.box member
  exact ⟨retained _ List.mem_cons_self, retained _ (List.mem_cons_of_mem _ List.mem_cons_self),
    retained _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    retained _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

/-- Each selected original cell corner occurs in the same retained vertex bank. -/
theorem corner_mem (vertices : Vertices budget) (right top : Bool) :
    (⟨if right then cell.box.xUpper else cell.box.xLower,
      if top then cell.box.yUpper else cell.box.yLower⟩ : Gaussian.Basic.Canonical) ∈ vertices.coordinates := by
  have corners := vertices.corners_mem
  cases right <;> cases top
  · exact corners.1
  · exact corners.2.2.2
  · exact corners.2.1
  · exact corners.2.2.1

/-- Read an original coordinate's same stored cell containment and prepared fibre by exact entry lookup. -/
@[expose] def cachedAt (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ vertices.coordinates) : PointFibre budget point :=
  Grid.FrameBank.Entry.lookup point vertices.entries (vertices.entries_eq.symm ▸ member)

/-- Equal retained coordinates read the same prepared root-program name at every original sheet index. -/
theorem cachedAt_name_congr (vertices : Vertices budget) {first last : Gaussian.Basic.Canonical}
    (same : first = last) (firstMember : first ∈ vertices.coordinates) (lastMember : last ∈ vertices.coordinates)
    (index : Fin degree.value) :
    ((((vertices.cachedAt first firstMember).2.frame.owners index).value
      (vertices.cachedAt first firstMember).2.original.1).name) =
        ((((vertices.cachedAt last lastMember).2.frame.owners index).value
          (vertices.cachedAt last lastMember).2.original.1).name) := by
  cases same
  rfl

/-- Equality of retained vertex banks transports exact lookup without changing either coordinate or fibre. -/
theorem cachedAt_congr {first last : Vertices budget} (same : first = last) (point : Gaussian.Basic.Canonical)
    (firstMember : point ∈ first.coordinates) (lastMember : point ∈ last.coordinates) :
    first.cachedAt point firstMember = last.cachedAt point lastMember := by
  cases same
  rfl

/-- Lookup in an automatically built vertex bank returns the exact fibre built or reused at that same point. -/
theorem ofBudget_cachedAt (budget : Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (cache : List (Grid.FrameBank.Entry (PointFibre budget))) (point : Gaussian.Basic.Canonical)
    (member : point ∈ (ofBudget budget atLeastTwo cache).coordinates) :
    (ofBudget budget atLeastTwo cache).cachedAt point member =
      (entryOfPoint budget atLeastTwo
        ⟨point, (ofBudget budget atLeastTwo cache).coordinates_eq ▸ member⟩ cache).frame :=
  Grid.FrameBank.Entry.lookup_ofPoints _ _ point
    ((ofBudget budget atLeastTwo cache).coordinates_eq ▸ member)

/-- Refine a retained vertex bank to a depth floor using its original preparation data and cached fibres.

The original coordinate bank is passed as the new construction's cache.
Every original coordinate remains in the finer corner spine, and new
coordinates alone materialize new original and prepared fibres.
-/
def withDepthFloor (vertices : Vertices budget) (floor : Nat) (atLeastTwo : 2 ≤ degree.value) :
    Vertices (budget.withDepthFloor floor) :=
  ofBudget (budget.withDepthFloor floor) atLeastTwo vertices.entries

/-- Every original cached coordinate remains in the actual depth-refined vertex bank. -/
theorem withDepthFloor_member (vertices : Vertices budget) (floor : Nat) (atLeastTwo : 2 ≤ degree.value)
    {point : Gaussian.Basic.Canonical} (member : point ∈ vertices.coordinates) :
    point ∈ (vertices.withDepthFloor floor atLeastTwo).coordinates := by
  rewrite [vertices.coordinates_eq] at member
  have finer : point ∈ Deduplicate.deduplicateCandidates (budget.withDepthFloor floor).cornerPoints :=
    (Deduplicate.mem_deduplicateCandidates point _).mpr
      (PreparedBoxPartitions.cornerPoints_mono (budget.depth_le_withDepthFloor floor) cell.box
        ((Deduplicate.mem_deduplicateCandidates point _).mp member))
  exact (vertices.withDepthFloor floor atLeastTwo).coordinates_eq.symm ▸ finer

/-- Refinement reads the same original cached fibre at every retained original coordinate.

The refined construction's exact lookup is the original entry lookup at
an existing coordinate. Both the complete original frame and all stored
prepared tracks are retained as the same payload, rather than reconstructed
from a numerically equal root reading.
-/
theorem withDepthFloor_cachedAt (vertices : Vertices budget) (floor : Nat) (atLeastTwo : 2 ≤ degree.value)
    (point : Gaussian.Basic.Canonical) (member : point ∈ vertices.coordinates) :
    (vertices.withDepthFloor floor atLeastTwo).cachedAt point
      (vertices.withDepthFloor_member floor atLeastTwo member) = vertices.cachedAt point member := by
  exact (ofBudget_cachedAt (budget.withDepthFloor floor) atLeastTwo vertices.entries point
    (vertices.withDepthFloor_member floor atLeastTwo member)).trans
      (Grid.FrameBank.Entry.lookupOrBuild_eq_lookup point vertices.entries
        (vertices.entries_eq.symm ▸ member) _)

/-- Read the same cached prepared fibre at a retained actual coordinate with its original cell containment. -/
@[expose] def fibre (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (inside : cell.box.Contains point) (member : point ∈ vertices.coordinates) : Fibre budget point inside :=
  (vertices.cachedAt point member).2

/-- The original positive sheet count times the retained distinct coordinate count. -/
@[expose] def count (vertices : Vertices budget) : Nat := degree.value * vertices.coordinates.length

/-- Read the original base coordinate from a lifted bounded product index. -/
@[expose] def coordinate (vertices : Vertices budget) (index : Fin vertices.count) : Gaussian.Basic.Canonical :=
  Topology.Mesh.CoordinateTriangulation.vertexAt vertices.coordinates (Code.first degree.positive index)

/-- Every lifted bounded vertex reads a coordinate in the same original retained coordinate spine. -/
theorem coordinate_mem (vertices : Vertices budget) (index : Fin vertices.count) :
    vertices.coordinate index ∈ vertices.coordinates := List.getElem_mem (Code.first degree.positive index).isLt

/-- The original retained coordinate spine contains no repeated coordinate. -/
theorem coordinates_nodup (vertices : Vertices budget) : vertices.coordinates.Nodup :=
  vertices.coordinates_eq.symm ▸ Deduplicate.deduplicateCandidates_nodup budget.cornerPoints

/-- Read the original bounded sheet label from the same lifted product index. -/
@[expose] def sheet (vertices : Vertices budget) (index : Fin vertices.count) : Fin degree.value :=
  Code.second degree.positive index

/-- Pair an original retained coordinate's first position with its supplied original sheet label. -/
@[expose] def index (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ vertices.coordinates) (sheet : Fin degree.value) : Fin vertices.count :=
  Code.encode (Topology.Mesh.CoordinateTriangulation.lookupVertex point vertices.coordinates member).index sheet

/-- A lifted original coordinate index reads back that same actual coordinate. -/
theorem coordinate_index (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ vertices.coordinates) (sheet : Fin degree.value) :
    vertices.coordinate (vertices.index point member sheet) = point := by
  rewrite [coordinate, index, Code.first_encode]
  exact (Topology.Mesh.CoordinateTriangulation.lookupVertex point vertices.coordinates member).coordinate_eq

/-- A lifted original coordinate index retains the same supplied bounded sheet label. -/
theorem sheet_index (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ vertices.coordinates) (sheet : Fin degree.value) :
    vertices.sheet (vertices.index point member sheet) = sheet := Code.second_encode degree.positive _ _

/-- Read one original prepared root program at a retained exact coordinate and its same sheet label. -/
@[expose] def valueAt (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ vertices.coordinates) (sheet : Fin degree.value) : CoherentNamed :=
  let fibre := (vertices.cachedAt point member).2
  (fibre.frame.owners sheet).value fibre.original.1

/-- Equal retained coordinates and the same sheet label read the identical original prepared root program. -/
theorem valueAt_congr (vertices : Vertices budget) {first last : Gaussian.Basic.Canonical}
    (same : first = last) (firstMember : first ∈ vertices.coordinates) (lastMember : last ∈ vertices.coordinates)
    (sheet : Fin degree.value) : vertices.valueAt first firstMember sheet = vertices.valueAt last lastMember sheet := by
  cases same
  rfl

/-- Read the same original prepared root program at a lifted bounded vertex. -/
@[expose] def value (vertices : Vertices budget) (index : Fin vertices.count) : CoherentNamed :=
  vertices.valueAt (vertices.coordinate index) (vertices.coordinate_mem index) (vertices.sheet index)

/-- The original prepared fibre certifies the nonzero polynomial value at its retained lifted vertex. -/
theorem nonzero (vertices : Vertices budget) (index : Fin vertices.count) :
    polynomial.eval (vertices.coordinate index) ≠ 0 :=
  (vertices.cachedAt (vertices.coordinate index) (vertices.coordinate_mem index)).2.original.1

/-- Read the same original power-root occurrence at a retained lifted vertex and its original sheet label. -/
@[expose] def occurrence (vertices : Vertices budget) (index : Fin vertices.count) :
    Power.Occurrence (polynomial.eval (vertices.coordinate index)) degree :=
  (vertices.cachedAt (vertices.coordinate index) (vertices.coordinate_mem index)).2.frame.owners (vertices.sheet index)

/-- The prepared vertex value is the same original occurrence's complete root program. -/
theorem value_eq_occurrence (vertices : Vertices budget) (index : Fin vertices.count) :
    vertices.value index = (vertices.occurrence index).value (vertices.nonzero index) := rfl

/-- An original lifted coordinate index reads its same original prepared root program and sheet. -/
theorem value_index (vertices : Vertices budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ vertices.coordinates) (sheet : Fin degree.value) :
    vertices.value (vertices.index point member sheet) = vertices.valueAt point member sheet := by
  unfold value
  rewrite [vertices.sheet_index]
  exact vertices.valueAt_congr (vertices.coordinate_index point member sheet) _ member sheet

/-- Equal coordinates and operationally equivalent original root programs determine the same lifted vertex.

Coordinate uniqueness identifies the original base-position indices. The
same cached complete frame distinguishes its sheet labels, and the original
product code then recovers the identical bounded vertex without a quotient.
-/
theorem value_distinguish (vertices : Vertices budget) (first last : Fin vertices.count)
    (same : vertices.coordinate first = vertices.coordinate last)
    (equivalent : NamedEquivalent (vertices.value first).name (vertices.value last).name) : first = last := by
  have targetValue := vertices.valueAt_congr same (vertices.coordinate_mem first) (vertices.coordinate_mem last)
    (vertices.sheet last)
  change NamedEquivalent
    (vertices.valueAt (vertices.coordinate first) (vertices.coordinate_mem first) (vertices.sheet first)).name
    (vertices.valueAt (vertices.coordinate last) (vertices.coordinate_mem last)
      (vertices.sheet last)).name at equivalent
  rewrite [← targetValue] at equivalent
  have sheets := (vertices.cachedAt (vertices.coordinate first) (vertices.coordinate_mem first)).2.frame.distinguish
    (vertices.sheet first) (vertices.sheet last) equivalent
  have positions := List.Nodup.getElem_index_injective vertices.coordinates_nodup
    (Code.first degree.positive first).isLt (Code.first degree.positive last).isLt same
  have baseIndices := Fin.ext positions
  exact (Code.encode_decode degree.positive first).symm.trans
    ((congrArg₂ Code.encode baseIndices sheets).trans (Code.encode_decode degree.positive last))

/-- The original prepared root program materialized once at every same lifted bounded vertex. -/
@[expose] def Values (vertices : Vertices budget) : Type 1 :=
  {values : Data.Vector CoherentNamed vertices.count // ∀ index, values index = vertices.value index}

namespace Values

variable {vertices : Vertices budget}

/-- Cache every original vertex root program once from the same retained prepared fibres. -/
def ofVertices (vertices : Vertices budget) : Values vertices :=
  ⟨Vector.Basic.vectorOfFn vertices.value, Vector.Basic.vectorOfFn_apply vertices.value⟩

/-- Read the same stored original root program at its bounded vertex. -/
@[expose] def get (values : Values vertices) (index : Fin vertices.count) : CoherentNamed := values.val index

/-- Every cache read is the identical original prepared root program at that same vertex. -/
theorem get_eq (values : Values vertices) (index : Fin vertices.count) : values.get index = vertices.value index :=
  values.property index

end Values

/-- Equal retained coordinates and the same original sheet label determine the same lifted bounded vertex. -/
theorem index_same (vertices : Vertices budget) {first last : Gaussian.Basic.Canonical}
    (firstMember : first ∈ vertices.coordinates) (lastMember : last ∈ vertices.coordinates)
    (same : first = last) (sheet : Fin degree.value) :
    vertices.index first firstMember sheet = vertices.index last lastMember sheet := by
  subst last
  rfl

/-- Read an indexed actual local move between the same retained original coordinate fibres. -/
@[expose] def indexedMove (vertices : Vertices budget) {first last : Gaussian.Basic.Canonical}
    {firstInside : cell.box.Contains first} {lastInside : cell.box.Contains last}
    {firstMember : first ∈ vertices.coordinates} {lastMember : last ∈ vertices.coordinates}
    (move : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame) (sheet : Fin degree.value) : OrientedEdge vertices.count :=
  ⟨vertices.index first firstMember sheet, vertices.index last lastMember (move.targetIndex sheet)⟩

/-- Opposite actual local moves give literal opposite indexed edges at the retained transported source label. -/
theorem indexedMove_opposite (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    {first last : Gaussian.Basic.Canonical} {firstInside : cell.box.Contains first}
    {lastInside : cell.box.Contains last}
    {firstMember : first ∈ vertices.coordinates} {lastMember : last ∈ vertices.coordinates}
    (forward : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame)
    (backward : Move (vertices.fibre last lastInside lastMember).frame
      (vertices.fibre first firstInside firstMember).frame) (sheet : Fin degree.value) :
    vertices.indexedMove backward (forward.targetIndex sheet) = (vertices.indexedMove forward sheet).reverse := by
  unfold indexedMove
  rewrite [Preparation.Budget.FibreAt.two_move_return _ _ atLeastTwo forward backward sheet]
  rfl

/-- Equal actual endpoint coordinates identify opposite indexed moves despite different containment witnesses. -/
theorem indexedMove_opposite_of_points (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value)
    {first last reverseFirst reverseLast : Gaussian.Basic.Canonical}
    {firstInside : cell.box.Contains first} {lastInside : cell.box.Contains last}
    {reverseFirstInside : cell.box.Contains reverseFirst} {reverseLastInside : cell.box.Contains reverseLast}
    {firstMember : first ∈ vertices.coordinates} {lastMember : last ∈ vertices.coordinates}
    {reverseFirstMember : reverseFirst ∈ vertices.coordinates} {reverseLastMember : reverseLast ∈ vertices.coordinates}
    (forward : Move (vertices.fibre first firstInside firstMember).frame
      (vertices.fibre last lastInside lastMember).frame)
    (backward : Move (vertices.fibre reverseFirst reverseFirstInside reverseFirstMember).frame
      (vertices.fibre reverseLast reverseLastInside reverseLastMember).frame)
    (start_eq : reverseFirst = last) (finish_eq : reverseLast = first) (sheet : Fin degree.value) :
    vertices.indexedMove backward (forward.targetIndex sheet) = (vertices.indexedMove forward sheet).reverse := by
  subst reverseFirst
  subst reverseLast
  exact vertices.indexedMove_opposite atLeastTwo forward backward sheet

/-- Construct actual closed leaf circuits from the same shared cached corner fibres. -/
@[expose] def corners (vertices : Vertices budget) (atLeastTwo : 2 ≤ degree.value) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box) : Corners budget leaf member :=
  let included := budget.corners_mem member
  let lowerLeft := vertices.fibre (Box.Gaussian.Corners.lowerLeft leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf)) (vertices.member included.1)
  let lowerRight := vertices.fibre (Box.Gaussian.Corners.lowerRight leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf)) (vertices.member included.2.1)
  let upperRight := vertices.fibre (Box.Gaussian.Corners.upperRight leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf)) (vertices.member included.2.2.1)
  let upperLeft := vertices.fibre (Box.Gaussian.Corners.upperLeft leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf)) (vertices.member included.2.2.2)
  Corners.ofFibres budget atLeastTwo member lowerLeft lowerRight upperRight upperLeft

end Vertices

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
