module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Coordinates.Comparison
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Comparison
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Fin.Two
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Topology.Polygon.Stokes

/-! Saved leaf and mesh-side inverse outputs compare at the same rational
base point. The retained face circuit identifies their original cached
source fibres, while each output keeps its own inverse-coordinate bank. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- Equal cached source fibres give the same selected label for two moves to one actual target frame. -/
private theorem cached_source_moves_agree (vertices : Vertices budget)
    (origin : Gaussian.Basic.Canonical) (originInside : cell.box.Contains origin)
    (originMember : origin ∈ vertices.coordinates) (source : Fibre budget origin originInside)
    (source_eq : source = (vertices.cachedAt origin originMember).2)
    (otherOrigin : Gaussian.Basic.Canonical) (otherMember : otherOrigin ∈ vertices.coordinates)
    (same : otherOrigin = origin) {point : Gaussian.Basic.Canonical} {pointInside : cell.box.Contains point}
    (target : Fibre budget point pointInside) (atLeastTwo : 2 ≤ degree.value)
    (first : Move source.frame target.frame)
    (second : Move (vertices.cachedAt otherOrigin otherMember).2.frame target.frame)
    (sheet : Fin degree.value) : first.targetIndex sheet = second.targetIndex sheet := by
  subst otherOrigin
  cases source_eq
  exact Move.targetIndex_eq atLeastTwo first second sheet

/-- Equal retained corner caches identify the route types without constructing another move row bank.

Only the actual target coordinate and its cached fibre identity are
transported. A consumer can pass the same saved move through this equality.
-/
private theorem cached_target_move_type_eq (vertices : Vertices budget)
    {firstPoint : Gaussian.Basic.Canonical} {firstInside : cell.box.Contains firstPoint}
    (first : Fibre budget firstPoint firstInside)
    (origin : Gaussian.Basic.Canonical) (originInside : cell.box.Contains origin)
    (originMember : origin ∈ vertices.coordinates) (target : Fibre budget origin originInside)
    (target_eq : target = (vertices.cachedAt origin originMember).2)
    (otherOrigin : Gaussian.Basic.Canonical) (otherMember : otherOrigin ∈ vertices.coordinates)
    (same : otherOrigin = origin) :
    Move first.frame target.frame = Move first.frame (vertices.cachedAt otherOrigin otherMember).2.frame := by
  subst otherOrigin
  exact congrArg (fun current : Fibre budget origin originInside => Move first.frame current.frame) target_eq

/-- An actual route to a saved corner keeps its scalar classification after equal cache-index transport.

The coordinate and fibre identities transport the same original endpoint
frame. The supplied pointwise classification is then specialized to the
actual route, without an equality of classification functions.
-/
private theorem cached_target_route_agrees (vertices : Vertices budget)
    {firstPoint : Gaussian.Basic.Canonical} {firstInside : cell.box.Contains firstPoint}
    (first : Fibre budget firstPoint firstInside)
    (origin : Gaussian.Basic.Canonical) (originInside : cell.box.Contains origin)
    (originMember : origin ∈ vertices.coordinates) (target : Fibre budget origin originInside)
    (target_eq : target = (vertices.cachedAt origin originMember).2)
    (otherOrigin : Gaussian.Basic.Canonical) (otherMember : otherOrigin ∈ vertices.coordinates)
    (same : otherOrigin = origin) (sheet selected : Fin degree.value)
    (classified : ∀ move : Move first.frame target.frame, move.targetIndex sheet = selected)
    (direct : Move first.frame (vertices.cachedAt otherOrigin otherMember).2.frame) :
    direct.targetIndex sheet = selected := by
  subst otherOrigin
  cases target_eq
  exact classified direct

namespace Mesh.EdgeBank.Entry

/-- A saved positive side equality also identifies its reverse traversal at the stored forward endpoint label. -/
private theorem signed_edge_of_positive {vertices : Vertices budget}
    (entry : Entry vertices) (reversed : Bool) (sheet : Fin degree.value)
    (edge : OrientedEdge vertices.count) (positive : entry.indexedEdge false sheet = edge) :
    entry.indexedEdge reversed (if reversed then entry.matching.forward sheet else sheet) =
      if reversed then edge.reverse else edge := by
  cases reversed with
  | false => exact positive
  | true =>
      exact (entry.indexedEdge_reverse (entry.matching.forward sheet)).trans
        (congrArg OrientedEdge.reverse
          ((congrArg (entry.indexedEdge false) (entry.matching.backward_forward sheet)).trans positive))

end Mesh.EdgeBank.Entry

namespace Faces

open Mesh.EdgeBank

/-- The stored lower-left corner is the original mesh vertex cache at that same coordinate. -/
private theorem lowerLeft_cached {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) :
    faces.corners.lowerLeft = (vertices.cachedAt (Box.Gaussian.Corners.lowerLeft leaf)
      (vertices.member (budget.corners_mem member).1)).2 :=
  congrArg (fun current : Corners budget leaf member => current.lowerLeft) faces.corners_eq

/-- The same retained bottom entry keeps its two original leaf-corner coordinates. -/
private theorem bottom_coordinates {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Mesh.EdgeBank.Entry vertices)
    (entry_eq : entry = faces.bottomEntry) :
    entry.first = Box.Gaussian.Corners.lowerLeft leaf ∧
      entry.last = Box.Gaussian.Corners.lowerRight leaf :=
  ⟨congrArg Mesh.EdgeBank.Entry.first entry_eq, congrArg Mesh.EdgeBank.Entry.last entry_eq⟩

/-- A saved signed bottom-side point lies in the same original leaf in either traversal orientation. -/
public theorem bottom_point_inside {mesh : Mesh budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = faces.bottomEntry) (reversed : Bool) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : leaf.Contains (entry.signedPoint reversed time) := by
  have endpoints := faces.bottom_coordinates entry entry_eq
  have firstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.lowerLeft_inside leaf
  have lastInside : leaf.Contains entry.last :=
    endpoints.2.symm ▸ Box.Gaussian.Corners.lowerRight_inside leaf
  exact Box.contains_line firstInside lastInside (Mesh.EdgeBank.Entry.orientedTime_inside reversed unit)

/-- The signed bottom lift is the same original face side at its internally recovered lower-left sheet.

Reverse traversal uses the positive entry's stored preimage and reverses
that same actual face side. Both bounded endpoint labels are retained.
-/
public theorem bottom_edge_eq {mesh : Mesh budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = faces.bottomEntry) (reversed : Bool) (incoming : Fin degree.value) :
    entry.indexedEdge reversed incoming =
      if reversed then
        (⟨(faces.quadrilateralAt (entry.sourceSheet reversed incoming)).first,
          (faces.quadrilateralAt (entry.sourceSheet reversed incoming)).second⟩ :
          OrientedEdge mesh.vertices.count).reverse
      else
        ⟨(faces.quadrilateralAt (entry.sourceSheet reversed incoming)).first,
          (faces.quadrilateralAt (entry.sourceSheet reversed incoming)).second⟩ := by
  have positive (sheet : Fin degree.value) : entry.indexedEdge false sheet =
      (⟨(faces.quadrilateralAt sheet).first, (faces.quadrilateralAt sheet).second⟩ :
        OrientedEdge mesh.vertices.count) := by
    refine (congrArg (fun current : Mesh.EdgeBank.Entry mesh.vertices =>
      current.indexedEdge false sheet) entry_eq).trans ?_
    rewrite [faces.quadrilateralAt_eq, Mesh.EdgeBank.Entry.indexedEdge_forward]
    cases faces with
    | mk corners atLeastTwo same quadrilaterals quadrilateralsEq =>
        subst corners
        rfl
  cases reversed with
  | false => exact positive incoming
  | true =>
      exact (entry.indexedEdge_reverse incoming).trans
        (congrArg OrientedEdge.reverse (positive (entry.matching.backward incoming)))

/-- A saved lower-left leaf output agrees with its same retained signed bottom-side query.

The supplied entry is the actual bottom entry of the saved face circuit.
Its signed incoming sheet determines the positive source sheet internally,
including reverse traversal through the entry's retained backward map.
Both actual inverse families, both geometric outputs, their original
budgets and the leaf input's scalar base-point identity remain explicit.
The comparison constructs one common query fibre and two local moves;
it never prepares either supplied inverse bank or geometric output.
-/
public def bottom_samples_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (entry_eq : entry = faces.bottomEntry) (entryMember : entry ∈ bank.entries)
    (edgeCoordinates : Mesh.EdgeBank.Entry.Coordinates mesh entry)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (leafCoordinates : ScalarBudget.FibreAt.Coordinates
      (budget := budget.data) faces.corners.lowerLeft)
    (leafInput : GeometricApproximation)
    (leafInside : ∀ stage, leaf.Contains (leafInput.sample stage))
    (leafPoint : ∀ stage, leafInput.sample stage = entry.signedPoint reversed time)
    (leafSamples : LeafSamples budget member (Box.Gaussian.Corners.lowerLeft_inside leaf)
      faces.corners.lowerLeft leafCoordinates (entry.sourceSheet reversed incoming) leafInput leafInside)
    (leafOutput : {value : GeometricApproximation // value = leafSamples.geometric})
    (edgeSamples : Mesh.EdgeBank.Entry.SignedSamples budget mesh bank entry entryMember edgeCoordinates
      reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation leafOutput.val.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples).name := by
  let point := entry.signedPoint reversed time
  have pointLeaf : leaf.Contains point := faces.bottom_point_inside entry entry_eq reversed unit
  have pointCell : cell.box.Contains point := budget.leaf_contains member pointLeaf
  let target := budget.fibreAt point pointCell mesh.atLeastTwo
  let source := faces.corners.lowerLeft
  let edgeSource := (mesh.vertices.cachedAt entry.first entry.firstMember).2
  let firstMove := Move.ofFrames mesh.atLeastTwo source.frame target.frame source.separated (fun index => by
    rewrite [source.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.lowerLeft_inside leaf) pointLeaf)
  have endpoints := faces.bottom_coordinates entry entry_eq
  have entryFirstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.lowerLeft_inside leaf
  let edgeMove := Move.ofFrames mesh.atLeastTwo edgeSource.frame target.frame edgeSource.separated (fun index => by
    rewrite [edgeSource.bound index]
    exact budget.leaf_movement_small member entryFirstInside pointLeaf)
  have selected : firstMove.targetIndex (entry.sourceSheet reversed incoming) =
      edgeMove.targetIndex (entry.sourceSheet reversed incoming) :=
    cached_source_moves_agree mesh.vertices (Box.Gaussian.Corners.lowerLeft leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf))
      (mesh.vertices.member (budget.corners_mem member).1) source faces.lowerLeft_cached
      entry.first entry.firstMember endpoints.1 target mesh.atLeastTwo firstMove edgeMove
      (entry.sourceSheet reversed incoming)
  have leafConstant : ∀ stage, (budget.displacement (Box.Gaussian.Corners.lowerLeft leaf)
      leafInput).sample stage = polynomial.eval point - polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf) := by
    intro stage
    exact (budget.displacement_sample (Box.Gaussian.Corners.lowerLeft leaf) leafInput stage).trans
      (congrArg (fun current : Gaussian.Basic.Canonical =>
        polynomial.eval current - polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf)) (leafPoint stage))
  have edgeConstant : ∀ stage, (Entry.Samples.displacement (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples).sample stage =
      polynomial.eval point - polynomial.eval entry.first := by
    intro stage
    exact Entry.Samples.displacement_sample (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples stage
  exact Segment.Budget.FibreAt.Coordinates.equivalent_at_common_target source edgeSource target
    leafCoordinates edgeCoordinates (entry.sourceSheet reversed incoming) (entry.sourceSheet reversed incoming)
    leafSamples (fun stage => Entry.Samples.original (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples stage) leafOutput
    ⟨Entry.Samples.geometric (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples,
      Entry.Samples.geometric_eq (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples⟩
    leafConstant edgeConstant firstMove edgeMove selected

/-- The stored lower-right corner is the same original mesh vertex cache at that coordinate. -/
private theorem lowerRight_cached {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) :
    faces.corners.lowerRight = (vertices.cachedAt (Box.Gaussian.Corners.lowerRight leaf)
      (vertices.member (budget.corners_mem member).2.1)).2 :=
  congrArg (fun current : Corners budget leaf member => current.lowerRight) faces.corners_eq

/-- The same retained right entry keeps its two actual corner coordinates. -/
private theorem right_coordinates {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.rightEntry) :
    entry.first = Box.Gaussian.Corners.lowerRight leaf ∧
      entry.last = Box.Gaussian.Corners.upperRight leaf :=
  ⟨congrArg Entry.first entry_eq, congrArg Entry.last entry_eq⟩

/-- A saved signed right-side point lies in its same original leaf in either orientation. -/
public theorem right_point_inside {mesh : Mesh budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entry_eq : entry = faces.rightEntry) (reversed : Bool) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : leaf.Contains (entry.signedPoint reversed time) := by
  have endpoints := faces.right_coordinates entry entry_eq
  have firstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.lowerRight_inside leaf
  have lastInside : leaf.Contains entry.last :=
    endpoints.2.symm ▸ Box.Gaussian.Corners.upperRight_inside leaf
  exact Box.contains_line firstInside lastInside (Entry.orientedTime_inside reversed unit)

/-- The signed right lift is the same actual face side at its retained corner-route sheet.

The original leaf sheet is transported along the saved counterclockwise
corner moves. Reverse traversal starts at the same entry's stored forward
label and reverses that exact indexed side.
-/
public theorem right_edge_eq {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.rightEntry) (reversed : Bool) (sheet : Fin degree.value) :
    entry.indexedEdge reversed
      (if reversed then entry.matching.forward (faces.corners.bottom.targetIndex sheet)
       else faces.corners.bottom.targetIndex sheet) =
      if reversed then
        (⟨(faces.quadrilateralAt sheet).second, (faces.quadrilateralAt sheet).third⟩ :
          OrientedEdge vertices.count).reverse
      else ⟨(faces.quadrilateralAt sheet).second, (faces.quadrilateralAt sheet).third⟩ := by
  refine Entry.signed_edge_of_positive entry reversed (faces.corners.bottom.targetIndex sheet)
    ⟨(faces.quadrilateralAt sheet).second, (faces.quadrilateralAt sheet).third⟩ ?_
  refine (congrArg (fun current : Entry vertices => current.indexedEdge false
    (faces.corners.bottom.targetIndex sheet)) entry_eq).trans ?_
  rewrite [faces.quadrilateralAt_eq, Entry.indexedEdge_forward]
  cases faces with
  | mk corners atLeastTwo same quadrilaterals quadrilateralsEq =>
      subst corners
      rfl

/-- Every direct move to the saved right source reads the same original corner-route sheet.

The retained lower-right cache identity compares this actual move with
the same saved bottom move at the original leaf sheet.
-/
private theorem right_route {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.rightEntry) (sheet : Fin degree.value)
    (direct : Move faces.corners.lowerLeft.frame (vertices.cachedAt entry.first entry.firstMember).2.frame) :
    direct.targetIndex sheet = faces.corners.bottom.targetIndex sheet := by
  have endpoints := faces.right_coordinates entry entry_eq
  refine cached_target_route_agrees vertices faces.corners.lowerLeft
    (Box.Gaussian.Corners.lowerRight leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf))
    (vertices.member (budget.corners_mem member).2.1) faces.corners.lowerRight
    faces.lowerRight_cached entry.first entry.firstMember endpoints.1 sheet
    (faces.corners.bottom.targetIndex sheet) ?_ direct
  intro move
  exact Move.targetIndex_eq faces.atLeastTwo move faces.corners.bottom sheet

/-- The stored upper-right corner is the same original mesh vertex cache at that coordinate. -/
private theorem upperRight_cached {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) :
    faces.corners.upperRight = (vertices.cachedAt (Box.Gaussian.Corners.upperRight leaf)
      (vertices.member (budget.corners_mem member).2.2.1)).2 :=
  congrArg (fun current : Corners budget leaf member => current.upperRight) faces.corners_eq

/-- The same retained top entry keeps its two actual corner coordinates. -/
private theorem top_coordinates {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.topEntry) :
    entry.first = Box.Gaussian.Corners.upperRight leaf ∧
      entry.last = Box.Gaussian.Corners.upperLeft leaf :=
  ⟨congrArg Entry.first entry_eq, congrArg Entry.last entry_eq⟩

/-- A saved signed top-side point lies in its same original leaf in either orientation. -/
public theorem top_point_inside {mesh : Mesh budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entry_eq : entry = faces.topEntry) (reversed : Bool) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : leaf.Contains (entry.signedPoint reversed time) := by
  have endpoints := faces.top_coordinates entry entry_eq
  have firstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.upperRight_inside leaf
  have lastInside : leaf.Contains entry.last :=
    endpoints.2.symm ▸ Box.Gaussian.Corners.upperLeft_inside leaf
  exact Box.contains_line firstInside lastInside (Entry.orientedTime_inside reversed unit)

/-- The signed top lift is the same actual face side at its retained corner-route sheet.

The original leaf sheet is transported along the saved counterclockwise
corner moves. Reverse traversal starts at the same entry's stored forward
label and reverses that exact indexed side.
-/
public theorem top_edge_eq {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.topEntry) (reversed : Bool) (sheet : Fin degree.value) :
    entry.indexedEdge reversed
      (if reversed then entry.matching.forward
        (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))
       else faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)) =
      if reversed then
        (⟨(faces.quadrilateralAt sheet).third, (faces.quadrilateralAt sheet).fourth⟩ :
          OrientedEdge vertices.count).reverse
      else ⟨(faces.quadrilateralAt sheet).third, (faces.quadrilateralAt sheet).fourth⟩ := by
  refine Entry.signed_edge_of_positive entry reversed
    (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))
    ⟨(faces.quadrilateralAt sheet).third, (faces.quadrilateralAt sheet).fourth⟩ ?_
  refine (congrArg (fun current : Entry vertices => current.indexedEdge false
    (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))) entry_eq).trans ?_
  rewrite [faces.quadrilateralAt_eq, Entry.indexedEdge_forward]
  cases faces with
  | mk corners atLeastTwo same quadrilaterals quadrilateralsEq =>
      subst corners
      rfl

/-- Every direct move to the saved top source reads the same original corner-route sheet.

The original same-budget composition law compares the saved bottom and
right moves with this direct move. The cell budget supplies all three
actual radicand bounds at their retained corner coordinates.
-/
private theorem top_route {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.topEntry) (sheet : Fin degree.value)
    (direct : Move faces.corners.lowerLeft.frame (vertices.cachedAt entry.first entry.firstMember).2.frame) :
    direct.targetIndex sheet = faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet) := by
  have endpoints := faces.top_coordinates entry entry_eq
  refine cached_target_route_agrees vertices faces.corners.lowerLeft
    (Box.Gaussian.Corners.upperRight leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf))
    (vertices.member (budget.corners_mem member).2.2.1) faces.corners.upperRight
    faces.upperRight_cached entry.first entry.firstMember endpoints.1 sheet
    (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)) ?_ direct
  intro move
  exact (Preparation.Budget.FibreAt.move_targetIndex_comp_independent
    faces.corners.lowerLeft faces.corners.lowerRight faces.corners.upperRight
    faces.corners.bottom faces.corners.right move
    (budget.parameterLower (Box.Gaussian.Corners.upperRight leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.upperRight_inside leaf)))
    (budget.parameterUpper (Box.Gaussian.Corners.lowerLeft leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf)))
    (budget.parameterUpper (Box.Gaussian.Corners.lowerRight leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf))) sheet).symm

/-- The stored upper-left corner is the same original mesh vertex cache at that coordinate. -/
private theorem upperLeft_cached {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) :
    faces.corners.upperLeft = (vertices.cachedAt (Box.Gaussian.Corners.upperLeft leaf)
      (vertices.member (budget.corners_mem member).2.2.2)).2 :=
  congrArg (fun current : Corners budget leaf member => current.upperLeft) faces.corners_eq

/-- The same retained left entry keeps its two actual corner coordinates. -/
private theorem left_coordinates {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.leftEntry) :
    entry.first = Box.Gaussian.Corners.upperLeft leaf ∧
      entry.last = Box.Gaussian.Corners.lowerLeft leaf :=
  ⟨congrArg Entry.first entry_eq, congrArg Entry.last entry_eq⟩

/-- A saved signed left-side point lies in its same original leaf in either orientation. -/
public theorem left_point_inside {mesh : Mesh budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entry_eq : entry = faces.leftEntry) (reversed : Bool) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) : leaf.Contains (entry.signedPoint reversed time) := by
  have endpoints := faces.left_coordinates entry entry_eq
  have firstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.upperLeft_inside leaf
  have lastInside : leaf.Contains entry.last :=
    endpoints.2.symm ▸ Box.Gaussian.Corners.lowerLeft_inside leaf
  exact Box.contains_line firstInside lastInside (Entry.orientedTime_inside reversed unit)

/-- The signed left lift is the same actual face side at its retained corner-route sheet.

The original leaf sheet is transported along the saved counterclockwise
corner moves. Reverse traversal starts at the same entry's stored forward
label and reverses that exact indexed side.
-/
public theorem left_edge_eq {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.leftEntry) (reversed : Bool) (sheet : Fin degree.value) :
    entry.indexedEdge reversed
      (if reversed then entry.matching.forward (faces.corners.top.targetIndex
        (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)))
       else faces.corners.top.targetIndex
        (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))) =
      if reversed then
        (⟨(faces.quadrilateralAt sheet).fourth, (faces.quadrilateralAt sheet).first⟩ :
          OrientedEdge vertices.count).reverse
      else ⟨(faces.quadrilateralAt sheet).fourth, (faces.quadrilateralAt sheet).first⟩ := by
  refine Entry.signed_edge_of_positive entry reversed (faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)))
    ⟨(faces.quadrilateralAt sheet).fourth, (faces.quadrilateralAt sheet).first⟩ ?_
  refine (congrArg (fun current : Entry vertices => current.indexedEdge false
    (faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)))) entry_eq).trans ?_
  rewrite [faces.quadrilateralAt_eq, Entry.indexedEdge_forward]
  cases faces with
  | mk corners atLeastTwo same quadrilaterals quadrilateralsEq =>
      subst corners
      let quad := vertices.quadrilateral (vertices.corners atLeastTwo member) sheet
      let ending := fun finalSheet : Fin degree.value =>
        (⟨quad.fourth, vertices.index (Box.Gaussian.Corners.lowerLeft leaf)
          (vertices.member (budget.corners_mem member).1) finalSheet⟩ : OrientedEdge vertices.count)
      exact congrArg ending ((vertices.corners atLeastTwo member).closed sheet)

/-- Every direct move to the saved left source reads the same original corner-route sheet.

The saved left move returns both this direct route and the original
three-side corner route to the same leaf sheet. Its own injectivity
identifies those two original upper-left labels.
-/
private theorem left_route {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (entry : Entry vertices)
    (entry_eq : entry = faces.leftEntry) (sheet : Fin degree.value)
    (direct : Move faces.corners.lowerLeft.frame (vertices.cachedAt entry.first entry.firstMember).2.frame) :
    direct.targetIndex sheet = faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)) := by
  have endpoints := faces.left_coordinates entry entry_eq
  refine cached_target_route_agrees vertices faces.corners.lowerLeft
    (Box.Gaussian.Corners.upperLeft leaf)
    (budget.leaf_contains member (Box.Gaussian.Corners.upperLeft_inside leaf))
    (vertices.member (budget.corners_mem member).2.2.2) faces.corners.upperLeft
    faces.upperLeft_cached entry.first entry.firstMember endpoints.1 sheet
    (faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))) ?_ direct
  intro move
  have returned := Preparation.Budget.FibreAt.two_move_return
    faces.corners.lowerLeft faces.corners.upperLeft faces.atLeastTwo move faces.corners.left sheet
  exact faces.corners.left.targetIndex_injective (returned.trans (faces.corners.closed sheet).symm)

/-- A paid actual leaf-to-entry route compares both saved output families at the same rational side point.

The retained route and its scalar sheet equality identify the two actual
inverse sources. The same leaf movement payment constructs one common
query fibre and both local query moves; the original two-move inverse
comparison consumes the supplied families and geometric output caches.
-/
private def samples_equivalent_after_entry_move (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entryMember : entry ∈ bank.entries) (edgeCoordinates : Entry.Coordinates mesh entry)
    (sheet : Fin degree.value) (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) (entryFirstInside : leaf.Contains entry.first)
    (pointLeaf : leaf.Contains (entry.signedPoint reversed time))
    (route : Move faces.corners.lowerLeft.frame (mesh.vertices.cachedAt entry.first entry.firstMember).2.frame)
    (aligned : route.targetIndex sheet = entry.sourceSheet reversed incoming)
    (leafCoordinates : ScalarBudget.FibreAt.Coordinates
      (budget := budget.data) faces.corners.lowerLeft) (leafInput : GeometricApproximation)
    (leafInside : ∀ stage, leaf.Contains (leafInput.sample stage))
    (leafPoint : ∀ stage, leafInput.sample stage = entry.signedPoint reversed time)
    (leafSamples : LeafSamples budget member (Box.Gaussian.Corners.lowerLeft_inside leaf)
      faces.corners.lowerLeft leafCoordinates sheet leafInput leafInside)
    (leafOutput : {value : GeometricApproximation // value = leafSamples.geometric})
    (edgeSamples : Entry.SignedSamples budget mesh bank entry entryMember edgeCoordinates
      reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation leafOutput.val.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples).name := by
  let point := entry.signedPoint reversed time
  have pointCell : cell.box.Contains point := budget.leaf_contains member pointLeaf
  let target := budget.fibreAt point pointCell mesh.atLeastTwo
  let source := faces.corners.lowerLeft
  let edgeSource := (mesh.vertices.cachedAt entry.first entry.firstMember).2
  let direct := Move.ofFrames mesh.atLeastTwo source.frame target.frame source.separated (fun index => by
    rewrite [source.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.lowerLeft_inside leaf) pointLeaf)
  let edgeMove := Move.ofFrames mesh.atLeastTwo edgeSource.frame target.frame edgeSource.separated (fun index => by
    rewrite [edgeSource.bound index]
    exact budget.leaf_movement_small member entryFirstInside pointLeaf)
  have leafConstant : ∀ stage, (budget.displacement (Box.Gaussian.Corners.lowerLeft leaf)
      leafInput).sample stage = polynomial.eval point - polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf) := by
    intro stage
    exact (budget.displacement_sample (Box.Gaussian.Corners.lowerLeft leaf) leafInput stage).trans
      (congrArg (fun current : Gaussian.Basic.Canonical =>
        polynomial.eval current - polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf)) (leafPoint stage))
  have edgeConstant : ∀ stage,
      (Entry.Samples.displacement (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples).sample stage =
      polynomial.eval point - polynomial.eval entry.first := by
    intro stage
    exact Entry.Samples.displacement_sample (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples stage
  exact Segment.Budget.FibreAt.Coordinates.equivalent_after_move source edgeSource target
    leafCoordinates edgeCoordinates sheet (entry.sourceSheet reversed incoming)
    leafSamples (fun stage => Entry.Samples.original (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples stage) leafOutput
    ⟨Entry.Samples.geometric (mesh := mesh) (bank := bank) (member := entryMember)
      (inside := Entry.orientedTime_inside reversed unit) edgeSamples,
      Entry.Samples.geometric_eq (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples⟩
    leafConstant edgeConstant route edgeMove direct aligned
    (budget.parameterLower point pointCell)
    (budget.parameterUpper (Box.Gaussian.Corners.lowerLeft leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerLeft_inside leaf)))
    (budget.parameterUpper entry.first (budget.leaf_contains member entryFirstInside))

/-- A saved lower-left leaf output agrees with its actual signed right-side query.

The original leaf sheet follows the retained corner moves to the positive
entry source. Reverse traversal uses that entry's saved forward endpoint
label. Both supplied inverse banks, sample families and geometric output
caches are retained; the sheet comparison is derived from the actual
face circuit and the original short-route laws.
-/
public def right_samples_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entry_eq : entry = faces.rightEntry) (entryMember : entry ∈ bank.entries)
    (edgeCoordinates : Entry.Coordinates mesh entry) (sheet : Fin degree.value)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (leafCoordinates : ScalarBudget.FibreAt.Coordinates
      (budget := budget.data) faces.corners.lowerLeft) (leafInput : GeometricApproximation)
    (leafInside : ∀ stage, leaf.Contains (leafInput.sample stage))
    (leafPoint : ∀ stage, leafInput.sample stage = entry.signedPoint reversed time)
    (leafSamples : LeafSamples budget member (Box.Gaussian.Corners.lowerLeft_inside leaf)
      faces.corners.lowerLeft leafCoordinates sheet leafInput leafInside)
    (leafOutput : {value : GeometricApproximation // value = leafSamples.geometric})
    (edgeSamples : Entry.SignedSamples budget mesh bank entry entryMember edgeCoordinates reversed
      (if reversed then entry.matching.forward (faces.corners.bottom.targetIndex sheet)
       else faces.corners.bottom.targetIndex sheet) time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation leafOutput.val.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples).name := by
  let positiveSheet := faces.corners.bottom.targetIndex sheet
  let incoming := if reversed then entry.matching.forward positiveSheet else positiveSheet
  have sourceSheet : entry.sourceSheet reversed incoming = positiveSheet :=
    Entry.sourceSheet_from_positive entry reversed positiveSheet
  have endpoints := faces.right_coordinates entry entry_eq
  have entryFirstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.lowerRight_inside leaf
  have pointLeaf := faces.right_point_inside entry entry_eq reversed unit
  let route : Move faces.corners.lowerLeft.frame
      (mesh.vertices.cachedAt entry.first entry.firstMember).2.frame :=
    Eq.mp (cached_target_move_type_eq mesh.vertices faces.corners.lowerLeft
      (Box.Gaussian.Corners.lowerRight leaf)
      (budget.leaf_contains member (Box.Gaussian.Corners.lowerRight_inside leaf))
      (mesh.vertices.member (budget.corners_mem member).2.1) faces.corners.lowerRight
      faces.lowerRight_cached entry.first entry.firstMember endpoints.1) faces.corners.bottom
  exact samples_equivalent_after_entry_move budget mesh bank faces entry entryMember edgeCoordinates
    sheet reversed incoming time unit entryFirstInside pointLeaf route
    ((faces.right_route entry entry_eq sheet route).trans sourceSheet.symm)
    leafCoordinates leafInput leafInside leafPoint leafSamples leafOutput edgeSamples

/-- A saved lower-left leaf output agrees with its actual signed top-side query.

The original leaf sheet follows the retained corner moves to the positive
entry source. Reverse traversal uses that entry's saved forward endpoint
label. Both supplied inverse banks, sample families and geometric output
caches are retained; the sheet comparison is derived from the actual
face circuit and the original short-route laws.
-/
public def top_samples_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entry_eq : entry = faces.topEntry) (entryMember : entry ∈ bank.entries)
    (edgeCoordinates : Entry.Coordinates mesh entry) (sheet : Fin degree.value)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (leafCoordinates : ScalarBudget.FibreAt.Coordinates
      (budget := budget.data) faces.corners.lowerLeft) (leafInput : GeometricApproximation)
    (leafInside : ∀ stage, leaf.Contains (leafInput.sample stage))
    (leafPoint : ∀ stage, leafInput.sample stage = entry.signedPoint reversed time)
    (leafSamples : LeafSamples budget member (Box.Gaussian.Corners.lowerLeft_inside leaf)
      faces.corners.lowerLeft leafCoordinates sheet leafInput leafInside)
    (leafOutput : {value : GeometricApproximation // value = leafSamples.geometric})
    (edgeSamples : Entry.SignedSamples budget mesh bank entry entryMember edgeCoordinates reversed
      (if reversed then entry.matching.forward
        (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))
       else faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)) time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation leafOutput.val.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples).name := by
  let positiveSheet := faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)
  let incoming := if reversed then entry.matching.forward positiveSheet else positiveSheet
  have sourceSheet : entry.sourceSheet reversed incoming = positiveSheet :=
    Entry.sourceSheet_from_positive entry reversed positiveSheet
  have endpoints := faces.top_coordinates entry entry_eq
  have entryFirstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.upperRight_inside leaf
  have pointLeaf := faces.top_point_inside entry entry_eq reversed unit
  let source := faces.corners.lowerLeft
  let edgeSource := (mesh.vertices.cachedAt entry.first entry.firstMember).2
  let route := Move.ofFrames mesh.atLeastTwo source.frame edgeSource.frame source.separated (fun index => by
    rewrite [source.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.lowerLeft_inside leaf) entryFirstInside)
  exact samples_equivalent_after_entry_move budget mesh bank faces entry entryMember edgeCoordinates
    sheet reversed incoming time unit entryFirstInside pointLeaf route
    ((faces.top_route entry entry_eq sheet route).trans sourceSheet.symm)
    leafCoordinates leafInput leafInside leafPoint leafSamples leafOutput edgeSamples

/-- A saved lower-left leaf output agrees with its actual signed left-side query.

The original leaf sheet follows the retained corner moves to the positive
entry source. Reverse traversal uses that entry's saved forward endpoint
label. Both supplied inverse banks, sample families and geometric output
caches are retained; the sheet comparison is derived from the actual
face circuit and the original short-route laws.
-/
public def left_samples_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices)
    (entry_eq : entry = faces.leftEntry) (entryMember : entry ∈ bank.entries)
    (edgeCoordinates : Entry.Coordinates mesh entry) (sheet : Fin degree.value)
    (reversed : Bool) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (leafCoordinates : ScalarBudget.FibreAt.Coordinates
      (budget := budget.data) faces.corners.lowerLeft) (leafInput : GeometricApproximation)
    (leafInside : ∀ stage, leaf.Contains (leafInput.sample stage))
    (leafPoint : ∀ stage, leafInput.sample stage = entry.signedPoint reversed time)
    (leafSamples : LeafSamples budget member (Box.Gaussian.Corners.lowerLeft_inside leaf)
      faces.corners.lowerLeft leafCoordinates sheet leafInput leafInside)
    (leafOutput : {value : GeometricApproximation // value = leafSamples.geometric})
    (edgeSamples : Entry.SignedSamples budget mesh bank entry entryMember edgeCoordinates reversed
      (if reversed then entry.matching.forward (faces.corners.top.targetIndex
        (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)))
       else faces.corners.top.targetIndex
        (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))) time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation leafOutput.val.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := entryMember)
        (inside := Entry.orientedTime_inside reversed unit) edgeSamples).name := by
  let positiveSheet := faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))
  let incoming := if reversed then entry.matching.forward positiveSheet else positiveSheet
  have sourceSheet : entry.sourceSheet reversed incoming = positiveSheet :=
    Entry.sourceSheet_from_positive entry reversed positiveSheet
  have endpoints := faces.left_coordinates entry entry_eq
  have entryFirstInside : leaf.Contains entry.first :=
    endpoints.1.symm ▸ Box.Gaussian.Corners.upperLeft_inside leaf
  have pointLeaf := faces.left_point_inside entry entry_eq reversed unit
  let source := faces.corners.lowerLeft
  let edgeSource := (mesh.vertices.cachedAt entry.first entry.firstMember).2
  let route := Move.ofFrames mesh.atLeastTwo source.frame edgeSource.frame source.separated (fun index => by
    rewrite [source.bound index]
    exact budget.leaf_movement_small member (Box.Gaussian.Corners.lowerLeft_inside leaf) entryFirstInside)
  exact samples_equivalent_after_entry_move budget mesh bank faces entry entryMember edgeCoordinates
    sheet reversed incoming time unit entryFirstInside pointLeaf route
    ((faces.left_route entry entry_eq sheet route).trans sourceSheet.symm)
    leafCoordinates leafInput leafInside leafPoint leafSamples leafOutput edgeSamples

/-- The same saved quadrilateral's indexed vertices read its original four leaf corners. -/
private theorem point_coordinates (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (sheet : Fin degree.value) :
    vertices.coordinate (faces.quadrilateralAt sheet).first = Box.Gaussian.Corners.lowerLeft leaf ∧
      vertices.coordinate (faces.quadrilateralAt sheet).second = Box.Gaussian.Corners.lowerRight leaf ∧
      vertices.coordinate (faces.quadrilateralAt sheet).third = Box.Gaussian.Corners.upperRight leaf ∧
      vertices.coordinate (faces.quadrilateralAt sheet).fourth = Box.Gaussian.Corners.upperLeft leaf := by
  have original := vertices.quadrilateral_coordinates faces.corners sheet
  exact ⟨(congrArg (fun quad : IndexedQuadrilateral vertices.count => vertices.coordinate quad.first)
      (faces.quadrilateralAt_eq sheet)).trans original.1,
    (congrArg (fun quad : IndexedQuadrilateral vertices.count => vertices.coordinate quad.second)
      (faces.quadrilateralAt_eq sheet)).trans original.2.1,
    (congrArg (fun quad : IndexedQuadrilateral vertices.count => vertices.coordinate quad.third)
      (faces.quadrilateralAt_eq sheet)).trans original.2.2.1,
    (congrArg (fun quad : IndexedQuadrilateral vertices.count => vertices.coordinate quad.fourth)
      (faces.quadrilateralAt_eq sheet)).trans original.2.2.2⟩

/-- Read one saved triangle's actual three indexed vertices at two original rational simplex parameters.

The original half index chooses the original A-B-C or A-C-D triangle.
The numerical vertex bank is an actual argument, and all three coordinates
are read from those same saved bounded vertices.
-/
@[expose] public def point (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (sheet : Fin degree.value) (half : Fin 2)
    (outer inner : Fraction.Rational) : Gaussian.Basic.Canonical :=
  let triangle := (faces.quadrilateralAt sheet).face half
  Affine.Triangle.point (vertices.coordinate triangle.first) (vertices.coordinate triangle.second)
    (vertices.coordinate triangle.third) outer inner

/-- Changing the original sheet label preserves the exact base point of the same retained triangle half.

All lifted quadrilaterals read the same four original leaf corners from
the shared vertex bank. The actual indexed vertices and sheet labels stay
distinct; only their three scalar coordinate readings are transported.
-/
public theorem point_sheet_independent (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (first last : Fin degree.value) (half : Fin 2)
    (outer inner : Fraction.Rational) :
    point vertices faces first half outer inner = point vertices faces last half outer inner := by
  have firstRead := point_coordinates vertices faces first
  have lastRead := point_coordinates vertices faces last
  let a := faces.quadrilateralAt first
  let b := faces.quadrilateralAt last
  have firstEq := firstRead.1.trans lastRead.1.symm
  rcases Fin.Two.finTwo_cases half with rfl | rfl
  · change Affine.Triangle.point (vertices.coordinate a.first) (vertices.coordinate a.second)
      (vertices.coordinate a.third) outer inner =
      Affine.Triangle.point (vertices.coordinate b.first) (vertices.coordinate b.second)
        (vertices.coordinate b.third) outer inner
    exact (congrArg₂ (fun x y : Gaussian.Basic.Canonical =>
      Affine.Triangle.point x y (vertices.coordinate a.third) outer inner)
      firstEq (firstRead.2.1.trans lastRead.2.1.symm)).trans
      (congrArg (fun z : Gaussian.Basic.Canonical =>
        Affine.Triangle.point (vertices.coordinate b.first) (vertices.coordinate b.second) z outer inner)
        (firstRead.2.2.1.trans lastRead.2.2.1.symm))
  · change Affine.Triangle.point (vertices.coordinate a.first) (vertices.coordinate a.third)
      (vertices.coordinate a.fourth) outer inner =
      Affine.Triangle.point (vertices.coordinate b.first) (vertices.coordinate b.third)
        (vertices.coordinate b.fourth) outer inner
    exact (congrArg₂ (fun x y : Gaussian.Basic.Canonical =>
      Affine.Triangle.point x y (vertices.coordinate a.fourth) outer inner)
      firstEq (firstRead.2.2.1.trans lastRead.2.2.1.symm)).trans
      (congrArg (fun z : Gaussian.Basic.Canonical =>
        Affine.Triangle.point (vertices.coordinate b.first) (vertices.coordinate b.third) z outer inner)
        (firstRead.2.2.2.trans lastRead.2.2.2.symm))

/-- Every unit simplex reading of either original saved triangle stays in its same leaf. -/
public theorem point_inside (vertices : Vertices budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (sheet : Fin degree.value) (half : Fin 2)
    {outer inner : Fraction.Rational} (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    leaf.Contains (point vertices faces sheet half outer inner) := by
  have points := point_coordinates vertices faces sheet
  have firstInside : leaf.Contains (vertices.coordinate (faces.quadrilateralAt sheet).first) :=
    points.1.symm ▸ Box.Gaussian.Corners.lowerLeft_inside leaf
  have secondInside : leaf.Contains (vertices.coordinate (faces.quadrilateralAt sheet).second) :=
    points.2.1.symm ▸ Box.Gaussian.Corners.lowerRight_inside leaf
  have thirdInside : leaf.Contains (vertices.coordinate (faces.quadrilateralAt sheet).third) :=
    points.2.2.1.symm ▸ Box.Gaussian.Corners.upperRight_inside leaf
  have fourthInside : leaf.Contains (vertices.coordinate (faces.quadrilateralAt sheet).fourth) :=
    points.2.2.2.symm ▸ Box.Gaussian.Corners.upperLeft_inside leaf
  rcases Fin.Two.finTwo_cases half with rfl | rfl
  · exact Box.contains_line firstInside (Box.contains_line secondInside thirdInside innerUnit) outerUnit
  · exact Box.contains_line firstInside (Box.contains_line thirdInside fourthInside innerUnit) outerUnit

/-- The lower triangle's inner-zero clock follows the same retained signed bottom edge. -/
public theorem point_bottom (mesh : Mesh budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices) (entry_eq : entry = faces.bottomEntry)
    (sheet : Fin degree.value) (reversed : Bool) (time : Fraction.Rational) :
    point mesh.vertices faces sheet 0 (Entry.orientedTime reversed time) 0 = entry.signedPoint reversed time := by
  have points := point_coordinates mesh.vertices faces sheet
  have endpoints := faces.bottom_coordinates entry entry_eq
  let clock := Entry.orientedTime reversed time
  change Affine.Triangle.point (mesh.vertices.coordinate (faces.quadrilateralAt sheet).first)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).second)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).third) clock 0 =
      Affine.line entry.first (entry.last - entry.first) clock
  have first := congrArg (fun endpoint =>
      Affine.line (mesh.vertices.coordinate (faces.quadrilateralAt sheet).first)
        (endpoint - mesh.vertices.coordinate (faces.quadrilateralAt sheet).first) clock)
    (Affine.line_zero (mesh.vertices.coordinate (faces.quadrilateralAt sheet).second)
      (mesh.vertices.coordinate (faces.quadrilateralAt sheet).third -
        mesh.vertices.coordinate (faces.quadrilateralAt sheet).second))
  exact first.trans (congrArg₂ (fun source finish => Affine.line source (finish - source) clock)
    (points.1.trans endpoints.1.symm) (points.2.1.trans endpoints.2.symm))

/-- The lower triangle's outer-one clock follows the same retained signed right edge. -/
public theorem point_right (mesh : Mesh budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices) (entry_eq : entry = faces.rightEntry)
    (sheet : Fin degree.value) (reversed : Bool) (time : Fraction.Rational) :
    point mesh.vertices faces sheet 0 1 (Entry.orientedTime reversed time) = entry.signedPoint reversed time := by
  have points := point_coordinates mesh.vertices faces sheet
  have endpoints := faces.right_coordinates entry entry_eq
  let clock := Entry.orientedTime reversed time
  change Affine.Triangle.point (mesh.vertices.coordinate (faces.quadrilateralAt sheet).first)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).second)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).third) 1 clock =
      Affine.line entry.first (entry.last - entry.first) clock
  exact (Affine.Triangle.point_one _ _ _ clock).trans
    (congrArg₂ (fun source finish => Affine.line source (finish - source) clock)
      (points.2.1.trans endpoints.1.symm) (points.2.2.1.trans endpoints.2.symm))

/-- The upper triangle's outer-one clock follows the same retained signed top edge. -/
public theorem point_top (mesh : Mesh budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices) (entry_eq : entry = faces.topEntry)
    (sheet : Fin degree.value) (reversed : Bool) (time : Fraction.Rational) :
    point mesh.vertices faces sheet 1 1 (Entry.orientedTime reversed time) = entry.signedPoint reversed time := by
  have points := point_coordinates mesh.vertices faces sheet
  have endpoints := faces.top_coordinates entry entry_eq
  let clock := Entry.orientedTime reversed time
  change Affine.Triangle.point (mesh.vertices.coordinate (faces.quadrilateralAt sheet).first)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).third)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).fourth) 1 clock =
      Affine.line entry.first (entry.last - entry.first) clock
  exact (Affine.Triangle.point_one _ _ _ clock).trans
    (congrArg₂ (fun source finish => Affine.line source (finish - source) clock)
      (points.2.2.1.trans endpoints.1.symm) (points.2.2.2.trans endpoints.2.symm))

/-- The upper triangle's complemented last-side clock follows the same retained signed left edge. -/
public theorem point_left (mesh : Mesh budget) {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces mesh.vertices leaf member) (entry : Entry mesh.vertices) (entry_eq : entry = faces.leftEntry)
    (sheet : Fin degree.value) (reversed : Bool) (time : Fraction.Rational) :
    point mesh.vertices faces sheet 1 (1 - Entry.orientedTime reversed time) 1 = entry.signedPoint reversed time := by
  have points := point_coordinates mesh.vertices faces sheet
  have endpoints := faces.left_coordinates entry entry_eq
  let clock := Entry.orientedTime reversed time
  change Affine.Triangle.point (mesh.vertices.coordinate (faces.quadrilateralAt sheet).first)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).third)
    (mesh.vertices.coordinate (faces.quadrilateralAt sheet).fourth) (1 - clock) 1 =
      Affine.line entry.first (entry.last - entry.first) clock
  exact (Affine.Triangle.point_last _ _ _ (1 - clock)).trans
    ((Affine.Segment.line_reverse (mesh.vertices.coordinate (faces.quadrilateralAt sheet).fourth)
      (mesh.vertices.coordinate (faces.quadrilateralAt sheet).first) clock).trans
        (congrArg₂ (fun source finish => Affine.line source (finish - source) clock)
          (points.2.2.2.trans endpoints.1.symm) (points.1.trans endpoints.2.symm)))

/-- The complemented signed left-side clock remains in the original closed unit interval. -/
public theorem left_clock_inside (reversed : Bool) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ 1 - Entry.orientedTime reversed time ∧ 1 - Entry.orientedTime reversed time ≤ 1 :=
  Entry.orientedTime_inside true (Entry.orientedTime_inside reversed unit)

/-- The same saved whole-face displacement reads its actual polynomial difference at every stage. -/
public theorem point_displacement_sample (budget : Budget cell clearance degree) (vertices : Vertices budget)
    {leaf : Box} {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (sheet : Fin degree.value) (half : Fin 2)
    (outer inner : Fraction.Rational) (input : GeometricApproximation)
    (input_eq : input = GeometricApproximation.exact (point vertices faces sheet half outer inner))
    (delta : GeometricApproximation)
    (delta_eq : delta = budget.displacement (Box.Gaussian.Corners.lowerLeft leaf) input) (stage : Nat) :
    delta.sample stage = polynomial.eval (point vertices faces sheet half outer inner) -
      polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf) :=
  ((congrArg (fun value : GeometricApproximation => value.sample stage) delta_eq).trans
    (budget.displacement_sample (Box.Gaussian.Corners.lowerLeft leaf) input stage)).trans
      (congrArg (fun value => polynomial.eval value - polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf))
        ((congrArg (fun value : GeometricApproximation => value.sample stage) input_eq).trans
          (GeometricApproximation.exact_sample _ stage)))

/-- Every unit whole-face input pays the same saved leaf inverse bank's displacement allowance. -/
public theorem point_displacement_paid (budget : Budget cell clearance degree) (vertices : Vertices budget)
    {leaf : Box} {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) (coordinates : ScalarBudget.FibreAt.Coordinates
      (budget := budget.data) faces.corners.lowerLeft)
    (sheet : Fin degree.value) (half : Fin 2) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (input : GeometricApproximation)
    (input_eq : input = GeometricApproximation.exact (point vertices faces sheet half outer inner))
    (delta : GeometricApproximation)
    (delta_eq : delta = budget.displacement (Box.Gaussian.Corners.lowerLeft leaf) input) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (delta.sample stage) ≤ coordinates.radius ^ 2 := by
  have actual := point_displacement_sample budget vertices faces sheet half outer inner
    input input_eq delta delta_eq stage
  have paid := (budget.leaf_coordinate_movement_small member
    (point_inside vertices faces sheet half outerUnit innerUnit) (Box.Gaussian.Corners.lowerLeft_inside leaf)).le
  exact (congrArg Gaussian.Norm.Basic.normSq actual).trans_le
    (paid.trans_eq (congrArg (fun radius => radius ^ 2) coordinates.radius_eq).symm)

end Faces

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
