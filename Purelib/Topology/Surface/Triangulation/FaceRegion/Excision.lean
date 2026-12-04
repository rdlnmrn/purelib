module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Accounting
public import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Cyclic.Predecessor

/-! # Excision along one complete directed simple seam of a closed original mesh -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal

open Purelib.Data.Fin (Check existsDecidable)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes (Triangulation OrientedEdge)

variable {vertices faces firstVertices firstFaces lastVertices lastFaces extra : Nat}
  {owner : Triangulation vertices faces} {gluing : Gluing owner}
  {first : RegionProposal owner firstVertices firstFaces}
  {last : RegionProposal owner lastVertices lastFaces}
  {member : Fin faces → Prop}

/-- The same original paired cell and one of its two actual orientations. -/
public abbrev OrientedPair (owner : Triangulation vertices faces) := Fin owner.internalEdges.length × Bool

/-- The original directed edge of a retained original pair. -/
@[expose] public def pairEdge (owner : Triangulation vertices faces) (pair : OrientedPair owner) :
    OrientedEdge vertices :=
  (Slot.interior pair.1 pair.2 : Slot owner).edge

/-- A directed original pair crosses from the selected region to its exact complementary region. -/
@[expose] public def Crossing (checked : Incidence gluing) (member : Fin faces → Prop) (pair : OrientedPair owner) :
    Prop :=
  member (checked.corner (.interior pair.1 pair.2)).face ∧
    ¬ member (checked.corner (.interior pair.1 (!pair.2))).face

/-- Decide the two original incident face selections of one directed cell. -/
public instance (checked : Incidence gluing) (member : Fin faces → Prop) [DecidablePred member]
    (pair : OrientedPair owner) : Decidable (Crossing checked member pair) := by
  unfold Crossing
  infer_instance

variable {seam : Fin (extra + 1) → OrientedPair owner}

/-- Check the local orientation, following original corner, and uniqueness of each original starting vertex. -/
@[expose] public def SeamAt (checked : Incidence gluing) (member : Fin faces → Prop)
    (seam : Fin (extra + 1) → OrientedPair owner) (index : Fin (extra + 1)) : Prop :=
  Crossing checked member (seam index) ∧
    (pairEdge owner (seam index)).finish =
      (pairEdge owner (seam (cyclicSuccessor (Nat.zero_lt_succ extra) index))).start ∧
    ∀ lastIndex, (pairEdge owner (seam index)).start = (pairEdge owner (seam lastIndex)).start → index = lastIndex

/-- The original directional seam tests all use finite original coordinates. -/
public instance (checked : Incidence gluing) (member : Fin faces → Prop) [DecidablePred member]
    (seam : Fin (extra + 1) → OrientedPair owner) (index : Fin (extra + 1)) :
    Decidable (SeamAt checked member seam index) := by
  unfold SeamAt
  infer_instance

/-- Every actual crossing of an original paired cell occurs in the retained seam. -/
@[expose] public def CoversSeam (checked : Incidence gluing) (member : Fin faces → Prop)
    (seam : Fin (extra + 1) → OrientedPair owner) (index : Fin owner.internalEdges.length) : Prop :=
  ∀ side : Bool, Crossing checked member (index, side) →
    ∃ j, (seam j).1 = index ∧ (seam j).2 = side

/-- Decide exact coverage of both orientations of one original paired index. -/
public instance (checked : Incidence gluing) (member : Fin faces → Prop) [DecidablePred member]
    (seam : Fin (extra + 1) → OrientedPair owner) (index : Fin owner.internalEdges.length) :
    Decidable (CoversSeam checked member seam index) := by
  unfold CoversSeam
  letI (side : Bool) : Decidable (∃ j, (seam j).1 = index ∧ (seam j).2 = side) := existsDecidable (extra + 1) _
  infer_instance

/-- The two compact regions cover this original vertex and share it exactly at the directed seam. -/
@[expose] public def VertexAt (first : RegionProposal owner firstVertices firstFaces)
    (last : RegionProposal owner lastVertices lastFaces) (seam : Fin (extra + 1) → OrientedPair owner)
    (vertex : Fin vertices) : Prop :=
  (Named first.vertex vertex ∨ Named last.vertex vertex) ∧
    (Named (fun index => (pairEdge owner (seam index)).start) vertex ↔
      Named first.vertex vertex ∧ Named last.vertex vertex)

/-- Decide the actual original vertex partition and overlap test. -/
public instance (first : RegionProposal owner firstVertices firstFaces)
    (last : RegionProposal owner lastVertices lastFaces) (seam : Fin (extra + 1) → OrientedPair owner)
    (vertex : Fin vertices) : Decidable (VertexAt first last seam vertex) := by
  unfold VertexAt
  infer_instance

/-- Verify the label and direction of one compact boundary edge against one actual original pair. -/
@[expose] public def BoundaryAt {count : Nat} (labels : Fin count → Fin vertices)
    (localEdge : OrientedEdge count) (original : OrientedEdge vertices) : Prop :=
  labels localEdge.start = original.start ∧ labels localEdge.finish = original.finish

/-- Compare the two actual original directed endpoints. -/
public instance {count : Nat} (labels : Fin count → Fin vertices) (localEdge : OrientedEdge count)
    (original : OrientedEdge vertices) : Decidable (BoundaryAt labels localEdge original) := by
  unfold BoundaryAt
  infer_instance

/-- One compact boundary bank retains exactly the displayed original directed occurrences. -/
@[expose] public def ExactBoundary {count : Nat} (labels : Fin count → Fin vertices)
    (boundary : List (OrientedEdge count)) (directed : Fin (extra + 1) → OrientedEdge vertices) : Prop :=
  boundary.length = extra + 1 ∧
    (∀ localIndex, ∃ seamIndex, BoundaryAt labels (boundary.get localIndex) (directed seamIndex)) ∧
    (∀ seamIndex, ∃ localIndex, BoundaryAt labels (boundary.get localIndex) (directed seamIndex))

/-- Decide both exact directions of compact boundary occurrence coverage. -/
public instance {count : Nat} (labels : Fin count → Fin vertices) (boundary : List (OrientedEdge count))
    (directed : Fin (extra + 1) → OrientedEdge vertices) : Decidable (ExactBoundary labels boundary directed) := by
  unfold ExactBoundary
  letI (localIndex : Fin boundary.length) :
      Decidable (∃ seamIndex, BoundaryAt labels (boundary.get localIndex) (directed seamIndex)) :=
    existsDecidable (extra + 1) _
  letI (seamIndex : Fin (extra + 1)) :
      Decidable (∃ localIndex, BoundaryAt labels (boundary.get localIndex) (directed seamIndex)) :=
    existsDecidable boundary.length _
  infer_instance

set_option genInjectivity false in
/-- A closed original owner is the union of two actual regions along their one complete directed simple seam.

Both compact regions retain their exact original face and vertex labels.
The original incidence gives the preserved paired edge occurrences.
Its two local boundary views have opposite orientations, and the
two regional vertex banks overlap precisely on the distinct seam vertices.
-/
public structure Excision (checked : Incidence gluing)
    (left : first.Accepted member) (right : last.Accepted (fun face => ¬ member face))
    (seam : Fin (extra + 1) → OrientedPair owner) : Prop where
  /-- The original whole mesh is closed independently of the region. -/
  closed : owner.boundary.length = 0
  /-- Each retained original seam occurrence reads its exact directional incidence. -/
  directed : ∀ index, SeamAt checked member seam index
  /-- No actual crossing paired occurrence is omitted. -/
  complete : ∀ index, CoversSeam checked member seam index
  /-- Every actual original vertex has the checked union and intersection relation. -/
  vertices : ∀ index, VertexAt first last seam index
  /-- The selected original region reads the seam in the same direction. -/
  leftBoundary : ExactBoundary first.vertex left.triangulation.boundary (fun index => pairEdge owner (seam index))
  /-- The complementary original region reads the opposite occurrences. -/
  rightBoundary : ExactBoundary last.vertex right.triangulation.boundary
    (fun index => (pairEdge owner (seam index)).reverse)

set_option genInjectivity false in
/-- A finite excision check retains its exact failed original condition or the complete verified split. -/
public inductive ExcisionCheck (checked : Incidence gluing)
    (left : first.Accepted member) (right : last.Accepted (fun face => ¬ member face))
    (seam : Fin (extra + 1) → OrientedPair owner) where
  /-- The original whole has a nonempty boundary. -/
  | boundary (failure : owner.boundary.length ≠ 0)
  /-- The actual seam position fails direction, joining or unique starting vertex. -/
  | directed (index : Fin (extra + 1)) (failure : ¬ SeamAt checked member seam index)
  /-- An actual original paired cell has an unrepresented crossing. -/
  | omitted (index : Fin owner.internalEdges.length) (failure : ¬ CoversSeam checked member seam index)
  /-- The displayed original vertex has an invalid vertex union or interface classification. -/
  | vertex (index : Fin vertices) (failure : ¬ VertexAt first last seam index)
  /-- The selected compact region's directed boundary disagrees with the same original seam. -/
  | firstBoundary
      (failure : ¬ ExactBoundary first.vertex left.triangulation.boundary (fun index => pairEdge owner (seam index)))
  /-- The complementary compact region's opposite boundary disagrees with the same original seam. -/
  | lastBoundary (failure : ¬ ExactBoundary last.vertex right.triangulation.boundary
      (fun index => (pairEdge owner (seam index)).reverse))
  /-- The retained exact original region and seam accounting proves the split. -/
  | verified (saved : Excision checked left right seam)

/-- Check a directed seam and both actual compact region realizations in the original owner. -/
public def checkExcision [DecidablePred member] (checked : Incidence gluing)
    (left : first.Accepted member) (right : last.Accepted (fun face => ¬ member face))
    (seam : Fin (extra + 1) → OrientedPair owner) : ExcisionCheck checked left right seam := by
  if closed : owner.boundary.length = 0 then
    match Check.check (SeamAt checked member seam) with
    | .invalid index failure => exact .directed index failure
    | .valid directed =>
      match Check.check (CoversSeam checked member seam) with
      | .invalid index failure => exact .omitted index failure
      | .valid complete =>
        match Check.check (VertexAt first last seam) with
        | .invalid index failure => exact .vertex index failure
        | .valid vertices =>
          if leftFit : ExactBoundary first.vertex left.triangulation.boundary
              (fun index => pairEdge owner (seam index)) then
            if rightFit : ExactBoundary last.vertex right.triangulation.boundary
                (fun index => (pairEdge owner (seam index)).reverse) then
              exact .verified ⟨closed, directed, complete, vertices, leftFit, rightFit⟩
            else exact .lastBoundary rightFit
          else exact .firstBoundary leftFit
  else exact .boundary closed

/-- A checked excision derives the original whole Euler count from the two actual regional counts. -/
public theorem Excision.euler_eq [DecidablePred member] {checked : Incidence gluing}
    {left : first.Accepted member} {right : last.Accepted (fun face => ¬ member face)}
    (saved : Excision checked left right seam) :
    owner.eulerCharacteristic = left.triangulation.eulerCharacteristic + right.triangulation.eulerCharacteristic :=
  euler_add left right saved.closed (fun index => (pairEdge owner (seam index)).start)
    (fun a b eq => (saved.directed a).2.2 b eq)
    (fun vertex => (saved.vertices vertex).1) (fun vertex => (saved.vertices vertex).2)
    saved.leftBoundary.1 saved.rightBoundary.1

/-- Replacing a region preserves the whole Euler count when both checked sides preserve their own Euler counts.

Each whole mesh retains its actual directed simple seam and original
face partition. The seam can have different subdivisions in the two
owners. The theorem uses the two independently verified excisions and
the comparisons of their actual local and complementary owners.
-/
public theorem Excision.euler_eq_of_replacement [DecidablePred member]
    {checked : Incidence gluing}
    {left : first.Accepted member} {right : last.Accepted (fun face => ¬ member face)}
    {newVertices newFaces newFirstVertices newFirstFaces newLastVertices newLastFaces newExtra : Nat}
    {target : Triangulation newVertices newFaces} {newGluing : Gluing target}
    {newChecked : Incidence newGluing} {newMember : Fin newFaces → Prop} [DecidablePred newMember]
    {newFirst : RegionProposal target newFirstVertices newFirstFaces}
    {newLast : RegionProposal target newLastVertices newLastFaces}
    {newLeft : newFirst.Accepted newMember} {newRight : newLast.Accepted (fun face => ¬ newMember face)}
    {newSeam : Fin (newExtra + 1) → OrientedPair target}
    (source : Excision checked left right seam)
    (replacement : Excision newChecked newLeft newRight newSeam)
    (region : newLeft.triangulation.eulerCharacteristic = left.triangulation.eulerCharacteristic)
    (exterior : newRight.triangulation.eulerCharacteristic = right.triangulation.eulerCharacteristic) :
    target.eulerCharacteristic = owner.eulerCharacteristic :=
  replacement.euler_eq.trans ((congrArg₂ Int.add region exterior).trans source.euler_eq.symm)

end Purelib.Topology.Surface.Triangulation.RegionProposal
