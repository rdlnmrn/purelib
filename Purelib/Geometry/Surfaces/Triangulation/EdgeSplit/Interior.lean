module
import Purelib.Geometry.Surfaces.Triangulation.Face.Sector

public import Purelib.Geometry.Surfaces.Triangulation.Face.EdgeSplit
public import Purelib.Geometry.Surfaces.Triangulation.FaceBank
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Link
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Complete metric interior-edge subdivision

Both original incident face parents are retained before target entries are
produced. Their complementary interpolation requests produce the four actual
children. Untouched outcomes adopt their exact original caches through the
original bounded face readbacks.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.EdgeSplit

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
  (childFace childPosition cornerOfSlot_oldSlot cornerOfSlot_radialSlot cornerOfSlot_half
    edgeCorner edgeCorner_source edgeCorner_next edgeCorner_previous edgeCorner_unchanged
    faces_parent incidence incidence_corner incidence_oldInternal incidence_radial
    internal_count manifold ofEdge oldFace oldFace_not_child oldFace_originalFace oldFace_readback
    oldInternalIndex oldSlot originalFace originalFace_ne_first originalFace_ne_second originalFace_oldFace
    radialCorner radialIndex radialSlot halfCorner halfIndex originalInternal originalInternal_ne_selected
    oldInternal_originalInternal oldSlot_internal)
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceInputs : VectorData FaceData (faceCount + 1)}
  {sourceGluing : Surface.Triangulation.Gluing owner}

namespace Interior

/-- A segment request keeps its original selected-cell orientation and chart endpoint indices. -/
@[expose] def SegmentAt (inputs : VectorData FaceData (faceCount + 1)) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) : Type :=
  let corner := checked.corner (.interior selected parent)
  Point.SegmentPoint ((inputs corner.face).points corner.position)
    ((inputs corner.face).points (Corner.nextPosition corner.position))

/-- The interior split request uses the selected original cell's forward face chart. -/
@[expose] def Segment (inputs : VectorData FaceData (faceCount + 1)) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) : Type := SegmentAt inputs checked selected false

/-- Compute the opposite chart's interpolation once with the same selected cell's complementary positive fraction. -/
@[expose] def oppositeSegment (inputs : VectorData FaceData (faceCount + 1)) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (edge : Segment inputs checked selected) :
    SegmentAt inputs checked selected true :=
  let corner := checked.corner (.interior selected true)
  Point.SegmentPoint.ofFraction ((inputs corner.face).points corner.position)
    ((inputs corner.face).points (Corner.nextPosition corner.position)) (1 - edge.fraction)
      edge.complement_positive edge.complement_below_one

/-- The opposite chart request retains exactly the original complementary interpolation coefficient. -/
theorem oppositeSegment_fraction (inputs : VectorData FaceData (faceCount + 1))
    (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (edge : Segment inputs checked selected) :
    (oppositeSegment inputs checked selected edge).fraction = 1 - edge.fraction := rfl

/-- Each target chart reads its actual original parent and retained interpolation point or unchanged original input. -/
@[expose] def dataAt (original : VectorData FaceData (faceCount + 1)) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (firstPoint secondPoint : Point Rational)
    (index : Fin (faceCount + 3)) : FaceData :=
  if first : index.val < 2 then
    let corner := checked.corner (.interior selected false)
    (original corner.face).edgeChild corner.position firstPoint ⟨index.val, first⟩
  else if second : index.val < 4 then
    let corner := checked.corner (.interior selected true)
    (original corner.face).edgeChild corner.position secondPoint ⟨index.val - 2, by omega0⟩
  else original (originalFace checked selected index)

/-- Each actual child input keeps its same original chart, cyclic corner and retained chart interpolation point. -/
theorem dataAt_child (original : VectorData FaceData (faceCount + 1)) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (firstPoint secondPoint : Point Rational)
    (parent : Bool) (half : Fin 2) :
    dataAt original checked selected firstPoint secondPoint (childFace checked selected (childPosition parent half)) =
      (original (checked.corner (.interior selected parent)).face).edgeChild
        (checked.corner (.interior selected parent)).position (if parent then secondPoint else firstPoint) half := by
  cases parent
  · dsimp only [dataAt]
    rewrite [dite_eq_left (show (childFace checked selected (childPosition false half)).val < 2 from half.isLt)]
    rfl
  · have notFirst : ¬ (childFace checked selected (childPosition true half)).val < 2 := by
      change ¬ half.val + 2 < 2
      omega0
    have second : (childFace checked selected (childPosition true half)).val < 4 := by
      change half.val + 2 < 4
      omega0
    dsimp only [dataAt]
    rewrite [dite_eq_right notFirst, dite_eq_left second]
    have index : (⟨(childFace checked selected (childPosition true half)).val - 2, by omega0⟩ : Fin 2) = half := by
      apply Fin.ext
      change half.val + 2 - 2 = half.val
      omega0
    rewrite [index]
    rfl

/-- An untouched target input reads the same original chart at its unchanged bounded original parent. -/
theorem dataAt_oldFace (original : VectorData FaceData (faceCount + 1)) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (firstPoint secondPoint : Point Rational)
    (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    dataAt original checked selected firstPoint secondPoint (oldFace checked selected index) = original index := by
  have notChild := oldFace_not_child checked selected index notFirst notSecond
  have notFirstChild : ¬ (oldFace checked selected index).val < 2 := by omega0
  dsimp only [dataAt]
  rewrite [dite_eq_right notFirstChild, dite_eq_right notChild, originalFace_oldFace checked selected index]
  rfl

/-- Construct each target face by adopting both actual child banks or the same untouched original face caches. -/
@[expose] def faceAt (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length)
    (firstFace : Face owner (checked.corner (.interior selected false)).face
      (sourceInputs (checked.corner (.interior selected false)).face))
    (secondFace : Face owner (checked.corner (.interior selected true)).face
      (sourceInputs (checked.corner (.interior selected true)).face))
    (edge : Segment sourceInputs checked selected) (opposite : SegmentAt sourceInputs checked selected true)
    (firstChildren : Face.EdgeSplit firstFace (checked.corner (.interior selected false)).position edge)
    (secondChildren : Face.EdgeSplit secondFace (checked.corner (.interior selected true)).position opposite)
    (index : Fin (faceCount + 3)) : Face (ofEdge checked selected) index
      (dataAt sourceInputs checked selected edge.point opposite.point index) := by
  let target := ofEdge checked selected
  by_cases first : index.val < 2
  · let half : Fin 2 := ⟨index.val, first⟩
    have coordinate : childFace checked selected (childPosition false half) = index := Fin.ext rfl
    have parent : target.faces index = Surface.Triangulation.EdgeSplit.children
        (checked.corner (.interior selected false)) half := by
      rewrite [← coordinate]
      exact faces_parent checked selected false half
    have input : dataAt sourceInputs checked selected edge.point opposite.point index =
        (sourceInputs (checked.corner (.interior selected false)).face).edgeChild
          (checked.corner (.interior selected false)).position edge.point half := by
      dsimp only [dataAt]
      rewrite [dite_eq_left first]
      rfl
    exact Face.castData input.symm (firstChildren.face target index half parent)
  · by_cases second : index.val < 4
    · let half : Fin 2 := ⟨index.val - 2, by omega0⟩
      have coordinate : childFace checked selected (childPosition true half) = index := by
        apply Fin.ext
        change index.val - 2 + 2 = index.val
        omega0
      have parent : target.faces index = Surface.Triangulation.EdgeSplit.children
          (checked.corner (.interior selected true)) half := by
        rewrite [← coordinate]
        exact faces_parent checked selected true half
      have input : dataAt sourceInputs checked selected edge.point opposite.point index =
          (sourceInputs (checked.corner (.interior selected true)).face).edgeChild
            (checked.corner (.interior selected true)).position opposite.point half := by
        dsimp only [dataAt]
        rewrite [dite_eq_right first, dite_eq_left second]
        rfl
      exact Face.castData input.symm (secondChildren.face target index half parent)
    · let source := originalFace checked selected index
      have notFirst := originalFace_ne_first checked selected index second
      have notSecond := originalFace_ne_second checked selected index second
      have parent : target.faces index = (owner.faces source).map oldVertex := by
        have retained := oldFace_readback checked selected source notFirst notSecond
        rewrite [oldFace_originalFace checked selected index second] at retained
        exact retained
      have input : dataAt sourceInputs checked selected edge.point opposite.point index = sourceInputs source := by
        dsimp only [dataAt]
        rewrite [dite_eq_right first, dite_eq_right second]
        rfl
      exact Face.castData input.symm (Face.reindex target index oldVertex parent (original.get source))

/-- Every forward child outcome executes the same retained forward-parent quadrance bank. -/
theorem faceAt_first_quadrances (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length)
    (firstFace : Face owner (checked.corner (.interior selected false)).face
      (sourceInputs (checked.corner (.interior selected false)).face))
    (secondFace : Face owner (checked.corner (.interior selected true)).face
      (sourceInputs (checked.corner (.interior selected true)).face))
    (edge : Segment sourceInputs checked selected) (opposite : SegmentAt sourceInputs checked selected true)
    (firstChildren : Face.EdgeSplit firstFace (checked.corner (.interior selected false)).position edge)
    (secondChildren : Face.EdgeSplit secondFace (checked.corner (.interior selected true)).position opposite)
    (half : Fin 2) :
    (faceAt original checked selected firstFace secondFace edge opposite firstChildren secondChildren
      (childFace checked selected (childPosition false half))).quadrances = firstChildren.quadrances half := by
  dsimp only [faceAt]
  split
  · rewrite [Face.castData_quadrances]
    rfl
  · rename_i impossible
    exact False.elim (impossible half.isLt)

/-- Every opposite child outcome executes the same retained opposite-parent quadrance bank. -/
theorem faceAt_second_quadrances (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length)
    (firstFace : Face owner (checked.corner (.interior selected false)).face
      (sourceInputs (checked.corner (.interior selected false)).face))
    (secondFace : Face owner (checked.corner (.interior selected true)).face
      (sourceInputs (checked.corner (.interior selected true)).face))
    (edge : Segment sourceInputs checked selected) (opposite : SegmentAt sourceInputs checked selected true)
    (firstChildren : Face.EdgeSplit firstFace (checked.corner (.interior selected false)).position edge)
    (secondChildren : Face.EdgeSplit secondFace (checked.corner (.interior selected true)).position opposite)
    (half : Fin 2) :
    (faceAt original checked selected firstFace secondFace edge opposite firstChildren secondChildren
      (childFace checked selected (childPosition true half))).quadrances = secondChildren.quadrances half := by
  dsimp only [faceAt]
  split
  · rename_i impossible
    have bound := half.isLt
    change half.val + 2 < 2 at impossible
    exact False.elim (by omega0)
  · split
    · rewrite [Face.castData_quadrances]
      have coordinate : (⟨(childFace checked selected (childPosition true half)).val - 2,
          by have bound := half.isLt; change half.val + 2 - 2 < 2; omega0⟩ : Fin 2) = half := by
        apply Fin.ext
        change half.val + 2 - 2 = half.val
        omega0
      change secondChildren.quadrances _ = secondChildren.quadrances half
      rewrite [coordinate]
      rfl
    · rename_i impossible
      have bound := half.isLt
      change ¬ half.val + 2 < 4 at impossible
      exact False.elim (by omega0)

/-- An untouched target outcome consumes the exact original quadrance vector at its original bounded face index. -/
theorem faceAt_oldFace_quadrances (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length)
    (firstFace : Face owner (checked.corner (.interior selected false)).face
      (sourceInputs (checked.corner (.interior selected false)).face))
    (secondFace : Face owner (checked.corner (.interior selected true)).face
      (sourceInputs (checked.corner (.interior selected true)).face))
    (edge : Segment sourceInputs checked selected) (opposite : SegmentAt sourceInputs checked selected true)
    (firstChildren : Face.EdgeSplit firstFace (checked.corner (.interior selected false)).position edge)
    (secondChildren : Face.EdgeSplit secondFace (checked.corner (.interior selected true)).position opposite)
    (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    (faceAt original checked selected firstFace secondFace edge opposite firstChildren secondChildren
      (oldFace checked selected index)).quadrances = (original.get index).quadrances := by
  have notChild := oldFace_not_child checked selected index notFirst notSecond
  dsimp only [faceAt]
  split
  · rename_i first
    have high : (oldFace checked selected index).val < 4 := by omega0
    exact False.elim (notChild high)
  · rewrite [Face.castData_quadrances]
    rewrite (config := {transparency := .default}) [Face.reindex_quadrances, originalFace_oldFace]
    rfl

set_option genInjectivity false in
/-- One retained original incident face together with its lookup equation and local two-child split cache. -/
structure ParentSplit (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (side : Bool)
    (segment : SegmentAt sourceInputs checked selected side) where
  /-- The selected original face is retained outside target entry-producing functions. -/
  face : Face owner (checked.corner (.interior selected side)).face
    (sourceInputs (checked.corner (.interior selected side)).face)
  /-- The retained face is the same exact original face cache lookup. -/
  face_eq : face = original.get (checked.corner (.interior selected side)).face
  /-- The two local children retain their original edge-split caches. -/
  children : Face.EdgeSplit face (checked.corner (.interior selected side)).position segment

constructive_injectivity ParentSplit

end Interior

set_option genInjectivity false in
/-- A complete metric interior split retains both original parents and the actual four-child outcome bank.

The boundary EdgeSplit owns one selected original face and two children.
This interior move additionally retains the second original face, its
complementary chart request and child caches, and their enlarged outcome bank.
The local Face.EdgeSplit owners remain unchanged and are consumed directly.
-/
structure Interior (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (edge : Interior.Segment sourceInputs checked selected) where
  /-- The selected forward original face and its local two-child split cache. -/
  first : Interior.ParentSplit original checked selected false edge
  /-- The opposite chart interpolation is retained once at its original parent endpoints. -/
  opposite : Interior.SegmentAt sourceInputs checked selected true
  /-- Both original parents use complementary fractions of the same selected original cell. -/
  opposite_eq : opposite.fraction = 1 - edge.fraction
  /-- The selected opposite original face and its local two-child split cache. -/
  second : Interior.ParentSplit original checked selected true opposite
  /-- All actual target chart inputs are materialized once. -/
  inputs : VectorData FaceData (faceCount + 3)
  /-- Each target input keeps its exact original-parent chart route. -/
  input_eq : ∀ index, inputs index = Interior.dataAt sourceInputs checked selected edge.point opposite.point index
  /-- All actual successful target face outcomes remain retained once. -/
  bank : FaceBank (ofEdge checked selected) inputs
  /-- Every stored target outcome consumes its retained original parent or actual child cache. -/
  face_eq : ∀ index, bank.get index = Face.castData (input_eq index).symm
    (Interior.faceAt original checked selected first.face second.face edge opposite
      first.children second.children index)

constructive_injectivity Interior

namespace Interior

variable {original : FaceBank owner sourceInputs} {checked : Incidence sourceGluing}
  {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs checked selected}

/-- The selected forward original face is retained outside target entry-producing functions. -/
abbrev firstFace (value : Interior original checked selected edge) :
    Face owner (checked.corner (.interior selected false)).face
      (sourceInputs (checked.corner (.interior selected false)).face) :=
  value.first.face

/-- The retained forward face is the same exact original face cache lookup. -/
theorem firstFace_eq (value : Interior original checked selected edge) :
    value.firstFace = original.get (checked.corner (.interior selected false)).face :=
  value.first.face_eq

/-- The selected opposite original face is retained outside target entry-producing functions. -/
abbrev secondFace (value : Interior original checked selected edge) :
    Face owner (checked.corner (.interior selected true)).face
      (sourceInputs (checked.corner (.interior selected true)).face) :=
  value.second.face

/-- The retained opposite face is the same exact original face cache lookup. -/
theorem secondFace_eq (value : Interior original checked selected edge) :
    value.secondFace = original.get (checked.corner (.interior selected true)).face :=
  value.second.face_eq

/-- The two forward-parent children retain their original local caches. -/
abbrev firstChildren (value : Interior original checked selected edge) :
    Face.EdgeSplit value.firstFace (checked.corner (.interior selected false)).position edge :=
  value.first.children

/-- The two opposite-parent children retain their original local caches. -/
abbrev secondChildren (value : Interior original checked selected edge) :
    Face.EdgeSplit value.secondFace (checked.corner (.interior selected true)).position value.opposite :=
  value.second.children

/-- Materialize all four children and untouched outcomes from the same requested original interior cell. -/
@[expose] def ofSegment (original : FaceBank owner sourceInputs) (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (edge : Segment sourceInputs checked selected) :
    Interior original checked selected edge :=
  let firstFace := original.get (checked.corner (.interior selected false)).face
  let secondFace := original.get (checked.corner (.interior selected true)).face
  let opposite := oppositeSegment sourceInputs checked selected edge
  let firstChildren := Face.EdgeSplit.ofSegment firstFace (checked.corner (.interior selected false)).position edge
  let secondChildren := Face.EdgeSplit.ofSegment secondFace (checked.corner (.interior selected true)).position opposite
  let inputs := vectorOfFn (dataAt sourceInputs checked selected edge.point opposite.point)
  let input_eq := vectorOfFn_apply (dataAt sourceInputs checked selected edge.point opposite.point)
  let prepared := fun index => Face.castData (input_eq index).symm
    (faceAt original checked selected firstFace secondFace edge opposite firstChildren secondChildren index)
  let bank := FaceBank.ofFaces prepared
  ⟨⟨firstFace, rfl, firstChildren⟩, opposite, rfl, ⟨secondFace, rfl, secondChildren⟩,
    inputs, input_eq, bank, FaceBank.ofFaces_get prepared⟩

/-- Each target outcome executes its retained original or child quadrance vector. -/
theorem bank_quadrances (value : Interior original checked selected edge) (index : Fin (faceCount + 3)) :
    (value.bank.get index).quadrances =
      (faceAt original checked selected value.firstFace value.secondFace edge value.opposite
        value.firstChildren value.secondChildren index).quadrances :=
  (congrArg Face.quadrances (value.face_eq index)).trans (Face.castData_quadrances _ _)

/-- Every forward child outcome executes its exact retained local quadrance vector. -/
theorem bank_first_quadrances (value : Interior original checked selected edge) (half : Fin 2) :
    (value.bank.get (childFace checked selected (childPosition false half))).quadrances =
      value.firstChildren.quadrances half :=
  (value.bank_quadrances _).trans (faceAt_first_quadrances original checked selected _ _ _ _ _ _ half)

/-- Every opposite child outcome executes its exact retained local quadrance vector. -/
theorem bank_second_quadrances (value : Interior original checked selected edge) (half : Fin 2) :
    (value.bank.get (childFace checked selected (childPosition true half))).quadrances =
      value.secondChildren.quadrances half :=
  (value.bank_quadrances _).trans (faceAt_second_quadrances original checked selected _ _ _ _ _ _ half)

/-- Every untouched target outcome executes the same original quadrance bank at its original bounded parent index. -/
theorem bank_oldFace_quadrances (value : Interior original checked selected edge) (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    (value.bank.get (oldFace checked selected index)).quadrances = (original.get index).quadrances :=
  (value.bank_quadrances _).trans
    (faceAt_oldFace_quadrances original checked selected _ _ _ _ _ _ index notFirst notSecond)

/-- Both orientations of a radial cell execute the same exact retained value at their same original parent. -/
theorem edgeQuadrance_radialCorner (value : Interior original checked selected edge) (parent reversed : Bool) :
    Realization.edgeQuadrance value.bank (radialCorner checked selected parent reversed) =
      if parent then value.secondChildren.radialQuadrance else value.firstChildren.radialQuadrance := by
  cases parent <;> cases reversed
  · change (value.bank.get (childFace checked selected (childPosition false 0))).quadrances 1 = _
    rewrite [value.bank_first_quadrances]
    rfl
  · change (value.bank.get (childFace checked selected (childPosition false 1))).quadrances 2 = _
    rewrite [value.bank_first_quadrances]
    rfl
  · change (value.bank.get (childFace checked selected (childPosition true 0))).quadrances 1 = _
    rewrite [value.bank_second_quadrances]
    rfl
  · change (value.bank.get (childFace checked selected (childPosition true 1))).quadrances 2 = _
    rewrite [value.bank_second_quadrances]
    rfl

/-- Every actual selected half-cell orientation consumes its retained original parent's half quadrance. -/
theorem edgeQuadrance_halfCorner (value : Interior original checked selected edge) (half : Fin 2) (reversed : Bool) :
    Realization.edgeQuadrance value.bank (halfCorner checked selected half reversed) =
      if reversed then value.secondChildren.halfQuadrances (if half.val = 0 then 1 else 0)
      else value.firstChildren.halfQuadrances half := by
  cases reversed
  · change (value.bank.get (childFace checked selected (childPosition false half))).quadrances 0 = _
    rewrite [value.bank_first_quadrances]
    rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with zero | one
    · cases zero; rfl
    · cases one; rfl
  · rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with zero | one
    · cases zero
      change (value.bank.get (childFace checked selected (childPosition true 1))).quadrances 0 = _
      rewrite [value.bank_second_quadrances]
      rfl
    · cases one
      change (value.bank.get (childFace checked selected (childPosition true 0))).quadrances 0 = _
      rewrite [value.bank_second_quadrances]
      rfl

/-- An unsplit outgoing occurrence of a selected original parent consumes the same exact original quadrance. -/
private theorem edgeQuadrance_in_parent (value : Interior original checked selected edge) (parent : Bool)
    (corner : Corner owner) (sameFace : corner.face = (checked.corner (.interior selected parent)).face)
    (different : corner ≠ checked.corner (.interior selected parent)) :
    Realization.edgeQuadrance value.bank (edgeCorner checked selected corner) =
      Realization.edgeQuadrance original corner := by
  cases parent
  · let source := checked.corner (.interior selected false)
    rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
    · exact False.elim (different (Corner.ext sameFace atSource))
    · have same : corner = source.next := Corner.ext sameFace atNext
      rewrite [same, edgeCorner_next]
      change (value.bank.get (childFace checked selected (childPosition false 1))).quadrances 1 = _
      rewrite [value.bank_first_quadrances]
      change value.firstFace.quadrances (Corner.nextPosition source.position) =
        (original.get source.face).quadrances (Corner.nextPosition source.position)
      rewrite [value.firstFace_eq]
      rfl
    · have same : corner = source.previous := Corner.ext sameFace atPrevious
      rewrite [same, edgeCorner_previous]
      change (value.bank.get (childFace checked selected (childPosition false 0))).quadrances 2 = _
      rewrite [value.bank_first_quadrances]
      change value.firstFace.quadrances (Corner.previousPosition source.position) =
        (original.get source.face).quadrances (Corner.previousPosition source.position)
      rewrite [value.firstFace_eq]
      rfl
  · let source := checked.corner (.interior selected true)
    rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
    · exact False.elim (different (Corner.ext sameFace atSource))
    · have same : corner = source.next := Corner.ext sameFace atNext
      rewrite [same, edgeCorner_next]
      change (value.bank.get (childFace checked selected (childPosition true 1))).quadrances 1 = _
      rewrite [value.bank_second_quadrances]
      change value.secondFace.quadrances (Corner.nextPosition source.position) =
        (original.get source.face).quadrances (Corner.nextPosition source.position)
      rewrite [value.secondFace_eq]
      rfl
    · have same : corner = source.previous := Corner.ext sameFace atPrevious
      rewrite [same, edgeCorner_previous]
      change (value.bank.get (childFace checked selected (childPosition true 0))).quadrances 2 = _
      rewrite [value.bank_second_quadrances]
      change value.secondFace.quadrances (Corner.previousPosition source.position) =
        (original.get source.face).quadrances (Corner.previousPosition source.position)
      rewrite [value.secondFace_eq]
      rfl

/-- Every unsplit original outgoing occurrence executes its same cached quadrance through its actual target corner. -/
theorem edgeQuadrance_edgeCorner (value : Interior original checked selected edge) (corner : Corner owner)
    (different : ∀ parent, corner ≠ checked.corner (.interior selected parent)) :
    Realization.edgeQuadrance value.bank (edgeCorner checked selected corner) =
      Realization.edgeQuadrance original corner := by
  by_cases first : corner.face = (checked.corner (.interior selected false)).face
  · exact edgeQuadrance_in_parent value false corner first (different false)
  · by_cases second : corner.face = (checked.corner (.interior selected true)).face
    · exact edgeQuadrance_in_parent value true corner second (different true)
    · rewrite [edgeCorner_unchanged checked selected corner first second]
      change (value.bank.get (oldFace checked selected corner.face)).quadrances corner.position =
        (original.get corner.face).quadrances corner.position
      rewrite [value.bank_oldFace_quadrances corner.face first second]
      rfl

variable {sourceOrders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {sourceSurface : Surface.Triangulation.Manifold sourceGluing sourceOrders}

/-- Both retained original faces read the same cached quadrance of their same selected original cell. -/
theorem source_quadrances_match (source : Realization sourceSurface sourceInputs)
    {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge) :
    value.firstFace.quadrances (sourceSurface.incidence.corner (.interior selected false)).position =
      value.secondFace.quadrances (sourceSurface.incidence.corner (.interior selected true)).position := by
  rewrite [value.firstFace_eq, value.secondFace_eq]
  exact source.matched selected

/-- Both half-cell banks match by complementary fractions of the same original cached cell quadrance. -/
theorem halfQuadrances_match (source : Realization sourceSurface sourceInputs)
    {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge) (half : Fin 2) :
    value.firstChildren.halfQuadrances half =
      value.secondChildren.halfQuadrances (if half.val = 0 then 1 else 0) := by
  have fraction : (1 : Rational) - (1 - edge.fraction) = edge.fraction := by ring1
  have matched := value.source_quadrances_match source
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with zero | one
  · cases zero
    change value.firstChildren.halfQuadrances 0 = value.secondChildren.halfQuadrances 1
    rewrite [value.firstChildren.half_eq 0, value.secondChildren.half_eq 1]
    change edge.fraction ^ 2 * _ = (1 - value.opposite.fraction) ^ 2 * _
    rewrite [value.opposite_eq, fraction, matched]
    rfl
  · cases one
    change value.firstChildren.halfQuadrances 1 = value.secondChildren.halfQuadrances 0
    rewrite [value.firstChildren.half_eq 1, value.secondChildren.half_eq 0]
    change (1 - edge.fraction) ^ 2 * _ = value.opposite.fraction ^ 2 * _
    rewrite [value.opposite_eq, matched]
    rfl

/-- Every actual enlarged interior cell has its metric match from retained original, radial or half-cell caches. -/
theorem matched (source : Realization sourceSurface sourceInputs)
    {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge)
    (index : Fin (ofEdge sourceSurface.incidence selected).internalEdges.length) :
    Realization.MatchedEdge (manifold sourceSurface selected) value.bank index := by
  by_cases half : index.val < 2
  · let portion : Fin 2 := ⟨index.val, half⟩
    have same : halfIndex sourceSurface.incidence selected portion = index := Fin.ext rfl
    have corners (reversed : Bool) :
        (manifold sourceSurface selected).incidence.corner (.interior index reversed) =
          halfCorner sourceSurface.incidence selected portion reversed := by
      rewrite [← same]
      change (incidence sourceSurface.incidence selected).corner
        (.interior (halfIndex sourceSurface.incidence selected portion) reversed) = _
      rewrite [incidence_corner, cornerOfSlot_half]
      rfl
    unfold Realization.MatchedEdge
    rewrite [corners false, corners true, value.edgeQuadrance_halfCorner, value.edgeQuadrance_halfCorner]
    exact value.halfQuadrances_match source portion
  · by_cases two : index.val = 2
    · have same : radialIndex sourceSurface.incidence selected false = index := Fin.ext two.symm
      have corners (reversed : Bool) :
          (manifold sourceSurface selected).incidence.corner (.interior index reversed) =
            radialCorner sourceSurface.incidence selected false reversed := by
        rewrite [← same]
        change (incidence sourceSurface.incidence selected).corner
          (radialSlot sourceSurface.incidence selected false reversed) = _
        rewrite [incidence_corner, cornerOfSlot_radialSlot]
        rfl
      unfold Realization.MatchedEdge
      rewrite [corners false, corners true, value.edgeQuadrance_radialCorner, value.edgeQuadrance_radialCorner]
      rfl
    · by_cases three : index.val = 3
      · have same : radialIndex sourceSurface.incidence selected true = index := Fin.ext three.symm
        have corners (reversed : Bool) :
            (manifold sourceSurface selected).incidence.corner (.interior index reversed) =
              radialCorner sourceSurface.incidence selected true reversed := by
          rewrite [← same]
          change (incidence sourceSurface.incidence selected).corner
            (radialSlot sourceSurface.incidence selected true reversed) = _
          rewrite [incidence_corner, cornerOfSlot_radialSlot]
          rfl
        unfold Realization.MatchedEdge
        rewrite [corners false, corners true, value.edgeQuadrance_radialCorner, value.edgeQuadrance_radialCorner]
        rfl
      · have unchanged : 4 ≤ index.val := by omega0
        let originalIndex := originalInternal sourceSurface.incidence selected index unchanged
        have different := originalInternal_ne_selected sourceSurface.incidence selected index unchanged
        have same := oldInternal_originalInternal sourceSurface.incidence selected index unchanged
        have corners (reversed : Bool) :
            (manifold sourceSurface selected).incidence.corner (.interior index reversed) =
              edgeCorner sourceSurface.incidence selected
                (sourceSurface.incidence.corner (.interior originalIndex reversed)) := by
          rewrite [← same]
          change (incidence sourceSurface.incidence selected).corner
            (.interior (oldInternalIndex sourceSurface.incidence selected originalIndex different) reversed) = _
          rewrite [← oldSlot_internal sourceSurface.incidence selected originalIndex different reversed,
            incidence_corner, cornerOfSlot_oldSlot]
          rfl
        have notSelected (reversed parent : Bool) : sourceSurface.incidence.corner (.interior originalIndex reversed) ≠
            sourceSurface.incidence.corner (.interior selected parent) := by
          intro equal
          have slots := congrArg sourceSurface.incidence.slot equal
          rewrite [sourceSurface.incidence.slot_corner, sourceSurface.incidence.slot_corner] at slots
          exact different (Surface.Triangulation.Slot.interior.inj slots).1
        unfold Realization.MatchedEdge
        rewrite [corners false, corners true, value.edgeQuadrance_edgeCorner _ (notSelected false),
          value.edgeQuadrance_edgeCorner _ (notSelected true)]
        exact source.matched originalIndex

/-- Adopt the actual enlarged metric bank and all derived original/new cell matches as a complete realization. -/
@[expose] def realization (source : Realization sourceSurface sourceInputs)
    {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge) :
    Realization (manifold sourceSurface selected) value.inputs :=
  Realization.ofBank value.bank (value.matched source)

/-- The complete interior realization executes the same retained target outcome bank. -/
theorem realization_bank (source : Realization sourceSurface sourceInputs)
    {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge) :
    (value.realization source).bank = value.bank := rfl

/-- Every forward child half vector scales its same retained original axis by the original interpolation factor. -/
theorem bank_first_halfVector (value : Interior original checked selected edge) (half : Fin 2) :
    (value.bank.get (childFace checked selected (childPosition false half))).triangle.edgeVectorAt 0 =
      ⟨(if half.val = 0 then edge.fraction else 1 - edge.fraction) *
          (value.firstFace.triangle.edgeVectorAt (checked.corner (.interior selected false)).position).x,
        (if half.val = 0 then edge.fraction else 1 - edge.fraction) *
          (value.firstFace.triangle.edgeVectorAt (checked.corner (.interior selected false)).position).y⟩ := by
  let target := ofEdge checked selected
  let index := childFace checked selected (childPosition false half)
  let child := value.firstChildren.face target index half (faces_parent checked selected false half)
  have coordinates : (value.bank.get index).triangle.edgeVectorAt 0 = child.triangle.edgeVectorAt 0 := by
    rewrite [(value.bank.get index).edgeVector_readback, child.edgeVector_readback, value.input_eq,
      dataAt_child]
    rfl
  exact coordinates.trans (value.firstChildren.triangle_halfVector half)

/-- Every opposite child half vector reads its same retained original axis scaled by its complementary chart factor. -/
theorem bank_second_halfVector (value : Interior original checked selected edge) (half : Fin 2) :
    (value.bank.get (childFace checked selected (childPosition true half))).triangle.edgeVectorAt 0 =
      ⟨(if half.val = 0 then value.opposite.fraction else 1 - value.opposite.fraction) *
          (value.secondFace.triangle.edgeVectorAt (checked.corner (.interior selected true)).position).x,
        (if half.val = 0 then value.opposite.fraction else 1 - value.opposite.fraction) *
          (value.secondFace.triangle.edgeVectorAt (checked.corner (.interior selected true)).position).y⟩ := by
  let target := ofEdge checked selected
  let index := childFace checked selected (childPosition true half)
  let child := value.secondChildren.face target index half (faces_parent checked selected true half)
  have coordinates : (value.bank.get index).triangle.edgeVectorAt 0 = child.triangle.edgeVectorAt 0 := by
    rewrite [(value.bank.get index).edgeVector_readback, child.edgeVector_readback, value.input_eq,
      dataAt_child]
    rfl
  exact coordinates.trans (value.secondChildren.triangle_halfVector half)

/-- Each selected half coefficient is read directly from one of the two retained complementary chart requests. -/
@[expose] def halfFactor (value : Interior original checked selected edge) (half : Fin 2) : Rational :=
  if half.val = 0 then edge.fraction else value.opposite.fraction

/-- The retained half coefficient is its original fraction or exact complementary fraction. -/
theorem halfFactor_readback (value : Interior original checked selected edge) (half : Fin 2) :
    value.halfFactor half = if half.val = 0 then edge.fraction else 1 - edge.fraction := by
  dsimp only [halfFactor]
  rewrite [value.opposite_eq]
  rfl

/-- Both retained half coefficients are strictly positive. -/
theorem halfFactor_positive (value : Interior original checked selected edge) (half : Fin 2) :
    0 < value.halfFactor half := by
  dsimp only [halfFactor]
  split
  · exact edge.positive
  · exact value.opposite.positive

/-- Both half-cell orientations scale their own original cached axes by the same retained positive coefficient. -/
theorem edgeVector_halfCorner (value : Interior original checked selected edge) (half : Fin 2) (reversed : Bool) :
    let corner := halfCorner checked selected half reversed
    let source := checked.corner (.interior selected reversed)
    (value.bank.get corner.face).triangle.edgeVectorAt corner.position =
      ⟨value.halfFactor half * ((original.get source.face).triangle.edgeVectorAt source.position).x,
        value.halfFactor half * ((original.get source.face).triangle.edgeVectorAt source.position).y⟩ := by
  dsimp only
  cases reversed
  · change (value.bank.get (childFace checked selected (childPosition false half))).triangle.edgeVectorAt 0 = _
    rewrite [value.bank_first_halfVector, value.firstFace_eq, value.halfFactor_readback]
    rfl
  · have complement : (1 : Rational) - (1 - edge.fraction) = edge.fraction := by ring1
    rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with zero | one
    · cases zero
      change (value.bank.get (childFace checked selected (childPosition true 1))).triangle.edgeVectorAt 0 = _
      rewrite [value.bank_second_halfVector, value.secondFace_eq, value.halfFactor_readback]
      change ⟨(1 - value.opposite.fraction) * _, (1 - value.opposite.fraction) * _⟩ =
        (⟨edge.fraction * _, edge.fraction * _⟩ : Point Rational)
      rewrite [value.opposite_eq, complement]
      rfl
    · cases one
      change (value.bank.get (childFace checked selected (childPosition true 0))).triangle.edgeVectorAt 0 = _
      rewrite [value.bank_second_halfVector, value.secondFace_eq, value.halfFactor_readback]
      change ⟨value.opposite.fraction * _, value.opposite.fraction * _⟩ =
        (⟨(1 - edge.fraction) * _, (1 - edge.fraction) * _⟩ : Point Rational)
      rewrite [value.opposite_eq]
      rfl

/-- Each actual half-corner input retains the same original parent form at its selected cell orientation. -/
theorem form_halfCorner (value : Interior original checked selected edge) (half : Fin 2) (reversed : Bool) :
    (value.inputs (halfCorner checked selected half reversed).face).form =
      (sourceInputs (checked.corner (.interior selected reversed)).face).form := by
  cases reversed
  · change (value.inputs (childFace checked selected (childPosition false half))).form = _
    rewrite [value.input_eq, dataAt_child]
    rfl
  · change (value.inputs (childFace checked selected (childPosition true (if half.val = 0 then 1 else 0)))).form = _
    rewrite [value.input_eq, dataAt_child]
    rfl

/-- Each retained half quadrance scales its own original cell quadrance by the squared shared factor. -/
theorem edgeQuadrance_halfCorner_factor (value : Interior original checked selected edge)
    (half : Fin 2) (reversed : Bool) :
    Realization.edgeQuadrance value.bank (halfCorner checked selected half reversed) =
      value.halfFactor half ^ 2 *
        Realization.edgeQuadrance original (checked.corner (.interior selected reversed)) := by
  rewrite [value.edgeQuadrance_halfCorner]
  cases reversed
  · change value.firstChildren.halfQuadrances half = _
    rewrite [value.firstChildren.half_eq, value.firstFace_eq, value.halfFactor_readback]
    rfl
  · have complement : (1 : Rational) - (1 - edge.fraction) = edge.fraction := by ring1
    rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with zero | one
    · cases zero
      change value.secondChildren.halfQuadrances 1 = _
      rewrite [value.secondChildren.half_eq 1, value.secondFace_eq, value.halfFactor_readback]
      change (1 - value.opposite.fraction) ^ 2 * _ = edge.fraction ^ 2 * _
      rewrite [value.opposite_eq, complement]
      rfl
    · cases one
      change value.secondChildren.halfQuadrances 0 = _
      rewrite [value.secondChildren.half_eq 0, value.secondFace_eq, value.halfFactor_readback]
      change value.opposite.fraction ^ 2 * _ = (1 - edge.fraction) ^ 2 * _
      rewrite [value.opposite_eq]
      rfl

/-- Each outgoing occurrence in a selected original parent retains that same original chart form. -/
private theorem form_in_parent (value : Interior original checked selected edge) (parent : Bool)
    (corner : Corner owner) (sameFace : corner.face = (checked.corner (.interior selected parent)).face) :
    (value.inputs (edgeCorner checked selected corner).face).form = (sourceInputs corner.face).form := by
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
  · have same : corner = source := Corner.ext sameFace atSource
    rewrite [same, edgeCorner_source, value.input_eq, dataAt_child]
    rfl
  · have same : corner = source.next := Corner.ext sameFace atNext
    rewrite [same, edgeCorner_next, value.input_eq, dataAt_child]
    rfl
  · have same : corner = source.previous := Corner.ext sameFace atPrevious
    rewrite [same, edgeCorner_previous, value.input_eq, dataAt_child]
    rfl

/-- Every actual original outgoing occurrence retains its same original chart form. -/
theorem form_edgeCorner (value : Interior original checked selected edge) (corner : Corner owner) :
    (value.inputs (edgeCorner checked selected corner).face).form = (sourceInputs corner.face).form := by
  by_cases first : corner.face = (checked.corner (.interior selected false)).face
  · exact form_in_parent value false corner first
  · by_cases second : corner.face = (checked.corner (.interior selected true)).face
    · exact form_in_parent value true corner second
    · rewrite [edgeCorner_unchanged checked selected corner first second]
      change (value.inputs (oldFace checked selected corner.face)).form = _
      rewrite [value.input_eq, dataAt_oldFace sourceInputs checked selected edge.point value.opposite.point
        corner.face first second]
      rfl

/-- Each unsplit outgoing occurrence in a selected parent executes its same original cached axis. -/
private theorem edgeVector_in_parent (value : Interior original checked selected edge) (parent : Bool)
    (corner : Corner owner) (sameFace : corner.face = (checked.corner (.interior selected parent)).face)
    (different : corner ≠ checked.corner (.interior selected parent)) :
    let target := edgeCorner checked selected corner
    (value.bank.get target.face).triangle.edgeVectorAt target.position =
      (original.get corner.face).triangle.edgeVectorAt corner.position := by
  dsimp only
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position corner.position with atSource | atNext | atPrevious
  · exact False.elim (different (Corner.ext sameFace atSource))
  · have same : corner = source.next := Corner.ext sameFace atNext
    rewrite [same, edgeCorner_next, Face.edgeVector_readback, Face.edgeVector_readback]
    change displacement ((value.inputs (childFace checked selected (childPosition parent 1))).points 1)
        ((value.inputs (childFace checked selected (childPosition parent 1))).points 2) =
      displacement ((sourceInputs source.face).points (Corner.nextPosition source.position))
        ((sourceInputs source.face).points (Corner.nextPosition (Corner.nextPosition source.position)))
    rewrite [value.input_eq, dataAt_child, Corner.next_next_position]
    rfl
  · have same : corner = source.previous := Corner.ext sameFace atPrevious
    rewrite [same, edgeCorner_previous, Face.edgeVector_readback, Face.edgeVector_readback]
    change displacement ((value.inputs (childFace checked selected (childPosition parent 0))).points 2)
        ((value.inputs (childFace checked selected (childPosition parent 0))).points 0) =
      displacement ((sourceInputs source.face).points (Corner.previousPosition source.position))
        ((sourceInputs source.face).points (Corner.nextPosition (Corner.previousPosition source.position)))
    rewrite [value.input_eq, dataAt_child, Corner.next_previous_position]
    rfl

/-- Every actual unsplit original outgoing occurrence executes its same original cached axis. -/
theorem edgeVector_edgeCorner (value : Interior original checked selected edge) (corner : Corner owner)
    (different : ∀ parent, corner ≠ checked.corner (.interior selected parent)) :
    let target := edgeCorner checked selected corner
    (value.bank.get target.face).triangle.edgeVectorAt target.position =
      (original.get corner.face).triangle.edgeVectorAt corner.position := by
  dsimp only
  by_cases first : corner.face = (checked.corner (.interior selected false)).face
  · exact edgeVector_in_parent value false corner first (different false)
  · by_cases second : corner.face = (checked.corner (.interior selected true)).face
    · exact edgeVector_in_parent value true corner second (different true)
    · rewrite [edgeCorner_unchanged checked selected corner first second]
      change (value.bank.get (oldFace checked selected corner.face)).triangle.edgeVectorAt corner.position = _
      rewrite [Face.edgeVector_readback, Face.edgeVector_readback, value.input_eq,
        dataAt_oldFace sourceInputs checked selected edge.point value.opposite.point corner.face first second]
      rfl

/-- Each actual retained old cell reads the same original chart form through its unchanged bounded corner parent. -/
theorem form_oldInternal (source : Realization sourceSurface sourceInputs) {selected : Fin owner.internalEdges.length}
    {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge)
    (index : Fin owner.internalEdges.length) (different : index ≠ selected) (reversed : Bool) :
    let target := (manifold sourceSurface selected).incidence.corner
      (.interior (oldInternalIndex sourceSurface.incidence selected index different) reversed)
    let parent := sourceSurface.incidence.corner (.interior index reversed)
    (value.inputs target.face).form = (sourceInputs parent.face).form := by
  dsimp only
  change (value.inputs ((incidence sourceSurface.incidence selected).corner
    (.interior (oldInternalIndex sourceSurface.incidence selected index different) reversed)).face).form = _
  rewrite [incidence_oldInternal sourceSurface.incidence selected index different reversed]
  exact value.form_edgeCorner _

/-- Each actual retained old cell executes the same original cached axis through its unchanged bounded corner parent. -/
theorem edgeVector_oldInternal (source : Realization sourceSurface sourceInputs) {selected : Fin
  owner.internalEdges.length}
    {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge)
    (index : Fin owner.internalEdges.length) (different : index ≠ selected) (reversed : Bool) :
    let target := (manifold sourceSurface selected).incidence.corner
      (.interior (oldInternalIndex sourceSurface.incidence selected index different) reversed)
    let parent := sourceSurface.incidence.corner (.interior index reversed)
    (value.bank.get target.face).triangle.edgeVectorAt target.position =
      (source.face parent.face).triangle.edgeVectorAt parent.position := by
  dsimp only
  have target := incidence_oldInternal sourceSurface.incidence selected index different reversed
  change (value.bank.get ((incidence sourceSurface.incidence selected).corner
      (.interior (oldInternalIndex sourceSurface.incidence selected index different)
        reversed)).face).triangle.edgeVectorAt
    ((incidence sourceSurface.incidence selected).corner
      (.interior (oldInternalIndex sourceSurface.incidence selected index different) reversed)).position = _
  rewrite [target]
  have notSelected (parent : Bool) : sourceSurface.incidence.corner (.interior index reversed) ≠
      sourceSurface.incidence.corner (.interior selected parent) := by
    intro same
    have slots := congrArg sourceSurface.incidence.slot same
    rewrite [sourceSurface.incidence.slot_corner, sourceSurface.incidence.slot_corner] at slots
    exact different (Surface.Triangulation.Slot.interior.inj slots).1
  exact value.edgeVector_edgeCorner _ notSelected

/-- Both actual radial occurrences retain the same unchanged original parent chart form. -/
theorem form_radialCorner (value : Interior original checked selected edge) (parent : Bool) (reversed : Bool) :
    (value.inputs (radialCorner checked selected parent reversed).face).form = (sourceInputs
      (checked.corner (.interior selected parent)).face).form := by
  cases reversed
  · change (value.inputs (childFace checked selected (childPosition parent 0))).form = _
    rewrite [value.input_eq, dataAt_child]
    rfl
  · change (value.inputs (childFace checked selected (childPosition parent 1))).form = _
    rewrite [value.input_eq, dataAt_child]
    rfl

/-- The actual forward radial cached axis is the opposite of its same parent's actual backward cached axis. -/
theorem edgeVector_radialOpposite (value : Interior original checked selected edge) (parent : Bool) :
    let first := radialCorner checked selected parent false
    let last := radialCorner checked selected parent true
    (value.bank.get first.face).triangle.edgeVectorAt first.position =
      Point.Vector.opposite ((value.bank.get last.face).triangle.edgeVectorAt last.position) := by
  change (value.bank.get (childFace checked selected (childPosition parent 0))).triangle.edgeVectorAt 1 =
    Point.Vector.opposite
      ((value.bank.get (childFace checked selected (childPosition parent 1))).triangle.edgeVectorAt 2)
  rewrite [Face.edgeVector_readback, Face.edgeVector_readback]
  change displacement ((value.inputs (childFace checked selected (childPosition parent 0))).points 1)
      ((value.inputs (childFace checked selected (childPosition parent 0))).points 2) =
    Point.Vector.opposite (displacement ((value.inputs (childFace checked selected (childPosition parent 1))).points 2)
      ((value.inputs (childFace checked selected (childPosition parent 1))).points 0))
  rewrite [value.input_eq, value.input_eq, dataAt_child, dataAt_child]
  change displacement (if parent then value.opposite.point else edge.point)
      ((sourceInputs (checked.corner (.interior selected parent)).face).points
        (Corner.previousPosition (checked.corner (.interior selected parent)).position)) =
    Point.Vector.opposite (displacement
      ((sourceInputs (checked.corner (.interior selected parent)).face).points
        (Corner.previousPosition (checked.corner (.interior selected parent)).position))
      (if parent then value.opposite.point else edge.point))
  exact Point.Vector.displacement_reverse _ _

/-- Both actual radial cell lookups retain their same unchanged original parent chart form. -/
theorem form_radial (source : Realization sourceSurface sourceInputs) {selected : Fin owner.internalEdges.length}
    {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge) (parent : Bool) (reversed : Bool) :
    let target := (manifold sourceSurface selected).incidence.corner
      (.interior (radialIndex sourceSurface.incidence selected parent) reversed)
    (value.inputs target.face).form = (sourceInputs (sourceSurface.incidence.corner (.interior
      selected parent)).face).form := by
  dsimp only
  change (value.inputs ((incidence sourceSurface.incidence selected).corner
    (.interior (radialIndex sourceSurface.incidence selected parent) reversed)).face).form = _
  rewrite [incidence_radial sourceSurface.incidence selected parent reversed]
  exact value.form_radialCorner parent reversed

/-- The actual radial source axis is the opposite of its actual target axis in the retained parent chart. -/
theorem edgeVector_radial (source : Realization sourceSurface sourceInputs) {selected : Fin owner.internalEdges.length}
    {edge : Segment sourceInputs sourceSurface.incidence selected}
    (value : Interior source.bank sourceSurface.incidence selected edge) (parent : Bool) :
    let first := (manifold sourceSurface selected).incidence.corner
      (.interior (radialIndex sourceSurface.incidence selected parent) false)
    let last := (manifold sourceSurface selected).incidence.corner
      (.interior (radialIndex sourceSurface.incidence selected parent) true)
    (value.bank.get first.face).triangle.edgeVectorAt first.position =
      Point.Vector.opposite ((value.bank.get last.face).triangle.edgeVectorAt last.position) := by
  dsimp only
  have first := incidence_radial sourceSurface.incidence selected parent false
  have last := incidence_radial sourceSurface.incidence selected parent true
  change (value.bank.get ((incidence sourceSurface.incidence selected).corner
      (.interior (radialIndex sourceSurface.incidence selected parent) false)).face).triangle.edgeVectorAt
      ((incidence sourceSurface.incidence selected).corner (.interior (radialIndex
        sourceSurface.incidence selected parent) false)).position =
    Point.Vector.opposite ((value.bank.get ((incidence sourceSurface.incidence selected).corner
      (.interior (radialIndex sourceSurface.incidence selected parent) true)).face).triangle.edgeVectorAt
      ((incidence sourceSurface.incidence selected).corner (.interior (radialIndex
        sourceSurface.incidence selected parent) true)).position)
  rewrite [first, last]
  exact value.edgeVector_radialOpposite parent

end Interior

end Purelib.Geometry.Surfaces.Triangulation.EdgeSplit

public section

namespace Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (radialCorner halfCorner childFace childPosition)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceInputs : VectorData FaceData (faceCount + 1)}
  {sourceGluing : Purelib.Topology.Surface.Triangulation.Gluing owner}
  {original : FaceBank owner sourceInputs} {checked : Incidence sourceGluing}
  {selected : Fin owner.internalEdges.length} {edge : Segment sourceInputs checked selected}

/-- The new radial corner reads the same parent's retained center, opposite endpoint and initial endpoint.

Both rays are taken from the original target face's saved sector. The
second parent keeps its own native center and complementary segment cache.
-/
theorem radialCorner_rays (value : Interior original checked selected edge) (parent : Bool) :
    let current := radialCorner checked selected parent false
    let source := checked.corner (.interior selected parent)
    ((value.bank.get current.face).sector current.position).corner.left =
        displacement (if parent then value.opposite.point else edge.point)
          ((sourceInputs source.face).points (Corner.previousPosition source.position)) ∧
      ((value.bank.get current.face).sector current.position).corner.right =
        displacement (if parent then value.opposite.point else edge.point)
          ((sourceInputs source.face).points source.position) := by
  change ((value.bank.get (childFace checked selected (childPosition parent 0))).sector 1).corner.left = _ ∧
    ((value.bank.get (childFace checked selected (childPosition parent 0))).sector 1).corner.right = _
  constructor
  · rewrite [Face.sector_left_readback, value.input_eq, dataAt_child]
    rfl
  · rewrite [Face.sector_right_readback, value.input_eq, dataAt_child]
    rfl

/-- The new half corner reads the same parent's retained center, terminal endpoint and opposite endpoint.

The actual half-cell occurrence and its face-sector cache remain operands.
The two chart centers are not equated in their distinct native coordinates.
-/
theorem halfCorner_new_rays (value : Interior original checked selected edge) (parent : Bool) :
    let current := halfCorner checked selected (if parent then 0 else 1) parent
    let source := checked.corner (.interior selected parent)
    ((value.bank.get current.face).sector current.position).corner.left =
        displacement (if parent then value.opposite.point else edge.point)
          ((sourceInputs source.face).points (Corner.nextPosition source.position)) ∧
      ((value.bank.get current.face).sector current.position).corner.right =
        displacement (if parent then value.opposite.point else edge.point)
          ((sourceInputs source.face).points (Corner.previousPosition source.position)) := by
  have current : halfCorner checked selected (if parent then 0 else 1) parent =
      ⟨childFace checked selected (childPosition parent 1), 0⟩ := by
    cases parent <;> rfl
  dsimp only
  rewrite [current]
  constructor
  · rewrite [Face.sector_left_readback, value.input_eq, dataAt_child]
    rfl
  · rewrite [Face.sector_right_readback, value.input_eq, dataAt_child]
    rfl

end Purelib.Geometry.Surfaces.Triangulation.EdgeSplit.Interior

end
