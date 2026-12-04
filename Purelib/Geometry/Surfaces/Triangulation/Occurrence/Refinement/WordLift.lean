module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Seam.Frames
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Word
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Vector.Basic

/-! # Occurrence refinement word ingredients

The selected child and directed spokes retain the original face and corner
occurrences in the actual refined incidence bank.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (child childCount parentFace parentFace_child triangulation targetIncidence targetRawSlot
   targetRawSlot_spoke targetRawSlot_interior targetCorner_rawSlot boolIndex internalEdges_length
   childCorner rawCorner parentCorner_child childSide_child)
open Turning.Seam (FaceWord)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (displacement opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner}

/-- Select the first child of the first corner of each actual original face. -/
@[expose] def selectedChild (face : Fin (remaining + 1)) : Fin (childCount owner) :=
  child ⟨face, 0⟩ 0

/-- The selected child retains the face from which it was constructed. -/
theorem selectedChild_parent (face : Fin (remaining + 1)) :
    parentFace (selectedChild (owner := owner) face) = face :=
  parentFace_child ⟨face, 0⟩ 0

/-- The actual internal-cell index of a retained original corner spoke. -/
@[expose] def spokeCell (incidence : OccurrenceIncidence gluing) (corner : Corner owner)
    (midpoint : Bool) : Fin (triangulation incidence).internalEdges.length :=
  Fin.cast (internalEdges_length incidence).symm
    (Fin.natAdd (owner.internalEdges.length * 2) (child corner (boolIndex midpoint)))

/-- The target incidence reads the original corner and kind at a directed spoke slot. -/
theorem spoke_corner (incidence : OccurrenceIncidence gluing) (corner : Corner owner)
    (midpoint reversed : Bool) :
    (targetIncidence incidence).corner (.interior (spokeCell incidence corner midpoint) reversed) =
      childCorner incidence (rawCorner incidence (.spoke corner midpoint reversed)) := by
  unfold spokeCell
  rewrite [← targetRawSlot_spoke incidence corner midpoint reversed]
  exact targetCorner_rawSlot incidence _

/-- A forward midpoint spoke connects the two children of the same original corner. -/
theorem midpoint_spoke_faces (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    ((targetIncidence incidence).corner (.interior (spokeCell incidence corner true) false)).face =
        child corner 0 ∧
      ((targetIncidence incidence).corner (.interior (spokeCell incidence corner true) true)).face =
        child corner 1 := by
  constructor
  · exact congrArg Corner.face (spoke_corner incidence corner true false)
  · exact congrArg Corner.face (spoke_corner incidence corner true true)

/-- A forward vertex spoke connects consecutive original corner children in the same face. -/
theorem vertex_spoke_faces (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    ((targetIncidence incidence).corner (.interior (spokeCell incidence corner false) false)).face =
        child corner.previous 1 ∧
      ((targetIncidence incidence).corner (.interior (spokeCell incidence corner false) true)).face =
        child corner 0 := by
  constructor
  · exact congrArg Corner.face (spoke_corner incidence corner false false)
  · exact congrArg Corner.face (spoke_corner incidence corner false true)

/-- Cross one actual original-corner spoke in its retained forward orientation. -/
@[expose] def spokeWord (incidence : OccurrenceIncidence gluing) (corner : Corner owner)
    (midpoint : Bool) : Word (targetIncidence incidence)
      ((targetIncidence incidence).corner (.interior (spokeCell incidence corner midpoint) false)).face
      ((targetIncidence incidence).corner (.interior (spokeCell incidence corner midpoint) true)).face :=
  FaceWord.cons (spokeCell incidence corner midpoint) false (FaceWord.nil _)

/-- The directed spoke word retains the actual internal-cell index. -/
theorem spokeWord_crossings (incidence : OccurrenceIncidence gluing) (corner : Corner owner)
    (midpoint : Bool) :
    (spokeWord incidence corner midpoint).crossings = [(spokeCell incidence corner midpoint, false)] := rfl

/-- Cross the midpoint spoke between the two children of the same original corner. -/
@[expose] def midpointWord (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    Word (targetIncidence incidence) (child corner 0) (child corner 1) :=
  (spokeWord incidence corner true).cast (midpoint_spoke_faces incidence corner).1
    (midpoint_spoke_faces incidence corner).2

/-- Cross the vertex spoke between consecutive original corner children. -/
@[expose] def vertexWord (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    Word (targetIncidence incidence) (child corner.previous 1) (child corner 0) :=
  (spokeWord incidence corner false).cast (vertex_spoke_faces incidence corner).1
    (vertex_spoke_faces incidence corner).2

/-- Connect the selected child to any actual child of the same original face.

The route follows the ordered center spokes, retaining each original corner
and its actual midpoint or vertex spoke occurrence.
-/
@[expose] def faceConnector (incidence : OccurrenceIncidence gluing)
    (face : Fin (remaining + 1)) (position : Fin 3) (side : Fin 2) :
    Word (targetIncidence incidence) (selectedChild (owner := owner) face) (child ⟨face, position⟩ side) := by
  let first := (vertexWord incidence ⟨face, 0⟩).reverse
  let second := first.append (midpointWord incidence ⟨face, 2⟩).reverse
  let third := second.append (vertexWord incidence ⟨face, 2⟩).reverse
  let fourth := third.append (midpointWord incidence ⟨face, 1⟩).reverse
  let fifth := fourth.append (vertexWord incidence ⟨face, 1⟩).reverse
  by_cases zero : position = 0
  · subst position
    by_cases firstSide : side = 0
    · subst side
      exact .nil _
    · have lastSide : side = 1 := ((by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side).resolve_left firstSide
      subst side
      exact fifth
  · by_cases one : position = 1
    · subst position
      by_cases firstSide : side = 0
      · subst side
        exact fourth
      · have lastSide : side = 1 := ((by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side).resolve_left firstSide
        subst side
        exact third
    · have choices : position = 0 ∨ position = 1 ∨ position = 2 :=
        (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
      have two : position = 2 := (choices.resolve_left zero).resolve_left one
      subst position
      by_cases firstSide : side = 0
      · subst side
        exact second
      · have lastSide : side = 1 := ((by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side).resolve_left firstSide
        subst side
        exact first

/-- Select either bank-ordered half of one actual original paired cell. -/
@[expose] def halfCell (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (second : Bool) :
    Fin (triangulation incidence).internalEdges.length :=
  Fin.cast (internalEdges_length incidence).symm
    (Fin.castAdd (childCount owner) (Fin.mkDivMod cell (boolIndex second)))

/-- The selected target half retains its original cell, orientation and bank order. -/
theorem half_corner (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) :
    (targetIncidence incidence).corner (.interior (halfCell incidence cell second) reversed) =
      childCorner incidence (rawCorner incidence (.half (.interior cell reversed) second)) := by
  unfold halfCell
  rewrite [← targetRawSlot_interior incidence cell reversed second]
  exact targetCorner_rawSlot incidence _

/-- A target half's child face retains the original oriented cell occurrence. -/
theorem half_face (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) :
    ((targetIncidence incidence).corner (.interior (halfCell incidence cell second) reversed)).face =
      child (incidence.corner (.interior cell reversed)) (boolIndex (if reversed then !second else second)) := by
  cases reversed <;> cases second <;>
    exact congrArg Corner.face (half_corner incidence cell _ _)

/-- Cross either actual target half with the selected original orientation. -/
@[expose] def halfWord (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) : Word (targetIncidence incidence)
      ((targetIncidence incidence).corner (.interior (halfCell incidence cell second) reversed)).face
      ((targetIncidence incidence).corner (.interior (halfCell incidence cell second) (!reversed))).face :=
  FaceWord.cons (halfCell incidence cell second) reversed (FaceWord.nil _)

/-- The target half word retains its selected signed refined cell. -/
theorem halfWord_crossings (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) :
    (halfWord incidence cell reversed second).crossings = [(halfCell incidence cell second, reversed)] := rfl

/-- Replace a signed original cell by an actual selected half and in-face spoke routes.

The Boolean selects either bank-ordered half. The two surrounding routes use
the selected children of the original source and target face occurrences.
-/
@[expose] def cellLift (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (reversed second : Bool) :
    Word (targetIncidence incidence)
      (selectedChild (incidence.corner (.interior cell reversed)).face)
      (selectedChild (incidence.corner (.interior cell (!reversed))).face) :=
  let source := incidence.corner (.interior cell reversed)
  let target := incidence.corner (.interior cell (!reversed))
  let sourceSide := boolIndex (if reversed then !second else second)
  let targetSide := boolIndex (if !reversed then !second else second)
  let before := faceConnector incidence source.face source.position sourceSide
  let after := faceConnector incidence target.face target.position targetSide
  let crossing := (halfWord incidence cell reversed second).cast
    (half_face incidence cell reversed second) (half_face incidence cell (!reversed) second)
  before.append (crossing.append after.reverse)

/-- Lift each signed original cell in order through the same selected half of its bank.

Every intermediate endpoint is the selected child of the original face, and
the individual replacements retain the original signed cell occurrences.
-/
@[expose] def liftWord (incidence : OccurrenceIncidence gluing) (second : Bool) :
    {first last : Fin (remaining + 1)} → Word incidence first last →
      Word (targetIncidence incidence) (selectedChild first) (selectedChild last)
  | _, _, .nil face => .nil (selectedChild face)
  | _, _, .cons cell reversed tail => (cellLift incidence cell reversed second).append (liftWord incidence second tail)

/-- Lifting preserves concatenation at the same selected intermediate child. -/
theorem liftWord_append (incidence : OccurrenceIncidence gluing) (second : Bool)
    {first middle last : Fin (remaining + 1)} (left : Word incidence first middle)
    (right : Word incidence middle last) :
    liftWord incidence second (left.append right) =
      (liftWord incidence second left).append (liftWord incidence second right) := by
  induction left with
  | nil face => rfl
  | cons cell reversed tail retained =>
      change (cellLift incidence cell reversed second).append (liftWord incidence second (tail.append right)) =
        ((cellLift incidence cell reversed second).append (liftWord incidence second tail)).append
          (liftWord incidence second right)
      rewrite [retained]
      exact (FaceWord.append_assoc _ _ _).symm

/-- Reversing an actual forward half crosses the same bank half in the opposite direction. -/
private theorem halfCast_reverse (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (second : Bool) :
    ((halfWord incidence cell false second).cast (half_face incidence cell false second)
      (half_face incidence cell true second)).reverse =
    (halfWord incidence cell true second).cast (half_face incidence cell true second)
      (half_face incidence cell false second) := by
  apply FaceWord.ext_crossings
  rewrite [FaceWord.crossings_reverse, FaceWord.cast_crossings]
  have first := congrArg (fun entries => entries.reverse.map (fun entry => (entry.1, !entry.2)))
    (halfWord_crossings incidence cell false second)
  have last := (FaceWord.cast_crossings (half_face incidence cell true second)
    (half_face incidence cell false second) (halfWord incidence cell true second)).trans
      (halfWord_crossings incidence cell true second)
  exact first.trans last.symm

/-- Reversing the forward replacement traverses the same selected half and spokes backward. -/
theorem cellLift_reverse_forward (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (second : Bool) :
    (cellLift incidence cell false second).reverse = cellLift incidence cell true second := by
  let source := incidence.corner (.interior cell false)
  let target := incidence.corner (.interior cell true)
  let before := faceConnector incidence source.face source.position (boolIndex second)
  let after := faceConnector incidence target.face target.position (boolIndex (!second))
  let forward := (halfWord incidence cell false second).cast (half_face incidence cell false second)
    (half_face incidence cell true second)
  let backward := (halfWord incidence cell true second).cast (half_face incidence cell true second)
    (half_face incidence cell false second)
  change (before.append (forward.append after.reverse)).reverse =
    after.append (backward.append before.reverse)
  calc
    _ = (forward.append after.reverse).reverse.append before.reverse := FaceWord.reverse_append _ _
    _ = (after.reverse.reverse.append forward.reverse).append before.reverse :=
      congrArg (fun (word : Word (targetIncidence incidence) (selectedChild target.face)
        (child source (boolIndex second))) => word.append before.reverse)
          (FaceWord.reverse_append forward after.reverse)
    _ = (after.append forward.reverse).append before.reverse :=
      congrArg (fun word => (word.append forward.reverse).append before.reverse) (FaceWord.reverse_reverse after)
    _ = (after.append backward).append before.reverse :=
      congrArg (fun word => (after.append word).append before.reverse) (halfCast_reverse incidence cell second)
    _ = _ := FaceWord.append_assoc _ _ _

/-- Reversing the backward replacement recovers the same forward replacement. -/
theorem cellLift_reverse_backward (incidence : OccurrenceIncidence gluing)
    (cell : Fin owner.internalEdges.length) (second : Bool) :
    (cellLift incidence cell true second).reverse = cellLift incidence cell false second := by
  have same := congrArg FaceWord.reverse (cellLift_reverse_forward incidence cell second)
  rewrite [FaceWord.reverse_reverse] at same
  exact same.symm

/-- Lifting a reversed original word reverses its actual retained target word. -/
theorem liftWord_reverse (incidence : OccurrenceIncidence gluing) (second : Bool)
    {first last : Fin (remaining + 1)} (word : Word incidence first last) :
    liftWord incidence second word.reverse = (liftWord incidence second word).reverse := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change liftWord incidence second (tail.reverse.append (.cons cell true (.nil _))) =
            ((cellLift incidence cell false second).append (liftWord incidence second tail)).reverse
          rewrite [liftWord_append, FaceWord.reverse_append, retained]
          change (liftWord incidence second tail).reverse.append
              ((cellLift incidence cell true second).append (.nil _)) = _
          rewrite [FaceWord.append_nil, cellLift_reverse_forward]
          rfl
      | true =>
          change liftWord incidence second (tail.reverse.append (.cons cell false (.nil _))) =
            ((cellLift incidence cell true second).append (liftWord incidence second tail)).reverse
          rewrite [liftWord_append, FaceWord.reverse_append, retained]
          change (liftWord incidence second tail).reverse.append
              ((cellLift incidence cell false second).append (.nil _)) = _
          rewrite [FaceWord.append_nil, cellLift_reverse_backward]
          rfl

/-- Lifting an original route and its reversal gives the lifted route and its own reversal. -/
theorem liftWord_retrace (incidence : OccurrenceIncidence gluing) (second : Bool)
    {first last : Fin (remaining + 1)} (word : Word incidence first last) :
    liftWord incidence second (word.append word.reverse) =
      (liftWord incidence second word).append (liftWord incidence second word).reverse :=
  (liftWord_append incidence second word word.reverse).trans
    (congrArg (fun tail => (liftWord incidence second word).append tail) (liftWord_reverse incidence second word))

variable {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}

/-- The actual midpoint-spoke child axes have opposite orientations. -/
theorem midpoint_spoke_axis (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank owner inputs) (saved : DependentVector (fun index => Local bank index))
    (corner : Corner owner) :
    ((targetBank incidence bank saved).get (child corner 0)).triangle.edgeVectorAt 1 =
      opposite (((targetBank incidence bank saved).get (child corner 1)).triangle.edgeVectorAt 2) := by
  rewrite [Face.edgeVector_readback, Face.edgeVector_readback]
  unfold targetInputs
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  unfold targetData
  rewrite [parentCorner_child, parentCorner_child, childSide_child, childSide_child]
  change displacement (midpoint (inputs corner.face) corner.position).point (center (inputs corner.face)).point =
    opposite (displacement (center (inputs corner.face)).point (midpoint (inputs corner.face) corner.position).point)
  exact Purelib.Geometry.Plane.Point.Vector.displacement_reverse _ _

/-- The retained forward and opposite midpoint-spoke frames have the same map. -/
theorem midpoint_spoke_frame (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) :
    ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner 0, 1⟩).map =
    ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner 1, 2⟩).map := by
  apply Gram.Frame.map_congr
    ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner 1, 2⟩)
    ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner 0, 1⟩)
  · rewrite [targetInput_form, targetInput_form, parentCorner_child, parentCorner_child]
    rfl
  · unfold targetMap
    rewrite [Pair.ParameterMap.castSource_factor, Pair.ParameterMap.castSource_factor,
      parentCorner_child, parentCorner_child]
    rfl
  · exact midpoint_spoke_axis incidence original.bank saved corner

/-- Each actual forward spoke uses the identity map from the retained target bank. -/
theorem spoke_map_forward (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) (midpoint : Bool) :
    (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)).map (spokeCell incidence corner midpoint) false =
        Matrix2.Invertible.identity (by decide) := by
  let target := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  have frames :
      ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
        ((targetIncidence incidence).corner (.interior (spokeCell incidence corner midpoint) false))).map =
      ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
        ((targetIncidence incidence).corner (.interior (spokeCell incidence corner midpoint) true))).map := by
    cases midpoint with
    | false =>
        have first := spoke_corner incidence corner false false
        have last := spoke_corner incidence corner false true
        change (targetIncidence incidence).corner (.interior (spokeCell incidence corner false) false) =
          (⟨child corner.previous 1, 1⟩ : Corner (triangulation incidence)) at first
        change (targetIncidence incidence).corner (.interior (spokeCell incidence corner false) true) =
          (⟨child corner 0, 2⟩ : Corner (triangulation incidence)) at last
        rewrite [first, last]
        exact vertex_spoke_frame incidence original saved maps positive corner
    | true =>
        have first := spoke_corner incidence corner true false
        have last := spoke_corner incidence corner true true
        change (targetIncidence incidence).corner (.interior (spokeCell incidence corner true) false) =
          (⟨child corner 0, 1⟩ : Corner (triangulation incidence)) at first
        change (targetIncidence incidence).corner (.interior (spokeCell incidence corner true) true) =
          (⟨child corner 1, 2⟩ : Corner (triangulation incidence)) at last
        rewrite [first, last]
        exact midpoint_spoke_frame incidence original saved maps positive corner
  exact (target.transitions.get (spokeCell incidence corner midpoint)).map_eq_identity frames

/-- Either orientation of an actual spoke reads identity from the same cached bank. -/
theorem spoke_map (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) (midpoint reversed : Bool) :
    (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)).map (spokeCell incidence corner midpoint) reversed =
        Matrix2.Invertible.identity (by decide) := by
  cases reversed with
  | false => exact spoke_map_forward incidence original saved maps positive corner midpoint
  | true =>
      rewrite [SeamBank.map_reverse, spoke_map_forward incidence original saved maps positive corner midpoint,
        Matrix2.Invertible.inverse_identity]
      rfl

/-- Either actual target half has the forward cached map of its original paired cell. -/
theorem half_map_forward (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) (second : Bool) :
    (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)).map (halfCell incidence cell second) false =
        (SeamBank.ofMatching original maps positive).map cell false := by
  let target := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  let source := SeamBank.ofMatching original maps positive
  have forward : (targetIncidence incidence).corner (.interior (halfCell incidence cell second) false) =
      (⟨child (incidence.corner (.interior cell false)) (boolIndex second), 0⟩ : Corner (triangulation incidence)) := by
    cases second <;> exact half_corner incidence cell false _
  have backward : (targetIncidence incidence).corner (.interior (halfCell incidence cell second) true) =
      (⟨child (incidence.corner (.interior cell true)) (boolIndex (!second)), 0⟩ :
        Corner (triangulation incidence)) := by
    cases second <;> exact half_corner incidence cell true _
  have first : ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ((targetIncidence incidence).corner (.interior (halfCell incidence cell second) false))).map.matrix =
      Matrix2.scalarScale (1 / 2 : Rational)
        (original.frame maps positive (incidence.corner (.interior cell false))).map.matrix := by
    rewrite [forward]
    exact child_half_frame incidence original saved maps positive (incidence.corner (.interior cell false)) _
  have last : ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ((targetIncidence incidence).corner (.interior (halfCell incidence cell second) true))).map.matrix =
      Matrix2.scalarScale (1 / 2 : Rational)
        (original.oppositeFrame maps positive (incidence.corner (.interior cell true))).map.matrix := by
    rewrite [backward]
    exact child_half_opposite_frame incidence original saved maps positive (incidence.corner (.interior cell true)) _
  exact (source.transitions.get cell).map_eq_of_scaled_frames (target.transitions.get (halfCell incidence cell second))
    (1 / 2 : Rational) (by decide) first last

/-- Either signed target half reads the same original forward or cached inverse map. -/
theorem half_map (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length)
    (reversed second : Bool) :
    (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)).map (halfCell incidence cell second) reversed =
        (SeamBank.ofMatching original maps positive).map cell reversed := by
  cases reversed with
  | false => exact half_map_forward incidence original saved maps positive cell second
  | true =>
      rewrite [SeamBank.map_reverse, SeamBank.map_reverse,
        half_map_forward incidence original saved maps positive cell second]
      rfl

/-- A directed spoke word reads the identity from the actual target bank. -/
theorem spokeWord_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) (midpoint : Bool) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (spokeWord incidence corner midpoint) =
        Matrix2.Invertible.identity (by decide) := by
  unfold Word.matrix
  rewrite [spokeWord_crossings]
  change Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide))
    ((SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)).map (spokeCell incidence corner midpoint) false) = _
  rewrite [Matrix2.Invertible.identity_mul]
  exact spoke_map incidence original saved maps positive corner midpoint false

/-- The midpoint-spoke word has identity product in the actual target bank. -/
theorem midpointWord_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (midpointWord incidence corner) =
        Matrix2.Invertible.identity (by decide) := by
  unfold Word.matrix midpointWord
  rewrite [FaceWord.cast_crossings]
  exact spokeWord_matrix incidence original saved maps positive corner true

/-- The vertex-spoke word has identity product in the actual target bank. -/
theorem vertexWord_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (vertexWord incidence corner) =
        Matrix2.Invertible.identity (by decide) := by
  unfold Word.matrix vertexWord
  rewrite [FaceWord.cast_crossings]
  exact spokeWord_matrix incidence original saved maps positive corner false

/-- The retained in-face connector has identity product in the target bank. -/
theorem faceConnector_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (face : Fin (remaining + 1))
    (position : Fin 3) (side : Fin 2) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (faceConnector incidence face position side) =
        Matrix2.Invertible.identity (by decide) := by
  let bank := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  let first := (vertexWord incidence ⟨face, 0⟩).reverse
  let second := first.append (midpointWord incidence ⟨face, 2⟩).reverse
  let third := second.append (vertexWord incidence ⟨face, 2⟩).reverse
  let fourth := third.append (midpointWord incidence ⟨face, 1⟩).reverse
  let fifth := fourth.append (vertexWord incidence ⟨face, 1⟩).reverse
  have vertex (corner : Corner owner) : Word.matrix bank (vertexWord incidence corner).reverse =
      Matrix2.Invertible.identity (by decide) := by
    exact (Word.matrix_reverse bank _).trans
      ((congrArg Matrix2.Invertible.inverse (vertexWord_matrix incidence original saved maps positive corner)).trans
        (Matrix2.Invertible.inverse_identity (by decide)))
  have midpoint (corner : Corner owner) : Word.matrix bank (midpointWord incidence corner).reverse =
      Matrix2.Invertible.identity (by decide) := by
    exact (Word.matrix_reverse bank _).trans
      ((congrArg Matrix2.Invertible.inverse (midpointWord_matrix incidence original saved maps positive corner)).trans
        (Matrix2.Invertible.inverse_identity (by decide)))
  have join {a b c : Fin (childCount owner)} (left : Word (targetIncidence incidence) a b)
      (right : Word (targetIncidence incidence) b c)
      (leftEq : Word.matrix bank left = Matrix2.Invertible.identity (by decide))
      (rightEq : Word.matrix bank right = Matrix2.Invertible.identity (by decide)) :
      Word.matrix bank (left.append right) = Matrix2.Invertible.identity (by decide) := by
    rewrite [Word.matrix_append, leftEq, rightEq, Matrix2.Invertible.identity_mul]
    rfl
  have firstEq : Word.matrix bank first = Matrix2.Invertible.identity (by decide) := vertex ⟨face, 0⟩
  have secondEq : Word.matrix bank second = Matrix2.Invertible.identity (by decide) :=
    join _ _ firstEq (midpoint ⟨face, 2⟩)
  have thirdEq : Word.matrix bank third = Matrix2.Invertible.identity (by decide) :=
    join _ _ secondEq (vertex ⟨face, 2⟩)
  have fourthEq : Word.matrix bank fourth = Matrix2.Invertible.identity (by decide) :=
    join _ _ thirdEq (midpoint ⟨face, 1⟩)
  have fifthEq : Word.matrix bank fifth = Matrix2.Invertible.identity (by decide) :=
    join _ _ fourthEq (vertex ⟨face, 1⟩)
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
  have sides : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
  rcases positions with zero | one | two <;> subst position <;> rcases sides with zero | one <;> subst side
  · change Word.matrix bank (.nil _) = _
    rfl
  · change Word.matrix bank fifth = _
    exact fifthEq
  · change Word.matrix bank fourth = _
    exact fourthEq
  · change Word.matrix bank third = _
    exact thirdEq
  · change Word.matrix bank second = _
    exact secondEq
  · change Word.matrix bank first = _
    exact firstEq

/-- A signed half word reads the same cached map as its original paired cell. -/
theorem halfWord_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length)
    (reversed second : Bool) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (halfWord incidence cell reversed second) =
        (SeamBank.ofMatching original maps positive).map cell reversed := by
  unfold Word.matrix
  rewrite [halfWord_crossings]
  change Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide))
    ((SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)).map (halfCell incidence cell second) reversed) = _
  rewrite [Matrix2.Invertible.identity_mul]
  exact half_map incidence original saved maps positive cell reversed second

/-- A signed cell replacement has the same map as the original cached crossing. -/
theorem cellLift_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length)
    (reversed second : Bool) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (cellLift incidence cell reversed second) =
        (SeamBank.ofMatching original maps positive).map cell reversed := by
  let bank := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  let source := incidence.corner (.interior cell reversed)
  let target := incidence.corner (.interior cell (!reversed))
  let sourceSide := boolIndex (if reversed then !second else second)
  let targetSide := boolIndex (if !reversed then !second else second)
  let before := faceConnector incidence source.face source.position sourceSide
  let after := faceConnector incidence target.face target.position targetSide
  let crossing := (halfWord incidence cell reversed second).cast
    (half_face incidence cell reversed second) (half_face incidence cell (!reversed) second)
  have beforeEq : Word.matrix bank before = Matrix2.Invertible.identity (by decide) :=
    faceConnector_matrix incidence original saved maps positive source.face source.position sourceSide
  have afterEq : Word.matrix bank after = Matrix2.Invertible.identity (by decide) :=
    faceConnector_matrix incidence original saved maps positive target.face target.position targetSide
  have crossingEq : Word.matrix bank crossing = (SeamBank.ofMatching original maps positive).map cell reversed := by
    unfold Word.matrix crossing
    rewrite [FaceWord.cast_crossings]
    exact halfWord_matrix incidence original saved maps positive cell reversed second
  change Word.matrix bank (before.append (crossing.append after.reverse)) = _
  rewrite [Word.matrix_append bank before (crossing.append after.reverse),
    Word.matrix_append bank crossing after.reverse, Word.matrix_reverse bank after, beforeEq, afterEq,
    Matrix2.Invertible.inverse_identity, Matrix2.Invertible.identity_mul, Matrix2.Invertible.mul_identity]
  exact crossingEq

/-- The lifted word has the same ordered product as the supplied original cached bank. -/
theorem liftWord_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (second : Bool)
    {first last : Fin (remaining + 1)} (word : Word incidence first last) :
    Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (liftWord incidence second word) =
        Word.matrix (SeamBank.ofMatching original maps positive) word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      change Word.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
          (targetMap_positive maps positive))
            ((cellLift incidence cell reversed second).append (liftWord incidence second tail)) = _
      rewrite [Word.matrix_append, retained,
        cellLift_matrix incidence original saved maps positive cell reversed second]
      rfl

/-- The lift reads the replacement of each original signed cell in its original order. -/
theorem liftWord_crossings (incidence : OccurrenceIncidence gluing) (second : Bool)
    {first last : Fin (remaining + 1)} (word : Word incidence first last) :
    (liftWord incidence second word).crossings =
      word.crossings.flatMap (fun entry => (cellLift incidence entry.1 entry.2 second).crossings) := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      change ((cellLift incidence cell reversed second).append (liftWord incidence second tail)).crossings = _
      rewrite [FaceWord.crossings_append, retained]
      rfl

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
