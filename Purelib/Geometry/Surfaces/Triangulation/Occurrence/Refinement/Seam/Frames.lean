module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Seam
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.Ring

/-! # Refined occurrence frame geometry

The child axes are read from the retained target faces and the original
occurrences, with the original face and edge indices preserved.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence Incidence Slot)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (child childCount parentCorner_child childSide_child triangulation targetIncidence targetRawSlot
    targetRawSlot_spoke targetRawSlot_interior targetCorner_rawSlot crossing_refined_slots
    internalEdges_length boolIndex refinePath)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement opposite)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)}

/-- Each actual saved child half-edge has half of its original occurrence axis.

Both sides use the same midpoint and the same original face and edge indices.
The equality reads the retained target face rather than reconstructing it.
-/
theorem targetBank_child_half_axis (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank owner inputs) (saved : DependentVector (fun index => Local bank index))
    (corner : Corner owner) (side : Fin 2) :
    ((targetBank incidence bank saved).get (child corner side)).triangle.edgeVectorAt 0 =
      ⟨(1 / 2 : Rational) * ((bank.get corner.face).triangle.edgeVectorAt corner.position).x,
        (1 / 2 : Rational) * ((bank.get corner.face).triangle.edgeVectorAt corner.position).y⟩ := by
  rewrite [Face.edgeVector_readback, Face.edgeVector_readback]
  unfold targetInputs
  rewrite [vectorOfFn_apply]
  unfold targetData
  rewrite [parentCorner_child, childSide_child]
  have sides : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
  rcases sides with rfl | rfl
  · change displacement ((inputs corner.face).points corner.position)
      (midpoint (inputs corner.face) corner.position).point = _
    exact (midpoint (inputs corner.face) corner.position).first_displacement
  · change displacement (midpoint (inputs corner.face) corner.position).point
      ((inputs corner.face).points (Corner.nextPosition corner.position)) = _
    have half : (1 : Rational) - 1 / 2 = 1 / 2 := by decide
    have second := (midpoint (inputs corner.face) corner.position).second_displacement
    change displacement ((inputs corner.face).points (Corner.nextPosition corner.position))
      (midpoint (inputs corner.face) corner.position).point =
      ⟨((1 : Rational) - 1 / 2) * (displacement
        ((inputs corner.face).points (Corner.nextPosition corner.position))
        ((inputs corner.face).points corner.position)).x,
        ((1 : Rational) - 1 / 2) * (displacement
        ((inputs corner.face).points (Corner.nextPosition corner.position))
        ((inputs corner.face).points corner.position)).y⟩ at second
    rewrite [Purelib.Geometry.Plane.Point.Vector.displacement_reverse
      ((inputs corner.face).points (Corner.nextPosition corner.position)), second, half]
    apply Point.ext <;> dsimp only [opposite, displacement] <;> ring1

/-- The two actual child occurrences of a vertex spoke have opposite axes.

The incoming child belongs to the previous original edge; the outgoing child
belongs to the original corner. Both read the same retained barycenter.
-/
theorem targetBank_vertex_spoke_axis (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank owner inputs) (saved : DependentVector (fun index => Local bank index))
    (corner : Corner owner) :
    ((targetBank incidence bank saved).get (child corner.previous 1)).triangle.edgeVectorAt 1 =
      opposite (((targetBank incidence bank saved).get (child corner 0)).triangle.edgeVectorAt 2) := by
  rewrite [Face.edgeVector_readback, Face.edgeVector_readback]
  unfold targetInputs
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  unfold targetData
  rewrite [parentCorner_child, parentCorner_child, childSide_child, childSide_child]
  change displacement ((inputs corner.face).points
      (Corner.nextPosition (Corner.previousPosition corner.position))) (center (inputs corner.face)).point =
    opposite (displacement (center (inputs corner.face)).point ((inputs corner.face).points corner.position))
  rewrite [Corner.next_previous_position]
  exact (Purelib.Geometry.Plane.Point.Vector.displacement_reverse
    (center (inputs corner.face)).point ((inputs corner.face).points corner.position))

variable {parameter : Rational}

/-- The actual frame of either saved half has half the original occurrence's matrix. -/
theorem child_half_frame (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) (side : Fin 2) :
    ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner side, 0⟩).map.matrix =
    Matrix2.scalarScale (1 / 2 : Rational) (original.frame maps positive corner).map.matrix := by
  apply Gram.Frame.map_eq_of_axis_scale (original.frame maps positive corner)
    ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner side, 0⟩) (1 / 2 : Rational)
  · rewrite [targetInput_form, parentCorner_child]
    rfl
  · unfold targetMap
    rewrite [Pair.ParameterMap.castSource_factor, parentCorner_child]
    rfl
  · exact targetBank_child_half_axis incidence original.bank saved corner side

/-- The actual forward and opposite vertex-spoke frames retain the same matrix. -/
theorem vertex_spoke_frame (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) :
    ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner.previous 1, 1⟩).map =
    ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner 0, 2⟩).map := by
  apply Gram.Frame.map_congr
    ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner 0, 2⟩)
    ((matching incidence original saved).frame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner.previous 1, 1⟩)
  · rewrite [targetInput_form, targetInput_form, parentCorner_child, parentCorner_child]
    rfl
  · unfold targetMap
    rewrite [Pair.ParameterMap.castSource_factor, Pair.ParameterMap.castSource_factor,
      parentCorner_child, parentCorner_child]
    rfl
  · exact targetBank_vertex_spoke_axis incidence original.bank saved corner

/-- The opposite frame of either saved half has half the original opposite matrix. -/
theorem child_half_opposite_frame (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) (side : Fin 2) :
    ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner side, 0⟩).map.matrix =
    Matrix2.scalarScale (1 / 2 : Rational) (original.oppositeFrame maps positive corner).map.matrix := by
  apply Gram.Frame.map_eq_of_axis_scale (original.oppositeFrame maps positive corner)
    ((matching incidence original saved).oppositeFrame (targetMap maps) (targetMap_positive maps positive)
      ⟨child corner side, 0⟩) (1 / 2 : Rational)
  · rewrite [targetInput_form, parentCorner_child]
    rfl
  · unfold targetMap
    rewrite [Pair.ParameterMap.castSource_factor, parentCorner_child]
    rfl
  · change opposite (((targetBank incidence original.bank saved).get (child corner side)).triangle.edgeVectorAt 0) = _
    rewrite (config := {transparency := .default}) [targetBank_child_half_axis]
    apply Point.ext <;> dsimp only [opposite] <;> ring1

/-- The retained local subdivision proves the actual frame agreement for every original crossing.

The refined cell reads its original bank half and orientation, and the spoke
reads the two original children of the same vertex and face.
-/
theorem frameAgreement (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) :
    FrameAgreement incidence original saved maps positive crossing := by
  have slots := crossing_refined_slots incidence crossing
  have spokeCell : (spokeCrossing incidence first).cell =
      Fin.cast (internalEdges_length incidence).symm
        (Fin.natAdd (owner.internalEdges.length * 2) (child first (boolIndex false))) := by
    exact (Slot.interior.inj ((spokeCrossing incidence first).slot_eq.symm.trans slots.1)).1
  have halfCell : (halfCrossing incidence crossing).cell =
      Fin.cast (internalEdges_length incidence).symm
        (Fin.castAdd (childCount owner) (Fin.mkDivMod crossing.cell (boolIndex crossing.reversed))) := by
    exact (Slot.interior.inj ((halfCrossing incidence crossing).slot_eq.symm.trans slots.2)).1
  have spokeSlot (reverse : Bool) :
      Slot.interior (spokeCrossing incidence first).cell reverse =
        targetRawSlot incidence (.spoke first false reverse) := by
    exact (congrArg (fun index => Slot.interior index reverse) spokeCell).trans
      (targetRawSlot_spoke incidence first false reverse).symm
  have spokeCorner (reverse : Bool) :
      (targetIncidence incidence).corner (.interior (spokeCrossing incidence first).cell reverse) =
        (targetIncidence incidence).corner (targetRawSlot incidence (.spoke first false reverse)) :=
    congrArg (targetIncidence incidence).corner (spokeSlot reverse)
  have spokeForward := (spokeCorner false).trans (targetCorner_rawSlot incidence (.spoke first false false))
  have spokeReverse := (spokeCorner true).trans (targetCorner_rawSlot incidence (.spoke first false true))
  change (targetIncidence incidence).corner (.interior (spokeCrossing incidence first).cell false) =
    (⟨child first.previous 1, 1⟩ : Corner (triangulation incidence)) at spokeForward
  change (targetIncidence incidence).corner (.interior (spokeCrossing incidence first).cell true) =
    (⟨child first 0, 2⟩ : Corner (triangulation incidence)) at spokeReverse
  have halfSlot (reverse : Bool) :
      Slot.interior (halfCrossing incidence crossing).cell reverse =
        targetRawSlot incidence (.half (.interior crossing.cell reverse) crossing.reversed) := by
    exact (congrArg (fun index => Slot.interior index reverse) halfCell).trans
      (targetRawSlot_interior incidence crossing.cell reverse crossing.reversed).symm
  have halfCorner (reverse : Bool) :=
    (congrArg (targetIncidence incidence).corner (halfSlot reverse)).trans
      (targetCorner_rawSlot incidence (.half (.interior crossing.cell reverse) crossing.reversed))
  unfold FrameAgreement
  dsimp only
  constructor
  · rewrite [spokeForward, spokeReverse]
    exact vertex_spoke_frame incidence original saved maps positive first
  · cases orientation : crossing.reversed with
    | false =>
      have forward := halfCorner false
      have reverse := halfCorner true
      rewrite [orientation] at forward reverse
      change (targetIncidence incidence).corner (.interior (halfCrossing incidence crossing).cell false) =
        (⟨child (incidence.corner (.interior crossing.cell false)) 0, 0⟩ : Corner (triangulation incidence)) at forward
      change (targetIncidence incidence).corner (.interior (halfCrossing incidence crossing).cell true) =
        (⟨child (incidence.corner (.interior crossing.cell true)) 1, 0⟩ : Corner (triangulation incidence)) at reverse
      constructor
      · rewrite [forward]
        exact child_half_frame incidence original saved maps positive
          (incidence.corner (.interior crossing.cell false)) 0
      · rewrite [reverse]
        exact child_half_opposite_frame incidence original saved maps positive
          (incidence.corner (.interior crossing.cell true)) 1
    | true =>
      have forward := halfCorner false
      have reverse := halfCorner true
      rewrite [orientation] at forward reverse
      change (targetIncidence incidence).corner (.interior (halfCrossing incidence crossing).cell false) =
        (⟨child (incidence.corner (.interior crossing.cell false)) 1, 0⟩ : Corner (triangulation incidence)) at forward
      change (targetIncidence incidence).corner (.interior (halfCrossing incidence crossing).cell true) =
        (⟨child (incidence.corner (.interior crossing.cell true)) 0, 0⟩ : Corner (triangulation incidence)) at reverse
      constructor
      · rewrite [forward]
        exact child_half_frame incidence original saved maps positive
          (incidence.corner (.interior crossing.cell false)) 1
      · rewrite [reverse]
        exact child_half_opposite_frame incidence original saved maps positive
          (incidence.corner (.interior crossing.cell true)) 0

/-- Every original occurrence path has the same ordered product after the retained refinement.

The comparison uses the original crossing sequence, the saved child faces,
and the original parameter maps. It includes both crossing orientations.
-/
theorem matrix_eq (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first last : Corner owner}
    (path : Incidence.Path incidence first last) :
    (SeamPath.Transport.ofPath
      (SeamBank.ofMatching (matching incidence original saved) (targetMap maps) (targetMap_positive maps positive))
      (refinePath incidence path)).map =
    (SeamPath.Transport.ofPath (SeamBank.ofMatching original maps positive) path).map :=
  matrix_eq_of_crossings incidence original saved maps positive
    (fun crossing => crossingAgreement_of_frames incidence original saved maps positive crossing
      (frameAgreement incidence original saved maps positive crossing)) path

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
