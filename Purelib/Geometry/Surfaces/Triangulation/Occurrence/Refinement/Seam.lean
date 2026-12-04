module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Transport
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.OldVertexLink
import Purelib.LinearAlgebra.Coordinates2.Invertible

/-! # Refined occurrence seam products

The original path expands into actual target spoke and half-edge crossings.
Both products below use the matching and the saved subdivision, with the
original positive parameter maps inherited by the target faces.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence Incidence Slot)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (childCount parentCorner targetIncidence incoming outgoing refinePath successor_incoming successor_outgoing
    crossing_successor crossing_refined_slots)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}

/-- Inherit the original face parameter map through the target face's exact Gram form. -/
@[expose] def targetMap
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (index : Fin (childCount owner)) :
    Pair.ParameterMap Rational (targetInputs owner inputs index).form.determinant parameter :=
  Pair.ParameterMap.castSource (congrArg (fun form => form.determinant) (targetInput_form inputs index)).symm
    (maps (parentCorner index).face)

/-- The inherited target map retains the original positive parameter factor. -/
theorem targetMap_positive
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (index : Fin (childCount owner)) :
    0 < (targetMap maps index).factor := by
  unfold targetMap
  rewrite [Pair.ParameterMap.castSource_factor]
  exact positive (parentCorner index).face

/-- The actual vertex-spoke crossing at the source of an original occurrence. -/
@[expose] def spokeCrossing (incidence : OccurrenceIncidence gluing) (corner : Corner owner) :
    Incidence.Crossing (targetIncidence incidence) (incoming incidence corner) (outgoing incidence corner) :=
  Incidence.Crossing.ofSuccessor (targetIncidence incidence) (successor_incoming incidence corner)

/-- The actual oriented half-edge crossing following the source spoke. -/
@[expose] def halfCrossing (incidence : OccurrenceIncidence gluing) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) :
    Incidence.Crossing (targetIncidence incidence) (outgoing incidence first) (incoming incidence next) :=
  Incidence.Crossing.ofSuccessor (targetIncidence incidence) (by
    rw [successor_outgoing, crossing_successor incidence crossing]
    rfl)

/-- The two actual target crossings compose in the order used by the refined path. -/
@[expose] def crossingProduct (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) : Matrix2.Invertible Rational :=
  let bank := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  let spoke := spokeCrossing incidence first
  let half := halfCrossing incidence crossing
  Matrix2.Invertible.mul (bank.map half.cell half.reversed) (bank.map spoke.cell spoke.reversed)

/-- A local identification compares the actual spoke-and-half product with the original cached crossing.

This is a matrix relation on the retained source and child transitions. It is
not implied merely by equal edge quadrances or equal parameter factors.
-/
@[expose] def CrossingAgreement (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) : Prop :=
  crossingProduct incidence original saved maps positive crossing =
    (SeamBank.ofMatching original maps positive).map crossing.cell crossing.reversed

/-- The source spoke uses the forward orientation selected by the refined incidence. -/
theorem spokeCrossing_forward (incidence : OccurrenceIncidence gluing) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) : (spokeCrossing incidence first).reversed = false := by
  have slots := (spokeCrossing incidence first).slot_eq.symm.trans
    (crossing_refined_slots incidence crossing).1
  exact (Slot.interior.inj slots).2

/-- The target half crossing keeps the original crossing's orientation. -/
theorem halfCrossing_orientation (incidence : OccurrenceIncidence gluing) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) :
    (halfCrossing incidence crossing).reversed = crossing.reversed := by
  have slots := (halfCrossing incidence crossing).slot_eq.symm.trans
    (crossing_refined_slots incidence crossing).2
  exact (Slot.interior.inj slots).2

/-- The exact frame identities sufficient for one refined crossing.

The spoke's two actual cached frames agree. The source and opposite target
frames of the half-edge are each one half of their corresponding original
cached frame. These are statements about matrices, not just quadrances.
-/
@[expose] def FrameAgreement (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next) : Prop :=
  let refined := matching incidence original saved
  let targetMaps := targetMap maps
  let targetPositive := targetMap_positive maps positive
  let spoke := spokeCrossing incidence first
  let half := halfCrossing incidence crossing
  (refined.frame targetMaps targetPositive ((targetIncidence incidence).corner (.interior spoke.cell false))).map =
      (refined.oppositeFrame targetMaps targetPositive
        ((targetIncidence incidence).corner (.interior spoke.cell true))).map ∧
  (refined.frame targetMaps targetPositive
      ((targetIncidence incidence).corner (.interior half.cell false))).map.matrix =
      Matrix2.scalarScale (1 / 2 : Rational)
        (original.frame maps positive (incidence.corner (.interior crossing.cell false))).map.matrix ∧
  (refined.oppositeFrame targetMaps targetPositive
      ((targetIncidence incidence).corner (.interior half.cell true))).map.matrix =
      Matrix2.scalarScale (1 / 2 : Rational)
        (original.oppositeFrame maps positive (incidence.corner (.interior crossing.cell true))).map.matrix

/-- The actual cached frame identities imply the corresponding local product identification. -/
theorem crossingAgreement_of_frames (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first next : Corner owner}
    (crossing : Incidence.Crossing incidence first next)
    (frames : FrameAgreement incidence original saved maps positive crossing) :
    CrossingAgreement incidence original saved maps positive crossing := by
  let target := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  let source := SeamBank.ofMatching original maps positive
  let spoke := spokeCrossing incidence first
  let half := halfCrossing incidence crossing
  have spokeIdentity : target.map spoke.cell spoke.reversed = Matrix2.Invertible.identity (by decide) := by
    rewrite [spokeCrossing_forward incidence crossing]
    exact (target.transitions.get spoke.cell).map_eq_identity frames.1
  have halfForward : target.map half.cell false = source.map crossing.cell false := by
    exact (source.transitions.get crossing.cell).map_eq_of_scaled_frames (target.transitions.get half.cell)
      (1 / 2 : Rational) (by decide) frames.2.1 frames.2.2
  have halfAgreement : target.map half.cell half.reversed = source.map crossing.cell crossing.reversed := by
    rewrite [halfCrossing_orientation incidence crossing]
    cases orientation : crossing.reversed with
    | false => exact halfForward
    | true =>
        rewrite [SeamBank.map_reverse, SeamBank.map_reverse]
        exact congrArg Matrix2.Invertible.inverse halfForward
  change Matrix2.Invertible.mul (target.map half.cell half.reversed) (target.map spoke.cell spoke.reversed) = _
  rewrite [halfAgreement, spokeIdentity, Matrix2.Invertible.mul_identity]
  rfl

/-- The refined product is the ordered product of the actual two-crossing blocks. -/
theorem matrix_cons (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) {first next last : Corner owner}
    (crossing : Incidence.Crossing incidence first next) (tail : Incidence.Path incidence next last) :
    SeamPath.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
      (targetMap_positive maps positive)) (refinePath incidence (.cons crossing tail)) =
    Matrix2.Invertible.mul
      (SeamPath.matrix (SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
        (targetMap_positive maps positive)) (refinePath incidence tail))
      (crossingProduct incidence original saved maps positive crossing) := by
  change Matrix2.Invertible.mul (Matrix2.Invertible.mul _ _) _ = _
  exact Matrix2.Invertible.mul_assoc _ _ _

/-- Local matrix identifications along a path identify its two actual cached products. -/
theorem matrix_eq_of_crossings (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor)
    (agreement : ∀ {first next : Corner owner} (crossing : Incidence.Crossing incidence first next),
      CrossingAgreement incidence original saved maps positive crossing)
    {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (SeamPath.Transport.ofPath
      (SeamBank.ofMatching (matching incidence original saved) (targetMap maps) (targetMap_positive maps positive))
      (refinePath incidence path)).map =
    (SeamPath.Transport.ofPath (SeamBank.ofMatching original maps positive) path).map := by
  rewrite [(SeamPath.Transport.ofPath _ _).map_eq, (SeamPath.Transport.ofPath _ _).map_eq]
  induction path with
  | nil corner => rfl
  | cons crossing tail retained =>
      rewrite [matrix_cons incidence original saved maps positive crossing tail, retained, agreement crossing]
      rfl

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
