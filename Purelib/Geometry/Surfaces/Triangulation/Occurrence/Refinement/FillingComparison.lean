module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.FillingTurn

/-! # Supplied filling turns under occurrence refinement

The comparison uses each supplied star's own order and the retained local
corner splits, including the ordered correction fillings.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder OccurrenceIncidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (incoming outgoing oldVertexOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}
  (incidence : OccurrenceIncidence gluing) (orders : Fin vertexCount → LinkOrder owner)
  (links : ∀ index, incidence.VertexLink index (orders index))
  (original : Matching incidence inputs) (saved : Locals original.bank) (positive : 0 < parameter)
  (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
  (factorPositive : ∀ index, 0 < (maps.get index).factor)

/-- The expanded order of any supplied original link has the same lifted contribution.

The target corner contributions are paired using the saved local split for
each original corner. No equality with the separately retained order is used.
-/
theorem suppliedOrder_turn (order : LinkOrder owner) :
    vertexContribution (realization incidence orders links original saved).bank
      (oldVertexOrder incidence order) positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive =
    vertexContribution original.bank order positive maps factorPositive := by
  let target := Occurrence.corner (realization incidence orders links original saved).bank positive
    (commonParameter incidence orders links original saved positive maps factorPositive).maps
    (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
  let source := Occurrence.corner original.bank positive maps factorPositive
  have sums : Lifted.sum positive target
      (order.corners.flatMap fun corner => [incoming incidence corner, outgoing incidence corner]) =
      Lifted.sum positive source order.corners := by
    rewrite [Lifted.sum_flatMap]
    apply Lifted.sum_congr
    intro corner _
    change Lifted.compose (target (incoming incidence corner))
      (Lifted.compose (target (outgoing incidence corner)) (Lifted.zero positive)) = source corner
    rewrite [Lifted.compose_zero, Lifted.compose_comm]
    exact corner_split_common incidence orders links original saved positive maps factorPositive corner
  unfold vertexContribution
  change Lifted.compose (if order.closed then Lifted.fullTurn positive else Lifted.halfTurn positive)
    (Lifted.sum positive target
      (order.corners.flatMap fun corner => [incoming incidence corner, outgoing incidence corner])).inverse = _
  rewrite [sums]
  rfl

/-- Transporting any supplied filling preserves its complete lifted turn.

The induction follows the original constructors. Each star uses its own
expanded order and its actual refined-path correction, whose turn is zero.
-/
theorem liftFilling_turn
    (sourceBank : SeamBank original (fun face => maps.get face) factorPositive)
    (targetBase midpointBase sourceBase : Direction parameter)
    {base : Fin (remaining + 1)} {word : Word incidence base base}
    (filling : Filling (positive := positive) sourceBank word) :
    (liftFilling incidence orders links original saved positive maps factorPositive sourceBank
      targetBase midpointBase sourceBase filling).turn = filling.turn := by
  induction filling with
  | empty base =>
    rewrite [Filling.turn_eq, liftFilling_empty_starReadings]
    rfl
  | retrace route =>
    rewrite [Filling.turn_eq, liftFilling_retrace_starReadings]
    rfl
  | star link closed star =>
    rewrite [Filling.turn_eq, liftFilling_starReadings, oldStarLift_starReadings,
      Lifted.sum_append, Lifted.sum_singleton, ← Filling.turn_eq,
      refinedPathCorrection_turn, Lifted.compose_zero, Filling.star_turn]
    exact suppliedOrder_turn incidence orders links original saved positive maps factorPositive _
  | append before after first last =>
    rewrite [Filling.turn_eq, liftFilling_append_starReadings, Lifted.sum_append,
      ← Filling.turn_eq, ← Filling.turn_eq, first, last]
    rfl
  | reverse retained same =>
    have reads := liftFilling_reverse_starReadings incidence orders links original saved positive maps
      factorPositive sourceBank targetBase midpointBase sourceBase retained
    have compared := (Filling.turn_eq (liftFilling incidence orders links original saved positive maps
      factorPositive sourceBank targetBase midpointBase sourceBase (.reverse retained))).trans
        ((congrArg _ reads).trans (Filling.turn_eq (.reverse (liftFilling incidence orders links original saved
          positive maps factorPositive sourceBank targetBase midpointBase sourceBase retained))).symm)
    exact compared.trans (congrArg Lifted.inverse same)
  | whisker route retained same =>
    rewrite [Filling.turn_eq, liftFilling_whisker_starReadings, ← Filling.turn_eq]
    exact same
  | boundary retained relation same =>
    rewrite [Filling.turn_eq, liftFilling_boundary_starReadings, ← Filling.turn_eq]
    exact same

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
