module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Port.Edge
public import Purelib.Geometry.Space.Edge.Transverse
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The directed transverse sector of each original tetrahedron around a signed edge -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence.EdgeSupport

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition (transposition transposition_forward swapIndices_left swapIndices_of_ne)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Edge (Transverse cyclic)
open Purelib.Geometry.Space.Tetrahedron (referenceDeterminant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {box : Box} {partition : Partition box} {original : PortOccurrence partition}
  {labels : Index partition → Fin 4 → Bool}

/-- The actual original negative endpoint is the common transverse origin. -/
public def origin (support : EdgeSupport original labels) : Vector3 Rational :=
  vertices partition original.cell support.negative

/-- Orient the original spatial edge from its negative to its positive sampled endpoint. -/
public def edge (support : EdgeSupport original labels) : Vector3 Rational :=
  support.origin.displacement (vertices partition original.cell support.positive)

/-- An incident cell retains both original endpoints in its checked intersection with the source cell. -/
@[expose] public def Incident (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (cell : Index partition) : Prop :=
  (faces original.cell cell).shared support.negative = true ∧
    (faces original.cell cell).shared support.positive = true

/-- Decide the two exact original common-face vertex flags. -/
public instance (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (cell : Index partition) : Decidable (support.Incident faces cell) :=
  inferInstanceAs (Decidable ((faces original.cell cell).shared support.negative = true ∧
    (faces original.cell cell).shared support.positive = true))

/-- Move the two distinct original edge vertices to slots zero and one by two transpositions. -/
private def edgeFirst (negative positive : Fin 4) (different : negative ≠ positive) :
    { order : Bijection 4 4 // order.forward 0 = negative ∧ order.forward 1 = positive } := by
  let first := transposition 0 negative
  have readsFirst : first.forward 0 = negative := (transposition_forward 0 negative 0).trans (swapIndices_left _ _)
  let location := first.backward positive
  have away : (0 : Fin 4) ≠ location := by
    intro same
    apply different
    exact readsFirst.symm.trans ((congrArg first.forward same).trans (first.forward_backward positive))
  let second := transposition 1 location
  refine ⟨first.comp second, ?_, ?_⟩
  · rw [Bijection.comp_forward]
    have unchanged : second.forward 0 = 0 :=
      (transposition_forward 1 location 0).trans (swapIndices_of_ne (by decide +kernel) away)
    exact (congrArg first.forward unchanged).trans readsFirst
  · rw [Bijection.comp_forward]
    have moved : second.forward 1 = location := (transposition_forward 1 location 1).trans (swapIndices_left _ _)
    exact (congrArg first.forward moved).trans (first.forward_backward positive)

set_option genInjectivity false in
/-- The actual two original edge slots and two remaining facet slots of an incident tetrahedron. -/
public structure IncidentCell (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (cell : Index partition) where
  /-- Both original endpoint vertices are present in the checked intersection. -/
  included : support.Incident faces cell
  /-- The original index order places the edge first and retains both other vertices. -/
  order : Bijection 4 4
  /-- The first original edge slot is the matched negative vertex. -/
  negative_read : order.forward 0 = (faces original.cell cell).order.forward support.negative
  /-- The second original edge slot is the matched positive vertex. -/
  positive_read : order.forward 1 = (faces original.cell cell).order.forward support.positive

namespace IncidentCell

variable {support : EdgeSupport original labels} {faces : CheckedFaces partition} {cell : Index partition}

/-- Construct the actual original order from the admitted intersection. -/
private def build (support : EdgeSupport original labels) (faces : CheckedFaces partition) (cell : Index partition)
    (included : support.Incident faces cell) : IncidentCell support faces cell := by
  let face := faces original.cell cell
  have distinct : face.order.forward support.negative ≠ face.order.forward support.positive := by
    intro same
    have slots := face.order.forward_injective same
    exact Bool.false_ne_true (support.negative_active.2.symm.trans
      ((congrArg (labels original.cell) slots).trans support.positive_active.2))
  let order := edgeFirst (face.order.forward support.negative) (face.order.forward support.positive) distinct
  exact ⟨included, order.val, order.property.1, order.property.2⟩

/-- The first incident slot has exactly the original negative spatial endpoint. -/
public theorem negative_position (saved : IncidentCell support faces cell) :
    vertices partition cell (saved.order.forward 0) = support.origin := by
  rw [saved.negative_read]
  exact ((faces original.cell cell).vertex_eq support.negative saved.included.1).symm

/-- The second incident slot has exactly the original positive spatial endpoint. -/
public theorem positive_position (saved : IncidentCell support faces cell) :
    vertices partition cell (saved.order.forward 1) = vertices partition original.cell support.positive := by
  rw [saved.positive_read]
  exact ((faces original.cell cell).vertex_eq support.positive saved.included.2).symm

/-- Read one of the two exact off-edge vertex slots in the selected orientation. -/
public def flank (saved : IncidentCell support faces cell) (flipped exit : Bool) : Fin 4 :=
  saved.order.forward (if exit = flipped then 2 else 3)

/-- The transverse ray uses the actual original off-edge vertex on this facet. -/
@[expose] public def ray (saved : IncidentCell support faces cell) (chart : Transverse support.edge)
    (flipped exit : Bool) : Pair Rational 1 :=
  chart.project (support.origin.displacement (vertices partition cell (saved.flank flipped exit)))

/-- The signed transverse area evaluates the exact two original facet rays. -/
@[expose] public def signedCross (saved : IncidentCell support faces cell) (chart : Transverse support.edge)
    (flipped : Bool) : Rational :=
  let entry := saved.ray chart flipped false
  let exit := saved.ray chart flipped true
  entry.re * exit.im - entry.im * exit.re

/-- The cross product reads the actual original tetrahedron determinant with positive transverse scaling. -/
public theorem signedCross_spatial (saved : IncidentCell support faces cell) (chart : Transverse support.edge)
    (flipped : Bool) :
    saved.signedCross chart flipped = (cyclic chart.axis support.edge).t ^ 2 *
      referenceDeterminant (vertices partition cell (saved.order.forward 0))
        (vertices partition cell (saved.order.forward 1))
        (vertices partition cell (saved.flank flipped false)) (vertices partition cell (saved.flank flipped true)) := by
  rw [saved.negative_position, saved.positive_position]
  exact chart.project_cross _ _

/-- Swapping the two original incident facets reverses their signed cross product. -/
private theorem signedCross_flip (saved : IncidentCell support faces cell) (chart : Transverse support.edge) :
    saved.signedCross chart true = -saved.signedCross chart false := by
  let first := chart.project (support.origin.displacement (vertices partition cell (saved.order.forward 2)))
  let last := chart.project (support.origin.displacement (vertices partition cell (saved.order.forward 3)))
  change last.re * first.im - last.im * first.re = -(first.re * last.im - first.im * last.re)
  ring1

end IncidentCell

set_option genInjectivity false in
/-- A positively oriented sector retains its two exact original triangular sides. -/
public structure Sector (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (chart : Transverse support.edge) (cell : Index partition) where
  /-- The actual original incident tetrahedron and its unchanged slots. -/
  original : IncidentCell support faces cell
  /-- Reverse the two remaining original vertices when needed for positive orientation. -/
  flipped : Bool
  /-- The original transverse sector goes positively from entry to exit. -/
  orientation : 0 < original.signedCross chart flipped

namespace Sector

variable {support : EdgeSupport original labels} {faces : CheckedFaces partition}
  {chart : Transverse support.edge} {cell : Index partition}

/-- The original outer vertex of the selected entry or exit facet. -/
public def flank (sector : Sector support faces chart cell) (exit : Bool) : Fin 4 :=
  sector.original.flank sector.flipped exit

/-- Normalize the actual original facet ray with the existing rational direction owner. -/
public def direction (sector : Sector support faces chart cell) (exit : Bool) : Direction 1 :=
  let nonzero := Transverse.positive_nonzero sector.orientation
  let proof : sector.original.ray chart sector.flipped exit ≠ 0 := by
    cases exit
    · exact nonzero.1
    · exact nonzero.2
  Direction.ofPair (sector.original.ray chart sector.flipped exit) proof

/-- A retained entry and exit have strictly positive orientation in the original ambient tetrahedron. -/
public theorem orientation_spatial (sector : Sector support faces chart cell) :
    0 < referenceDeterminant (vertices partition cell (sector.original.order.forward 0))
      (vertices partition cell (sector.original.order.forward 1))
      (vertices partition cell (sector.flank false)) (vertices partition cell (sector.flank true)) := by
  have cross := sector.orientation
  rw [sector.original.signedCross_spatial chart sector.flipped] at cross
  apply Arithmetic.lt_of_not_ge_direct
  intro nonpositive
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct nonpositive
    (Arithmetic.sq_nonneg_direct (cyclic chart.axis support.edge).t)
  rw [mul_zero] at scaled
  exact cross.not_ge scaled

/-- Its normalized directions retain the positive orientation of the original sector. -/
public theorem direction_cross_pos (sector : Sector support faces chart cell) :
    0 < Direction.cross (sector.direction false) (sector.direction true) :=
  Transverse.direction_cross_pos sector.orientation

end Sector

set_option genInjectivity false in
/-- The exact disposition of one original tetrahedron around the retained edge. -/
public inductive SectorCheck (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (chart : Transverse support.edge) (cell : Index partition) where
  /-- At least one original edge endpoint is absent from this cell. -/
  | offEdge (missing : ¬ support.Incident faces cell)
  /-- The actual transverse rays of this incident cell have zero cross product. -/
  | flat (attempt : IncidentCell support faces cell) (zero : attempt.signedCross chart false = 0)
  /-- The actual incident cell has a positive transverse sector. -/
  | sector (accepted : Sector support faces chart cell)

/-- Inspect an actual original incident cell and keep its directed sector or its exact obstruction. -/
public def inspectSector (support : EdgeSupport original labels) (faces : CheckedFaces partition)
    (chart : Transverse support.edge) (cell : Index partition) : SectorCheck support faces chart cell :=
  if included : support.Incident faces cell then
    let attempt := IncidentCell.build support faces cell included
    let cross := attempt.signedCross chart false
    if positive : 0 < cross then .sector ⟨attempt, false, positive⟩
    else if negative : cross < 0 then
      .sector ⟨attempt, true, (Arithmetic.neg_lt_neg_direct negative).trans_eq
        (attempt.signedCross_flip chart).symm⟩
    else .flat attempt (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive)
      (Arithmetic.le_of_not_gt_direct negative))
  else .offEdge included

end Purelib.Geometry.Space.Box.Partition.Tetrahedra.PortOccurrence.EdgeSupport
