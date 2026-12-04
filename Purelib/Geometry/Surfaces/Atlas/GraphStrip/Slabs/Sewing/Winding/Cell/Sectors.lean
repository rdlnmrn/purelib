module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Cell
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Fan
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Reversal
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Subdivision
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Original sector subdivision under the two directed cell diagonals -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning (sectorTurn)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  (jets : EdgeJetBank layout) (cell : layout.CellOccurrence)

local notation "side" => (Sewing.cellSide layout (Sigma.fst cell) (Sigma.snd cell))
local notation "diag" => (Sewing.cellDiagonal layout (Sigma.fst cell) (Sigma.snd cell))

/-- The original outer sides and both directed diagonals keep their actual face successors. -/
private theorem cellSuccessors :
    (side 0).next = side 1 ∧ (side 1).next = diag false ∧
      (side 2).next = side 3 ∧ (side 3).next = diag true ∧
      (diag false).next = side 0 ∧ (diag true).next = side 2 := by
  have codes := layout.cellSides_eq cell.1 cell.2
  let first : FaceOccurrence layout.banks := ⟨cell.1, cell.2.castAdd _⟩
  let last : FaceOccurrence layout.banks := ⟨cell.1, cell.2.natAdd _⟩
  change [side 0, side 1, side 2, side 3] =
    [layout.corner first 0, layout.corner first 1, layout.corner last 1, layout.corner last 2] at codes
  have s0 := (List.cons.inj codes).1
  have tail0 := (List.cons.inj codes).2
  have s1 := (List.cons.inj tail0).1
  have tail1 := (List.cons.inj tail0).2
  have s2 := (List.cons.inj tail1).1
  have s3 := (List.cons.inj (List.cons.inj tail1).2).1
  rw [s0, s1, s2, s3, layout.cellDiagonal_false, layout.cellDiagonal_true]
  simp only [layout.corner_next]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Opposite clocks identify each intermediate ray on the original diagonal. -/
private theorem diagonalRays :
    jets.backwardsDirection jets.backwardsVelocity_ne (side 0) =
      jets.outgoingDirection jets.outgoingVelocity_ne (diag true) ∧
    jets.backwardsDirection jets.backwardsVelocity_ne (side 2) =
      jets.outgoingDirection jets.outgoingVelocity_ne (diag false) := by
  obtain ⟨_, _, _, _, first, last⟩ := cellSuccessors (layout := layout) cell
  let a := jets.atCorner (diag false)
  let b := jets.atCorner (diag true)
  have r0 := Preparation.cellDiagonal_tangent_reverse cell.1 cell.2 a b 0 (by decide +kernel) (by decide +kernel)
  have r1 := Preparation.cellDiagonal_tangent_reverse cell.1 cell.2 a b 1 (by decide +kernel) (by decide +kernel)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel] at r0
  rw [show (1 : Rational) - 1 = 0 by decide +kernel] at r1
  constructor
  · rw [← first]
    apply Direction.ext
    change Direction.normalizedPair (jets.backwardsVelocity (diag false).next) =
      Direction.normalizedPair (jets.outgoingVelocity (diag true))
    apply congrArg Direction.normalizedPair
    rw [backwardsVelocity, Corner.previous_next]
    exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) r0).symm
  · rw [← last]
    apply Direction.ext
    change Direction.normalizedPair (jets.backwardsVelocity (diag true).next) =
      Direction.normalizedPair (jets.outgoingVelocity (diag false))
    apply congrArg Direction.normalizedPair
    rw [backwardsVelocity, Corner.previous_next]
    change (⟨-(b.first.tangent 1).re, -(b.first.tangent 1).im⟩ : Pair Rational 1) =
      ⟨(a.first.tangent 0).re, (a.first.tangent 0).im⟩
    rw [r1]
    apply Pair.ext
    · change -(-(a.first.tangent 0).re) = _
      ring1
    · change -(-(a.first.tangent 0).im) = _
      ring1

/-- Group actual corner positions by their physical vertex, retaining both subdivisions of the same diagonal. -/
private def cellSectors (layout : Sewing strips cuts points) (cell : layout.CellOccurrence) :
    Boundary.Index → List (Corner layout.triangulation) :=
  fun index =>
    if index.val = 0 then [layout.cellSide cell.1 cell.2 1]
    else if index.val = 1 then [layout.cellSide cell.1 cell.2 2, layout.cellDiagonal cell.1 cell.2 false]
    else if index.val = 2 then [layout.cellSide cell.1 cell.2 3]
    else [layout.cellSide cell.1 cell.2 0, layout.cellDiagonal cell.1 cell.2 true]

/-- The grouped angle sectors retain all six original occurrences with their original multiplicities. -/
private theorem cellSectors_permutation :
    List.Perm ((List.ofFn fun index : Boundary.Index => index).flatMap (cellSectors layout cell))
      (layout.cellCorners cell) := by
  change List.Perm [side 1, side 2, diag false, side 3, side 0, diag true]
    [side 0, side 1, side 2, side 3, diag false, diag true]
  have swapped : List.Perm [side 1, side 2, diag false, side 3, side 0, diag true]
      [side 1, side 2, side 3, diag false, side 0, diag true] := .cons _ (.cons _ (.swap _ _ _))
  have moved := Permutation.move_head (side 0) [side 1, side 2, side 3, diag false] [diag true]
  exact swapped.trans moved.symm

/-- One original cell corner complements the sum of its original interior triangle sectors. -/
private theorem cellCorner_sectors (turn : Boundary.Index → Lifted 1)
    (angles : ∀ index : Boundary.Index,
      let positive : (0 : Rational) < 1 := by decide +kernel
      let outgoing := jets.outgoingDirection jets.outgoingVelocity_ne (side (Boundary.next index))
      let backwards := jets.backwardsDirection jets.backwardsVelocity_ne (side index).next
      0 < Direction.cross outgoing backwards ∧
        turn index = Lifted.compose (Lifted.halfTurn positive)
          (Lifted.positiveTurn positive (Direction.multiply positive outgoing.conjugate backwards)).inverse)
    (index : Boundary.Index) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    turn index = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.sum positive jets.nativeSector (cellSectors layout cell index)).inverse := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let out := jets.outgoingDirection jets.outgoingVelocity_ne
  let back := jets.backwardsDirection jets.backwardsVelocity_ne
  let rel := fun (a b : Direction 1) => Direction.multiply positive a.conjugate b
  have read := angles index
  dsimp only at read
  obtain ⟨step0, step1, step2, step3, _, _⟩ := cellSuccessors (layout := layout) cell
  obtain ⟨diag0, diag2⟩ := diagonalRays jets cell
  change back (side 0) = out (diag true) at diag0
  change back (side 2) = out (diag false) at diag2
  have alternatives : ∀ index : Boundary.Index, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    by decide +kernel
  rcases alternatives index with rfl | rfl | rfl | rfl
  · rw [Boundary.next_zero] at read
    change _ = Lifted.compose (Lifted.halfTurn positive) (Lifted.sum positive jets.nativeSector [side 1]).inverse
    rw [Lifted.sum_singleton]
    have result := read.2
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.positiveTurn positive (rel (out (side 1)) (back (side 0).next))).inverse at result
    rw [step0] at result
    exact result
  · rw [Boundary.next_one] at read
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.sum positive jets.nativeSector [side 2, diag false]).inverse
    have result := read.2
    have outside := read.1
    change 0 < Direction.cross (out (side 2)) (back (side 1).next) at outside
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.positiveTurn positive (rel (out (side 2)) (back (side 1).next))).inverse at result
    rw [step1] at result outside
    have before : 0 < Direction.cross (out (side 2)) (out (diag false)) := by
      rw [← diag2]
      exact jets.directions_proper (side 2)
    have joined := Lifted.subdivide_sector positive (out (side 2)) (out (diag false)) (back (diag false))
      before (jets.directions_proper (diag false)) outside
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.compose (jets.nativeSector (side 2)) (Lifted.sum positive jets.nativeSector [diag false])).inverse
    rw [Lifted.sum_singleton]
    have split : Lifted.compose (jets.nativeSector (side 2)) (jets.nativeSector (diag false)) =
        Lifted.positiveTurn positive (rel (out (side 2)) (back (diag false))) := by
      change Lifted.compose (Lifted.positiveTurn positive (rel (out (side 2)) (back (side 2))))
        (Lifted.positiveTurn positive (rel (out (diag false)) (back (diag false)))) = _
      rw [diag2]
      exact joined
    rw [split]
    exact result
  · rw [Boundary.next_two] at read
    change _ = Lifted.compose (Lifted.halfTurn positive) (Lifted.sum positive jets.nativeSector [side 3]).inverse
    rw [Lifted.sum_singleton]
    have result := read.2
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.positiveTurn positive (rel (out (side 3)) (back (side 2).next))).inverse at result
    rw [step2] at result
    exact result
  · rw [Boundary.next_three] at read
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.sum positive jets.nativeSector [side 0, diag true]).inverse
    have result := read.2
    have outside := read.1
    change 0 < Direction.cross (out (side 0)) (back (side 3).next) at outside
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.positiveTurn positive (rel (out (side 0)) (back (side 3).next))).inverse at result
    rw [step3] at result outside
    have before : 0 < Direction.cross (out (side 0)) (out (diag true)) := by
      rw [← diag0]
      exact jets.directions_proper (side 0)
    have joined := Lifted.subdivide_sector positive (out (side 0)) (out (diag true)) (back (diag true))
      before (jets.directions_proper (diag true)) outside
    change _ = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.compose (jets.nativeSector (side 0)) (Lifted.sum positive jets.nativeSector [diag true])).inverse
    rw [Lifted.sum_singleton]
    have split : Lifted.compose (jets.nativeSector (side 0)) (jets.nativeSector (diag true)) =
        Lifted.positiveTurn positive (rel (out (side 0)) (back (diag true))) := by
      change Lifted.compose (Lifted.positiveTurn positive (rel (out (side 0)) (back (side 0))))
        (Lifted.positiveTurn positive (rel (out (diag true)) (back (diag true)))) = _
      rw [diag0]
      exact joined
    rw [split]
    exact result

/-- The exact smooth turns of one original strip cell equal its triangular sectors minus one full turn.

The two diagonal subdivisions leave the corresponding original physical
vertex angles unchanged. The four original corner scans contribute four
half-turn complements. Removing them from the complete cell boundary
winding gives the smooth turn formula.
-/
public theorem nativeCell_side_excess
    (sides : ∀ corner, Comparison (jets.atCorner corner).tangentSource.edge 1) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun corner => (sides corner).traversal.turn) (List.ofFn side) =
      Lifted.compose (Lifted.sum positive jets.nativeSector (layout.cellCorners cell))
        (Lifted.fullTurn positive).inverse := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let order := List.ofFn fun index : Boundary.Index => index
  let all := layout.cellCorners cell
  let half := Lifted.halfTurn positive
  let full := Lifted.fullTurn positive
  let opening := Lifted.sum positive jets.nativeSector all
  let read := fun index => (cellCornerScan cell index).traversal.turn
  let smooth := Lifted.sum positive (fun corner => (sides corner).traversal.turn) (List.ofFn side)
  let sectors := fun index => Lifted.sum positive jets.nativeSector (cellSectors layout cell index)
  have original := Lifted.sum_congr positive order read (fun index => Lifted.compose half (sectors index).inverse)
    (fun index _ => cellCorner_sectors jets cell read (jets.nativeCell_corner cell) index)
  have angle := original.trans (Lifted.sum_half_complements positive sectors order)
  have length : order.length = 4 := OfFn.Basic.length_ofFn
  have double : Lifted.naturalMultiple half 2 = full := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Lifted.naturalMultiple_add, Lifted.naturalMultiple_one,
      Lifted.halfTurn_compose]
  have four : Lifted.naturalMultiple half 4 = Lifted.compose full full := by
    rw [show (4 : Nat) = 2 + 2 from rfl, Lifted.naturalMultiple_add, double]
  have flattening := (Lifted.sum_flatMap positive jets.nativeSector (cellSectors layout cell) order).symm
  have grouped := flattening.trans (Lifted.sum_permutation positive jets.nativeSector
    (cellSectors_permutation (layout := layout) cell))
  change Lifted.sum positive read order =
    Lifted.compose (Lifted.naturalMultiple half order.length) (Lifted.sum positive sectors order).inverse at angle
  rw [length, four, grouped] at angle
  have whole := jets.nativeCell_turns cell sides
  change Lifted.compose smooth (Lifted.sum positive read order) = full at whole
  rw [angle] at whole
  apply Lifted.compose_right_cancel smooth (Lifted.compose opening full.inverse)
    (Lifted.compose (Lifted.compose full full) opening.inverse)
  refine whole.trans ?_
  symm
  rw [Lifted.compose_comm (Lifted.compose full full) opening.inverse, Lifted.compose_interchange,
    Lifted.compose_inverse opening, Lifted.zero_compose, ← Lifted.compose_assoc,
    Lifted.inverse_compose full, Lifted.zero_compose]

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJetBank
