module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Fold
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Original sewn edge sums grouped by their generated cells -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational}
variable (layout : Sewing strips cuts points) (read : Corner layout.triangulation → Rational)

/-- Sum the three original cyclic occurrences of an original indexed face. -/
private def faceReading (original : FaceOccurrence layout.banks) : Rational :=
  (List.ofFn fun position => read (layout.corner original position)).sum

/-- The globally indexed sum keeps exactly the original bank and local face readings. -/
private theorem cornerSum_eq_faces :
    ((Corner.faceBlocks layout.triangulation).map read).sum =
      (layout.occurrences.map (faceReading layout read)).sum := by
  unfold Corner.faceBlocks
  rw [flatMap_sum, OfFn.Basic.map_ofFn]
  have byIndex := congrArg (fun word : List (FaceOccurrence layout.banks) =>
    (word.map (faceReading layout read)).sum) (OfFn.Basic.ofFn_getElem layout.occurrences)
  change ((List.ofFn fun index : Fin layout.occurrences.length => layout.source index).map
    (faceReading layout read)).sum = _ at byIndex
  rw [OfFn.Basic.map_ofFn] at byIndex
  rw [← byIndex]
  apply congrArg List.sum
  apply OfFn.Basic.ofFn_congr
  intro index
  dsimp only [Function.comp_apply, Corner.faceEnumeration, faceReading]
  rw [OfFn.Basic.map_ofFn]
  apply congrArg List.sum
  apply OfFn.Basic.ofFn_congr
  intro position
  rw [layout.corner_eq, layout.faceIndex_source]
  rfl

/-- The directed side readback of one original cell retains all four original boundary occurrences. -/
private def sideReading (bank : Fin bankCount) (cell : (layout.banks bank).Cell) : Rational :=
  (List.ofFn fun side => read (layout.cellSide bank cell side)).sum

/-- The two original triangles of one rectangle account for its four sides and both diagonals. -/
private theorem cellReading_eq (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    faceReading layout read ⟨bank, cell.castAdd _⟩ + faceReading layout read ⟨bank, cell.natAdd _⟩ =
      sideReading layout read bank cell +
        (read (layout.cellDiagonal bank cell false) + read (layout.cellDiagonal bank cell true)) := by
  have sides := congrArg (fun corners : List (Corner layout.triangulation) => (corners.map read).sum)
    (layout.cellSides_eq bank cell)
  rw [OfFn.Basic.map_ofFn] at sides
  change sideReading layout read bank cell = _ at sides
  rw [sides, layout.cellDiagonal_false, layout.cellDiagonal_true]
  let first : FaceOccurrence layout.banks := ⟨bank, cell.castAdd _⟩
  let last : FaceOccurrence layout.banks := ⟨bank, cell.natAdd _⟩
  let a := read (layout.corner first 0)
  let b := read (layout.corner first 1)
  let c := read (layout.corner first 2)
  let d := read (layout.corner last 0)
  let e := read (layout.corner last 1)
  let f := read (layout.corner last 2)
  change (a + (b + (c + 0))) + (d + (e + (f + 0))) = (a + (b + (e + (f + 0)))) + (c + d)
  ring1

/-- Each original bank can regroup its first and second triangle blocks by the original cell index. -/
private theorem bankReading_eq_cells (bank : Fin bankCount) :
    (List.ofFn fun face : (layout.banks bank).Face => faceReading layout read ⟨bank, face⟩).sum =
      (List.ofFn fun cell : (layout.banks bank).Cell =>
        sideReading layout read bank cell +
          (read (layout.cellDiagonal bank cell false) + read (layout.cellDiagonal bank cell true))).sum := by
  let first (cell : (layout.banks bank).Cell) := faceReading layout read ⟨bank, cell.castAdd _⟩
  let last (cell : (layout.banks bank).Cell) := faceReading layout read ⟨bank, cell.natAdd _⟩
  have split : (List.ofFn fun face : (layout.banks bank).Face => faceReading layout read ⟨bank, face⟩).sum =
      (List.ofFn first).sum + (List.ofFn last).sum := by
    rw [OfFn.Basic.ofFn_add, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
    rfl
  rw [split]
  have regrouped := sum_add first last (List.ofFn fun cell : (layout.banks bank).Cell => cell)
  simp only [OfFn.Basic.map_ofFn] at regrouped
  refine regrouped.symm.trans (congrArg List.sum (OfFn.Basic.ofFn_congr ?_))
  intro cell
  exact cellReading_eq layout read bank cell

/-- The actual sewn corner sum is the sum of all original cell sides and both directed diagonals.

Each row keeps its original bank and generated cell indices. Both diagonal
occurrences remain in the exact equality, even if finite tagged readings
of their reversed curves have a nonzero endpoint correction.
-/
public theorem cornerSum_eq_cells :
    ((Corner.faceBlocks layout.triangulation).map read).sum =
      (List.ofFn fun bank : Fin bankCount =>
        (List.ofFn fun cell : (layout.banks bank).Cell =>
          (List.ofFn fun side => read (layout.cellSide bank cell side)).sum +
            (read (layout.cellDiagonal bank cell false) + read (layout.cellDiagonal bank cell true))).sum).sum := by
  rw [cornerSum_eq_faces layout read, layout.occurrences_eq, faceOccurrences_eq_banks, flatMap_sum, OfFn.Basic.map_ofFn]
  apply congrArg List.sum
  apply OfFn.Basic.ofFn_congr
  intro bank
  dsimp only [Function.comp_apply]
  rw [OfFn.Basic.map_ofFn]
  exact bankReading_eq_cells layout read bank

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
