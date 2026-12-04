module

import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap.Increasing
import Purelib.Examples.RationalFunctions.ReversingChart
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Increasing mapped overlaps on two adjacent original boxes. -/

namespace TestPurelib.Integration.Partition.IncreasingOverlap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
open Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
open Purelib.Examples.RationalFunctions.ReversingChart

/-- The increasing horizontal and vertical coordinate maps. -/
private def horizontal (x : Rational) : Rational := x + x
private def vertical (y : Rational) : Rational := y + 1

/-- The ordered image of an original source box under both coordinate maps. -/
private def image (source : Box) : Box :=
  ⟨horizontal source.xLower, horizontal source.xUpper,
    vertical source.yLower, vertical source.yUpper,
    Arithmetic.add_le_add_direct source.x_valid source.x_valid,
    Arithmetic.add_le_add_direct source.y_valid (Basic.le_refl _)⟩

/-- The actual mapped list retains every original source occurrence in order. -/
private theorem aligned (source : List Box) :
    List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper)
      source (source.map image) := by
  induction source with
  | nil => exact .nil
  | cons first rest ih => exact .cons ⟨rfl, rfl, rfl, rfl⟩ ih

/-- Original adjacent lower quadrants of the retained rectangle. -/
private def left : Box := child box false false
private def right : Box := child box true false

/-- The map changes both coordinates and preserves the shared source edge. -/
example : horizontal 1 = 2 ∧ vertical 1 = 2 ∧
    (image left).xUpper = (image right).xLower ∧
    (image left).yLower = 1 ∧ (image right).yUpper = 2 := by
  decide +kernel

/-- Adjacent image roots meet at a zero-content frontier. -/
example : content (image left) (image right) = 0 := by
  decide +kernel

/-- Each independently selected target frontier receives the actual image margins. -/
private theorem frontier (source : Box) (sourceDepth targetDepth : Nat) :
    let images := (cells sourceDepth source).map image
    let target := cells targetDepth (image source)
    (∀ piece ∈ images, sumCells (content piece) target = Content.boxContent piece) ∧
      (∀ piece ∈ target, sumCells (fun observed => content observed piece) images = Content.boxContent piece) := by
  apply mapped_increasing_frontier_weights sourceDepth targetDepth source (image source)
    horizontal vertical (cells sourceDepth source) _ _ rfl rfl (aligned _) ⟨rfl, rfl, rfl, rfl⟩
  apply increasing_images_refine sourceDepth source (image source) horizontal vertical
    (cells sourceDepth source) _ rfl (aligned _) ⟨rfl, rfl, rfl, rfl⟩
  · intro a b _ ab _
    exact Arithmetic.add_le_add_direct ab ab
  · intro a b _ ab _
    exact Arithmetic.add_le_add_direct ab (Basic.le_refl _)

/-- Unequal source and target depths are supported on each original adjacent box. -/
example :
    (∀ piece ∈ (cells 1 left).map image,
      sumCells (content piece) (cells 2 (image left)) = Content.boxContent piece) ∧
    (∀ piece ∈ cells 0 (image right),
      sumCells (fun observed => content observed piece) ((cells 2 right).map image) = Content.boxContent piece) := by
  exact ⟨(frontier left 1 2).1, (frontier right 2 0).2⟩

end TestPurelib.Integration.Partition.IncreasingOverlap
