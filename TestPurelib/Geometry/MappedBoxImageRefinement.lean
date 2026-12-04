module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! Original mapped-box refinements and independent target observations. -/

namespace TestPurelib.Geometry.MappedBoxImageRefinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Plane.Metric.Curvature.Values
open Purelib.Examples.RationalFunctions.MappedBoxSewing
open Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison

/-- Refine the original physical source bank without changing its retained cell owner. -/
private def source (cell : Fin 2) (depth : Nat) :=
  Area.Bank.On.refine (source_admitted cell) (local_bounds cell).2 depth (physical cell)

/-- The actual saved source samples retain the original ordered dyadic word. -/
private theorem source_boxes (cell : Fin 2) (depth : Nat) :
    (source cell depth).bank.samples.map Area.Sample.box = PreparedBoxPartitions.cells depth box := by
  unfold source
  have actual := Area.Bank.On.refine_boxes (source_admitted cell) (local_bounds cell).2 depth (physical cell)
  rewrite [physical_boxes cell] at actual
  change _ = PreparedBoxPartitions.cells depth box ++ [] at actual
  exact actual.trans (Append.append_nil _)

/-- The independently saved first target request has its own ordered refinement depth. -/
private theorem target_first_boxes (cell : Fin 2) :
    (Target.firstRequest cell).last.val.bank.samples.map Area.Sample.box =
      PreparedBoxPartitions.cells (Target.firstRequest cell).steps (imageBox cell) := by
  have actual := (Target.firstRequest cell).boxes
  change (Target.firstRequest cell).last.val.bank.samples.map Area.Sample.box =
    ((Target.physical cell).bank.samples.map Area.Sample.box).flatMap
      (PreparedBoxPartitions.cells (Target.firstRequest cell).steps) at actual
  rewrite [Target.physical_boxes cell] at actual
  change _ = PreparedBoxPartitions.cells (Target.firstRequest cell).steps (imageBox cell) ++ [] at actual
  exact actual.trans (Append.append_nil _)

/-- The later target word keeps the independently accumulated target step count. -/
private theorem target_later_boxes (cell : Fin 2) :
    (Target.laterRequest cell).last.val.bank.samples.map Area.Sample.box =
      PreparedBoxPartitions.cells ((Target.firstRequest cell).steps + (Target.laterRequest cell).steps)
        (imageBox cell) :=
  (Target.laterRequest cell).boxes_of_cells (Target.firstRequest cell).steps (target_first_boxes cell)

/-- Select the same bounded original source sample at its retained list position. -/
private def sample (cell : Fin 2) (depth : Nat) (index : Fin (source cell depth).bank.samples.length) :=
  (source cell depth).bank.samples[index.val]'index.isLt

/-- The selected original sample's own box refines its original whole source. -/
private theorem sample_refines (cell : Fin 2) (depth : Nat)
    (index : Fin (source cell depth).bank.samples.length) : (sample cell depth index).box.Refines box := by
  apply PreparedBoxPartitions.cells_refine depth box
  rewrite [← source_boxes cell depth]
  exact Map.mem_map_of_mem (List.getElem_mem index.isLt)

/-- Retain the actual source sample and its own endpoint image in the same list position. -/
private def pairs (cell : Fin 2) (depth : Nat) :=
  List.ofFn fun index : Fin (source cell depth).bank.samples.length =>
    (sample cell depth index, imageSubbox cell (sample cell depth index).box (sample_refines cell depth index))

/-- The paired word reads the original source samples in their original order and multiplicities. -/
example (cell : Fin 2) (depth : Nat) : (pairs cell depth).map Prod.fst = (source cell depth).bank.samples := by
  change (List.ofFn (fun index : Fin (source cell depth).bank.samples.length =>
    (sample cell depth index, imageSubbox cell (sample cell depth index).box (sample_refines cell depth index)))).map
      Prod.fst = _
  rewrite [OfFn.Basic.map_ofFn]
  exact OfFn.Basic.ofFn_getElem _

/-- Pointwise original coordinate alignment preserves an entire finite indexed word. -/
private theorem aligned_ofFn {size : Nat} (cell : Fin 2) (sources images : Fin size → Box)
    (aligned : ∀ index, (images index).xLower = mapAbscissa cell (sources index).xLower ∧
      (images index).xUpper = mapAbscissa cell (sources index).xUpper ∧
      (images index).yLower = (sources index).yLower ∧ (images index).yUpper = (sources index).yUpper) :
    List.Forall₂ (fun first last : Box => last.xLower = mapAbscissa cell first.xLower ∧
      last.xUpper = mapAbscissa cell first.xUpper ∧ last.yLower = first.yLower ∧ last.yUpper = first.yUpper)
      (List.ofFn sources) (List.ofFn images) := by
  induction size with
  | zero => exact .nil
  | succ size inductionHypothesis =>
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
      exact .cons (aligned 0) (inductionHypothesis _ _ (fun index => aligned index.succ))

/-- The actual paired source and image words retain increasing endpoint alignment in occurrence order. -/
example (cell : Fin 2) (depth : Nat) :
    List.Forall₂ (fun first last : Box => last.xLower = mapAbscissa cell first.xLower ∧
      last.xUpper = mapAbscissa cell first.xUpper ∧ last.yLower = first.yLower ∧ last.yUpper = first.yUpper)
      ((pairs cell depth).map (fun pair => pair.1.box)) ((pairs cell depth).map Prod.snd) := by
  change List.Forall₂ _
    ((List.ofFn (fun index : Fin (source cell depth).bank.samples.length =>
      (sample cell depth index, imageSubbox cell (sample cell depth index).box (sample_refines cell depth index)))).map
        (fun pair => pair.1.box))
    ((List.ofFn (fun index : Fin (source cell depth).bank.samples.length =>
      (sample cell depth index, imageSubbox cell (sample cell depth index).box (sample_refines cell depth index)))).map
        Prod.snd)
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
  exact aligned_ofFn cell _ _ (fun index => imageSubbox_coordinates cell _ (sample_refines cell depth index))

/-- Both genuine source cells support their own image secants and actual signed Jacobians. -/
example (cell : Fin 2) (depth : Nat) (index : Fin (source cell depth).bank.samples.length)
    (point : Canonical) (inside : (sample cell depth index).box.Contains point) :
    0 < (1 : Rational) / ((1 + (sample cell depth index).box.xLower) *
        (1 + (sample cell depth index).box.xUpper)) ∧
    -(2 * (sample cell depth index).box.widthX) ≤
        1 / ((1 + (sample cell depth index).box.xLower) * (1 + (sample cell depth index).box.xUpper)) -
          (expressions.get cell).determinant.eval (Purelib.Geometry.Plane.Point.environment ⟨point.re, point.im⟩) ∧
    1 / ((1 + (sample cell depth index).box.xLower) * (1 + (sample cell depth index).box.xUpper)) -
        (expressions.get cell).determinant.eval (Purelib.Geometry.Plane.Point.environment ⟨point.re, point.im⟩) ≤
      2 * (sample cell depth index).box.widthX :=
  ⟨imageSubbox_secant_positive _ (sample_refines cell depth index),
    imageSubbox_secant_error cell _ (sample_refines cell depth index) point inside⟩

/-- The image content uses the exact weight cache of the same retained source sample. -/
example (cell : Fin 2) (depth : Nat) (index : Fin (source cell depth).bank.samples.length) :
    Content.boxContent (imageSubbox cell (sample cell depth index).box (sample_refines cell depth index)) =
      (1 / ((1 + (sample cell depth index).box.xLower) * (1 + (sample cell depth index).box.xUpper))) *
        (sample cell depth index).weight := by
  rewrite [(sample cell depth index).weight_original]
  exact (imageSubbox_content cell _ (sample_refines cell depth index)).trans (by ring1)

/-- The actual source occurrence supplies the original map domain, positive Jacobian, and image membership. -/
example (cell : Fin 2) (depth : Nat) (index : Fin (source cell depth).bank.samples.length)
    (point : Canonical) (inside : (sample cell depth index).box.Contains point) :=
  imageSubbox_admitted cell _ (sample_refines cell depth index) point inside

example (cell : Fin 2) (depth : Nat) (index : Fin (source cell depth).bank.samples.length)
    (point : Canonical) (inside : (sample cell depth index).box.Contains point) :=
  imageSubbox_contains cell _ (sample_refines cell depth index) point inside

/-- Both original source banks retain exact image content at every saved occurrence. -/
example (depth : Nat) (index : Fin (source 0 depth).bank.samples.length) :=
  imageSubbox_content 0 (sample 0 depth index).box (sample_refines 0 depth index)

example (depth : Nat) (index : Fin (source 1 depth).bank.samples.length) :=
  imageSubbox_content 1 (sample 1 depth index).box (sample_refines 1 depth index)

/-- The source and target depths remain independently determined by their actual procedures. -/
example (depth : Nat) :
    (source 0 depth).bank.samples.map Area.Sample.box = PreparedBoxPartitions.cells depth box ∧
    (Target.laterRequest 0).last.val.bank.samples.map Area.Sample.box =
      PreparedBoxPartitions.cells ((Target.firstRequest 0).steps + (Target.laterRequest 0).steps) (imageBox 0) :=
  ⟨source_boxes 0 depth, target_later_boxes 0⟩

example (depth : Nat) :
    (source 1 depth).bank.samples.map Area.Sample.box = PreparedBoxPartitions.cells depth box ∧
    (Target.laterRequest 1).last.val.bank.samples.map Area.Sample.box =
      PreparedBoxPartitions.cells ((Target.firstRequest 1).steps + (Target.laterRequest 1).steps) (imageBox 1) :=
  ⟨source_boxes 1 depth, target_later_boxes 1⟩

/-- Positive overlap with an independently saved target sample has the original source inverse witness. -/
example (cell : Fin 2) (depth : Nat) (index : Fin (source cell depth).bank.samples.length)
    (targetIndex : Fin (Target.laterRequest cell).last.val.bank.samples.length)
    (positive : 0 < PreparedRectangleOverlap.content
      (imageSubbox cell (sample cell depth index).box (sample_refines cell depth index))
      ((Target.laterRequest cell).last.val.bank.samples[targetIndex.val]'targetIndex.isLt).box) :=
  overlap_preimage cell (sample cell depth index).box
    ((Target.laterRequest cell).last.val.bank.samples[targetIndex.val]'targetIndex.isLt).box
    (sample_refines cell depth index) positive

/-- The independent later target request retains its own original paid step count and ordered boxes. -/
example (cell : Fin 2) := (Target.laterRequest cell).boxes

end TestPurelib.Geometry.MappedBoxImageRefinement
