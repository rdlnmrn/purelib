module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Integration.Partition.Affine
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Compare actual graph chart tags and Cartesian tags by affine vertical fibres -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Partition.Affine (sourceParameter)

/-- The actual signed pullback of an independently specified physical density. -/
@[expose] public def densityPullback (strip : GraphStrip) (expressions : RationalMap.Expressions strip.forward)
    (density : Canonical → Rational) (tag : Canonical) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let image := strip.forward.eval point
  density ⟨image.x, image.y⟩ * expressions.determinant.eval (environment point)

/-- The actual native integrand reads the density on the corresponding original vertical affine fibre. -/
private theorem densityPullback_fibre {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (density : Canonical → Rational)
    (x t : Rational) (inside : strip.horizontal.Contains x) :
    let region : Cell := ⟨strip.lowerAt x, strip.upperAt x⟩
    densityPullback strip expressions density ⟨x, t⟩ =
      density ⟨x, sourceParameter region t⟩ * region.signedLength := by
  change density ⟨(strip.forward.eval ⟨x, t⟩).x, (strip.forward.eval ⟨x, t⟩).y⟩ *
    expressions.determinant.eval (environment ⟨x, t⟩) = _
  rw [forward_eval regular ⟨x, t⟩ inside, determinant_eval regular expressions ⟨x, t⟩ inside]
  have ordinate : strip.lowerAt x + t * (strip.upperAt x - strip.lowerAt x) =
      sourceParameter ⟨strip.lowerAt x, strip.upperAt x⟩ t := by
    dsimp only [sourceParameter]
    ring1
  change density ⟨x, strip.lowerAt x + t * (strip.upperAt x - strip.lowerAt x)⟩ *
    (strip.upperAt x - strip.lowerAt x) = _
  rw [ordinate]
  rfl

/-- The affine image of the actual coordinate cell preserves its ordered endpoint length factor. -/
private theorem affine_cell_length (region cell : Cell) :
    (⟨sourceParameter region cell.start, sourceParameter region cell.finish⟩ : Cell).signedLength =
      region.signedLength * cell.signedLength := by
  dsimp only [sourceParameter, Cell.signedLength]
  ring1

/-- The unit vertical parameter interval of the actual graph chart. -/
private def unitVertical : Interval.Bounds := ⟨0, 1, by decide⟩

/-- The vertical interval retained by the ambient physical rectangle. -/
private def verticalSpan (ambient : Box) : Interval.Bounds := ⟨ambient.yLower, ambient.yUpper, ambient.y_valid⟩

/-- The sum of the exact vertical sampling and closed-boundary tag errors within one ambient column. -/
@[expose] public def fibreError (ambient : Box) (slope ceiling : Rational) (depth : Nat) : Rational :=
  let step := ambient.widthY * (1 / 2 : Rational) ^ depth
  ambient.widthY * (slope * (step + step)) + (step + step) * ceiling

/-- Compare the genuine native and masked physical samples along the same horizontal tag.

The original chart is affine in the vertical parameter. Its Jacobian is
the fibre height. The exact interval common lengths pay the discrepancies
using the density extended by clamping to the original fibre. This
preserves the native values and each accepted physical tag. The mask
charge is confined to the two half-open endpoint cells.
-/
private theorem tagged_fibre_le {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (density : Canonical → Rational)
    (ambient : Box) (x : Rational) (inside : strip.horizontal.Contains x)
    (enclosed : ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (slope ceiling : Rational) (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ y, strip.lowerAt x ≤ y → y ≤ strip.upperAt x → Fraction.abs (density ⟨x, y⟩) ≤ ceiling)
    (variation : ∀ y z, strip.lowerAt x ≤ y → y ≤ strip.upperAt x → strip.lowerAt x ≤ z → z ≤ strip.upperAt x →
      Fraction.abs (density ⟨x, y⟩ - density ⟨x, z⟩) ≤ slope * Fraction.abs (y - z)) (depth : Nat) :
    let native := Cell.taggedReading (Cell.dyadic unitVertical depth)
      (fun t => densityPullback strip expressions density ⟨x, t⟩)
    let physical := Cell.taggedReading (Cell.dyadic (verticalSpan ambient) depth)
      (fun y => if strip.Contains ⟨x, y⟩ then density ⟨x, y⟩ else 0)
    Fraction.abs (native - physical) ≤ fibreError ambient slope ceiling depth := by
  let region : Cell := ⟨strip.lowerAt x, strip.upperAt x⟩
  let target : Cell := ⟨ambient.yLower, ambient.yUpper⟩
  let left := Cell.dyadic unitVertical depth
  let right := Cell.dyadic (verticalSpan ambient) depth
  let affine := sourceParameter region
  let mapped (cell : Cell) : Cell := ⟨affine cell.start, affine cell.finish⟩
  let read := fun y => density ⟨x, region.clamp y⟩
  let scale := (1 / 2 : Rational) ^ depth
  let step := ambient.widthY * scale
  let error := slope * (step + step)
  have positive := regular.ordered x inside
  have readInside (tag : Rational) (lower : region.start ≤ tag) (upper : tag ≤ region.finish) :
      read tag = density ⟨x, tag⟩ := by
    unfold read
    rw [region.clamp_inside tag lower upper]
  have heightNonnegative : 0 ≤ region.signedLength := Arithmetic.sub_nonneg_direct positive.le
  have widthNonnegative : 0 ≤ ambient.widthY := Arithmetic.sub_nonneg_direct ambient.y_valid
  have scaleNonnegative : 0 ≤ scale := Arithmetic.pow_nonneg_direct (by decide) depth
  have stepNonnegative : 0 ≤ step := Arithmetic.mul_nonneg_direct widthNonnegative scaleNonnegative
  have errorNonnegative : 0 ≤ error := Arithmetic.mul_nonneg_direct slopeNonnegative
    (Arithmetic.add_le_add_direct stepNonnegative stepNonnegative)
  have widthBound : region.signedLength ≤ ambient.widthY :=
    Arithmetic.sub_le_sub_direct enclosed.2 enclosed.1
  have affineStart : affine 0 = region.start := by dsimp [affine, sourceParameter]; ring1
  have affineFinish : affine 1 = region.finish := by dsimp [affine, sourceParameter]; ring1
  have monotone {first last : Rational} (ordered : first ≤ last) : affine first ≤ affine last :=
    Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct ordered heightNonnegative)
  have sourceChain : Cell.Chain region.start region.finish (left.map mapped) := by
    have transported := (Cell.dyadic_chain unitVertical depth).mapEndpoints affine
    change Cell.Chain (affine 0) (affine 1) (left.map mapped) at transported
    rw [affineStart, affineFinish] at transported
    exact transported
  have targetChain : Cell.Chain target.start target.finish right := Cell.dyadic_chain (verticalSpan ambient) depth
  have originalInside (cell : Cell) (member : cell ∈ left) :
      (region.start ≤ (mapped cell).start ∧ (mapped cell).start ≤ (mapped cell).finish ∧
        (mapped cell).finish ≤ region.finish) := by
    have bounds := Cell.dyadic_contained unitVertical depth member
    exact ⟨affineStart.symm.trans_le (monotone bounds.1.1),
      monotone (Cell.dyadic_ordered unitVertical depth cell member),
      (monotone bounds.2.2).trans_eq affineFinish⟩
  have leftInside (cell : Cell) (member : cell ∈ left.map mapped) :
      region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish := by
    obtain ⟨original, present, rfl⟩ := Map.mem_map.mp member
    exact originalInside original present
  have leftSmall (cell : Cell) (member : cell ∈ left.map mapped) : cell.signedLength ≤ step := by
    obtain ⟨original, present, rfl⟩ := Map.mem_map.mp member
    rw [affine_cell_length, Cell.dyadic_signedLength unitVertical depth present]
    have unitWidth : unitVertical.width = 1 := by decide
    rw [unitWidth, Fraction.Field.one_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct widthBound scaleNonnegative
  have rightOrdered := Cell.dyadic_ordered (verticalSpan ambient) depth
  have rightSmall (cell : Cell) (member : cell ∈ right) : cell.signedLength ≤ step :=
    (Cell.dyadic_signedLength (verticalSpan ambient) depth member).le
  let native := Cell.taggedReading left (fun t => densityPullback strip expressions density ⟨x, t⟩)
  let physical := Cell.taggedReading right (fun y => if strip.Contains ⟨x, y⟩ then density ⟨x, y⟩ else 0)
  let masked := Cell.taggedReading right (fun y => if region.start ≤ y ∧ y ≤ region.finish then read y else 0)
  have nativeRead : native = Cell.taggedReading (left.map mapped) read := by
    unfold native Cell.taggedReading
    rw [Map.map_map]
    apply sum_congr
    intro cell member
    have retained := originalInside cell member
    have atNative := readInside (affine cell.start) retained.1 (retained.2.1.trans retained.2.2)
    change cell.signedLength * densityPullback strip expressions density ⟨x, cell.start⟩ =
      (mapped cell).signedLength * read (affine cell.start)
    rw [densityPullback_fibre regular expressions density x cell.start inside,
      affine_cell_length region cell, ← atNative]
    change cell.signedLength * (read (affine cell.start) * region.signedLength) =
      region.signedLength * cell.signedLength * read (affine cell.start)
    ring1
  have physicalRead : physical = masked := by
    apply sum_congr
    intro cell _
    change cell.signedLength * (if strip.Contains ⟨x, cell.start⟩ then density ⟨x, cell.start⟩ else 0) =
      cell.signedLength * (if region.start ≤ cell.start ∧ cell.start ≤ region.finish then read cell.start else 0)
    by_cases active : region.start ≤ cell.start ∧ cell.start ≤ region.finish
    · rw [ite_eq_left active, ite_eq_left (show strip.Contains ⟨x, cell.start⟩ from ⟨inside, active⟩),
        readInside cell.start active.1 active.2]
    · rw [ite_eq_right active, ite_eq_right (fun accepted : strip.Contains ⟨x, cell.start⟩ => active accepted.2)]
  have paired (first : Cell) (firstMember : first ∈ left.map mapped) (last : Cell) (lastMember : last ∈ right)
      (positiveOverlap : 0 < first.overlap last) : Fraction.abs (read first.start - read last.start) ≤ error := by
    have firstInside := leftInside first firstMember
    have firstUpper := firstInside.2.1.trans firstInside.2.2
    have lastInside := region.clamp_bounds positive.le last.start
    rw [readInside first.start firstInside.1 firstUpper]
    have variationBound := variation first.start (region.clamp last.start) firstInside.1 firstUpper
      lastInside.1 lastInside.2
    have clamped := region.abs_sub_clamp_le firstInside.1 firstUpper last.start
    have distance := Cell.abs_sub_start_le firstInside.2.1 (rightOrdered last lastMember) positiveOverlap
    exact variationBound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (clamped.trans (distance.trans (Arithmetic.add_le_add_direct
        (leftSmall first firstMember) (rightSmall last lastMember)))) slopeNonnegative)
  let clipped := region.clippedReading right read
  have firstBound : Fraction.abs (native - clipped) ≤ region.signedLength * error := by
    rw [nativeRead]
    exact sourceChain.tagged_clipped_reading_le targetChain positive.le leftInside rightOrdered
      enclosed.1 enclosed.2 read paired
  have secondBound : Fraction.abs (clipped - physical) ≤ (step + step) * ceiling := by
    rw [physicalRead, Bounds.Abs.abs_sub_comm_direct clipped masked]
    exact targetChain.tagged_mask_clipped_le positive.le rightOrdered read stepNonnegative ceilingNonnegative rightSmall
      (fun cell _ => let atTag := region.clamp_bounds positive.le cell.start
        bounded (region.clamp cell.start) atTag.1 atTag.2)
  change Fraction.abs (native - physical) ≤ _
  have split : native - physical = (native - clipped) + (clipped - physical) := by ring1
  rw [split]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (firstBound.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct widthBound errorNonnegative)) secondBound)

/-- Compare the exact native chart reading and retained physical mask with bounds only on the original strip.

The physical rectangle uses the original horizontal domain and encloses each
true vertical fibre. The two meshes retain their actual lower tags and their
own vertical bounds. The proof clamps auxiliary ordinate readings to the
original fibres. No density estimate is required at an exterior tag.
-/
public theorem uniform_pullback_mask_le_onStrip {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {density : Canonical → Rational} (depth : Nat) (physical : Mesh.Observation (Mesh.uniform ambient depth) density)
    (slope ceiling : Rational) (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, strip.Contains ⟨tag.re, tag.im⟩ → Fraction.abs (density tag) ≤ ceiling)
    (variation : ∀ x y z, strip.Contains ⟨x, y⟩ → strip.Contains ⟨x, z⟩ →
      Fraction.abs (density ⟨x, y⟩ - density ⟨x, z⟩) ≤ slope * Fraction.abs (y - z)) :
    Fraction.abs ((Mesh.uniform strip.box depth).reading (densityPullback strip expressions density) -
      (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total) ≤
        strip.horizontal.width * fibreError ambient slope ceiling depth := by
  let columns := Cell.dyadic strip.horizontal depth
  let native := fun x => Cell.taggedReading (Cell.dyadic unitVertical depth)
    (fun t => densityPullback strip expressions density ⟨x, t⟩)
  let masked := fun x => Cell.taggedReading (Cell.dyadic (verticalSpan ambient) depth)
    (fun y => if strip.Contains ⟨x, y⟩ then density ⟨x, y⟩ else 0)
  have sameSpan {first last : Interval.Bounds} (lower : first.lower = last.lower)
      (upper : first.upper = last.upper) : first = last := by
    cases first
    cases last
    cases lower
    cases upper
    rfl
  have horizontal : (⟨ambient.xLower, ambient.xUpper, ambient.x_valid⟩ : Interval.Bounds) = strip.horizontal :=
    sameSpan across.1 across.2
  have firstReading : (Mesh.uniform strip.box depth).reading (densityPullback strip expressions density) =
      (columns.map (fun cell => cell.signedLength * native cell.start)).sum := by
    rw [Mesh.uniform_reading_product, Mesh.productReading_eq_columns]
    rfl
  have lastReading :
      (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total =
        (columns.map (fun cell => cell.signedLength * masked cell.start)).sum := by
    rw [Mesh.Observation.uniform_total_product, horizontal, Mesh.productReading_eq_columns]
    rfl
  have columnBound (cell : Cell) (member : cell ∈ columns) :
      Fraction.abs (native cell.start - masked cell.start) ≤ fibreError ambient slope ceiling depth := by
    have xInside := (Cell.dyadic_contained strip.horizontal depth member).1
    exact tagged_fibre_le regular expressions density ambient cell.start xInside (enclosed cell.start xInside)
      slope ceiling slopeNonnegative ceilingNonnegative (fun y lower upper => bounded ⟨cell.start, y⟩
        ⟨xInside, lower, upper⟩)
      (fun y z ly uy lz uz => variation cell.start y z ⟨xInside, ly, uy⟩ ⟨xInside, lz, uz⟩) depth
  rw [firstReading, lastReading]
  exact (Cell.dyadic_chain strip.horizontal depth).weightedReading_sub_le
    (Cell.dyadic_ordered strip.horizontal depth) (fun cell => native cell.start) (fun cell => masked cell.start)
    columnBound

/-- The original horizontal and vertical enclosure certificates contain every actual strip tag. -/
public theorem contains_in_rect {strip : GraphStrip} {ambient : Box}
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    (tag : Canonical) (inside : strip.Contains ⟨tag.re, tag.im⟩) : ambient.Contains tag :=
  let vertical := enclosed tag.re inside.1
  ⟨across.1.trans_le inside.1.1, inside.1.2.trans_eq across.2.symm,
    vertical.1.trans inside.2.1, inside.2.2.trans vertical.2⟩

/-- Use ambient density estimates to compare the original native and masked physical observations. -/
public theorem uniform_pullback_mask_le {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (ambient : Box)
    (across : ambient.xLower = strip.horizontal.lower ∧ ambient.xUpper = strip.horizontal.upper)
    (enclosed : ∀ x, strip.horizontal.Contains x →
      ambient.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ ambient.yUpper)
    {density : Canonical → Rational} (depth : Nat) (physical : Mesh.Observation (Mesh.uniform ambient depth) density)
    (slope ceiling : Rational) (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, ambient.Contains tag → Fraction.abs (density tag) ≤ ceiling)
    (variation : ∀ x y z, ambient.Contains ⟨x, y⟩ → ambient.Contains ⟨x, z⟩ →
      Fraction.abs (density ⟨x, y⟩ - density ⟨x, z⟩) ≤ slope * Fraction.abs (y - z)) :
    Fraction.abs ((Mesh.uniform strip.box depth).reading (densityPullback strip expressions density) -
      (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total) ≤
        strip.horizontal.width * fibreError ambient slope ceiling depth :=
  uniform_pullback_mask_le_onStrip regular expressions ambient across enclosed depth physical slope ceiling
    slopeNonnegative ceilingNonnegative (fun tag inside => bounded tag (contains_in_rect across enclosed tag inside))
    (fun x y z first last => variation x y z (contains_in_rect across enclosed ⟨x, y⟩ first)
      (contains_in_rect across enclosed ⟨x, z⟩ last))

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
