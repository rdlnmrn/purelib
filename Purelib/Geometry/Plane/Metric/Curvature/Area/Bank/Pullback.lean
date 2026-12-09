module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Area.Pullback
public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.Bounds
import Purelib.Data.Nat.Order
import Purelib.Geometry.Rational.Box.CoordinateMap
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank
public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap.Increasing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Increasing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Map
import Purelib.Data.List.Map
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-!
# Signed curvature-area banks under rectangular coordinate maps

Actual source/image occurrences and an independent target partition derive
both overlap margins. The original physical bank readings then have an
exact common-weight difference and its finite squared-error bound. Cell
secants are endpoint-area factors, independently of any sampled Jacobian.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials}
    {targetMetric : Field} {targetPartials : Field.Expressions targetMetric}
    {targetExpressions : Connection.Expressions targetMetric targetPartials}
    {factor targetFactor : Rational} {nonnegative : 0 ≤ factor} {targetNonnegative : 0 ≤ targetFactor}

/-- Common overlap margins express the independent bank readings and their total mass. -/
private theorem difference_of_margins
    (sourceBank : Bank expressions factor nonnegative)
    (targetBank : Bank targetExpressions targetFactor targetNonnegative)
    (imageRoot : Box) (image : List Box) (pairs : List (Sample expressions × Box))
    (pairSources : pairs.map Prod.fst = sourceBank.samples)
    (pairImages : pairs.map Prod.snd = image)
    (margins : (∀ piece ∈ image, PreparedBoxPartitions.sumCells
      (PreparedRectangleOverlap.content piece) (targetBank.samples.map Sample.box) = Content.boxContent piece) ∧
      (∀ piece ∈ targetBank.samples.map Sample.box, PreparedBoxPartitions.sumCells
        (fun observed => PreparedRectangleOverlap.content observed piece) image = Content.boxContent piece))
    (mass : PreparedBoxPartitions.sumCells Content.boxContent image = Content.boxContent imageRoot)
    (secant : Sample expressions → Rational)
    (secantNonzero : ∀ pair ∈ pairs, secant pair.1 ≠ 0)
    (imageWeight : ∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) :
    sourceBank.signed - targetBank.signed =
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box *
              ((pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1 -
                (targetBank.samples[index.val]'index.isLt).signed))) ∧
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box)) = Content.boxContent imageRoot := by
  let first := fun index : Fin pairs.length => pairs[index.val]'index.isLt
  let last := fun index : Fin targetBank.samples.length => targetBank.samples[index.val]'index.isLt
  let weights := fun previous index => PreparedRectangleOverlap.content (first previous).2 (last index).box
  let firstReading := fun previous => (first previous).1.signed / secant (first previous).1
  let lastReading := fun index => (last index).signed
  have imageMember (index : Fin pairs.length) : (first index).2 ∈ image := by
    have actual := Map.mem_map_of_mem (f := Prod.snd) (List.getElem_mem index.isLt)
    rewrite [pairImages] at actual
    exact actual
  have rowMass (index : Fin pairs.length) : sumFin (weights index) = Content.boxContent (first index).2 :=
    (targetBank.boxes_sumFin (PreparedRectangleOverlap.content (first index).2)).symm.trans
      (margins.1 (first index).2 (imageMember index))
  have rows (index : Fin pairs.length) :
      sumFin (weights index) * firstReading index = (first index).1.weight * (first index).1.signed := by
    rewrite [rowMass index, imageWeight (first index) (List.getElem_mem index.isLt)]
    dsimp only [firstReading]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = ((first index).1.weight * (first index).1.signed) *
          (secant (first index).1 * (secant (first index).1)⁻¹) := by ring1
      _ = _ := by
        rewrite [Fraction.Field.mul_inv_cancel _ (secantNonzero (first index) (List.getElem_mem index.isLt))]
        ring1
  have imageFold (value : Box → Rational) :
      sumFin (fun index : Fin pairs.length => value (first index).2) =
        PreparedBoxPartitions.sumCells value image := by
    have twice := Map.map_map value Prod.snd pairs
    have original := congrArg (fun word : List Box => word.map value) pairImages
    have displayed : pairs.map (fun pair => value pair.2) = image.map value := twice.symm.trans original
    exact (Squares.coordinateSum_map_eq_sumFin pairs (fun pair => value pair.2)).symm.trans
      ((congrArg Squares.coordinateSum displayed).trans
        ((Squares.coordinateSum_map_eq_sumFin image value).trans
          (PreparedBoxPartitions.sumCells_eq_sumFin value image).symm))
  have columns (index : Fin targetBank.samples.length) :
      sumFin (fun previous => weights previous index) * lastReading index =
        (last index).weight * (last index).signed := by
    have member := Map.mem_map_of_mem (f := Sample.box) (List.getElem_mem index.isLt)
    have column := margins.2 (last index).box member
    have finite := imageFold (fun piece => PreparedRectangleOverlap.content piece (last index).box)
    have value : sumFin (fun previous => weights previous index) = (last index).weight :=
      finite.trans (column.trans (last index).weight_original.symm)
    exact congrArg (fun mass : Rational => mass * (last index).signed) value
  have sourceFold : sumFin (fun index : Fin pairs.length =>
      (first index).1.weight * (first index).1.signed) = sourceBank.signed := by
    let reading := fun sample : Sample expressions => sample.weight * sample.signed
    have twice := Map.map_map reading Prod.fst pairs
    have original := congrArg (fun word : List (Sample expressions) => word.map reading) pairSources
    have displayed : pairs.map (fun pair => reading pair.1) = sourceBank.samples.map reading :=
      twice.symm.trans original
    exact (Squares.coordinateSum_map_eq_sumFin pairs (fun pair => reading pair.1)).symm.trans
      ((congrArg Squares.coordinateSum displayed).trans sourceBank.signed_eq_coordinateSum.symm)
  have sourceMargin := (sumFin_congr rows).trans sourceFold
  have targetMargin := (sumFin_congr columns).trans targetBank.signed_eq_sumFin.symm
  have difference := Squares.weighted_difference_eq weights firstReading lastReading
  exact ⟨(congrArg₂ (fun first last : Rational => first - last) sourceMargin targetMargin).symm.trans difference,
    (sumFin_congr rowMass).trans ((imageFold Content.boxContent).trans mass)⟩

/-- Actual endpoint images express both saved signed bank readings through the same overlap weights.

The two original physical banks retain independent metric and bracket data.
Their actual paired source/image occurrences, dyadic partition readbacks,
root endpoints and nonzero cell secants derive both margins and the common
mass; no relation between their readings is assumed.
-/
theorem mapped_difference
    (sourceBank : Bank expressions factor nonnegative)
    (targetBank : Bank targetExpressions targetFactor targetNonnegative)
    (sourceDepth targetDepth : Nat) (sourceRoot imageRoot : Box)
    (horizontal vertical : Rational → Rational)
    (image : List Box) (pairs : List (Sample expressions × Box))
    (pairSources : pairs.map Prod.fst = sourceBank.samples)
    (pairImages : pairs.map Prod.snd = image)
    (sourceOriginal : sourceBank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot)
    (targetOriginal : targetBank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower)
      (sourceBank.samples.map Sample.box) image)
    (rootOriginal : imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧
      imageRoot.yLower = vertical sourceRoot.yUpper ∧ imageRoot.yUpper = vertical sourceRoot.yLower)
    (imageWithin : ∀ piece ∈ image, piece.Refines imageRoot)
    (secant : Sample expressions → Rational)
    (secantNonzero : ∀ pair ∈ pairs, secant pair.1 ≠ 0)
    (imageWeight : ∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) :
    sourceBank.signed - targetBank.signed =
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box *
              ((pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1 -
                (targetBank.samples[index.val]'index.isLt).signed))) ∧
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box)) = Content.boxContent imageRoot := by
  have margins := PreparedRectangleOverlap.mapped_frontier_weights sourceDepth targetDepth sourceRoot imageRoot
    horizontal vertical (sourceBank.samples.map Sample.box) image (targetBank.samples.map Sample.box)
    sourceOriginal targetOriginal aligned rootOriginal imageWithin
  have mass := PreparedBoxPartitions.mapped_cells_content sourceDepth sourceRoot imageRoot horizontal vertical
    (sourceBank.samples.map Sample.box) image sourceOriginal aligned rootOriginal
  exact difference_of_margins sourceBank targetBank imageRoot image pairs pairSources pairImages margins mass
    secant secantNonzero imageWeight

/-- Increasing endpoint images express both saved signed bank readings through the same overlap weights.

The two original physical banks retain independent metric and bracket data.
Their actual paired source/image occurrences, dyadic partition readbacks,
root endpoints and nonzero cell secants derive both margins and the common
mass; no relation between their readings is assumed.
-/
theorem mapped_increasing_difference
    (sourceBank : Bank expressions factor nonnegative)
    (targetBank : Bank targetExpressions targetFactor targetNonnegative)
    (sourceDepth targetDepth : Nat) (sourceRoot imageRoot : Box)
    (horizontal vertical : Rational → Rational)
    (image : List Box) (pairs : List (Sample expressions × Box))
    (pairSources : pairs.map Prod.fst = sourceBank.samples)
    (pairImages : pairs.map Prod.snd = image)
    (sourceOriginal : sourceBank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot)
    (targetOriginal : targetBank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper)
      (sourceBank.samples.map Sample.box) image)
    (rootOriginal : imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧
      imageRoot.yLower = vertical sourceRoot.yLower ∧ imageRoot.yUpper = vertical sourceRoot.yUpper)
    (imageWithin : ∀ piece ∈ image, piece.Refines imageRoot)
    (secant : Sample expressions → Rational)
    (secantNonzero : ∀ pair ∈ pairs, secant pair.1 ≠ 0)
    (imageWeight : ∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) :
    sourceBank.signed - targetBank.signed =
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box *
              ((pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1 -
                (targetBank.samples[index.val]'index.isLt).signed))) ∧
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box)) = Content.boxContent imageRoot := by
  have margins := PreparedRectangleOverlap.mapped_increasing_frontier_weights sourceDepth targetDepth
    sourceRoot imageRoot horizontal vertical (sourceBank.samples.map Sample.box) image
    (targetBank.samples.map Sample.box) sourceOriginal targetOriginal aligned rootOriginal imageWithin
  have mass := PreparedBoxPartitions.mapped_cells_increasing_content sourceDepth sourceRoot imageRoot
    horizontal vertical (sourceBank.samples.map Sample.box) image sourceOriginal aligned rootOriginal
  exact difference_of_margins sourceBank targetBank imageRoot image pairs pairSources pairImages margins mass
    secant secantNonzero imageWeight

/-- Actual mapped cell margins bound independent saved signed banks by their local overlap energy.

The geometric endpoint and partition witnesses derive the exact common mass
and signed difference. Nonnegative overlap content then gives the finite
squared bound, without identifying metric seeds, bracket stages or a cell
secant with a pointwise Jacobian.
-/
theorem mapped_difference_sq_le
    (sourceBank : Bank expressions factor nonnegative)
    (targetBank : Bank targetExpressions targetFactor targetNonnegative)
    (sourceDepth targetDepth : Nat) (sourceRoot imageRoot : Box)
    (horizontal vertical : Rational → Rational)
    (image : List Box) (pairs : List (Sample expressions × Box))
    (pairSources : pairs.map Prod.fst = sourceBank.samples)
    (pairImages : pairs.map Prod.snd = image)
    (sourceOriginal : sourceBank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot)
    (targetOriginal : targetBank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower)
      (sourceBank.samples.map Sample.box) image)
    (rootOriginal : imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧
      imageRoot.yLower = vertical sourceRoot.yUpper ∧ imageRoot.yUpper = vertical sourceRoot.yLower)
    (imageWithin : ∀ piece ∈ image, piece.Refines imageRoot)
    (secant : Sample expressions → Rational)
    (secantNonzero : ∀ pair ∈ pairs, secant pair.1 ≠ 0)
    (imageWeight : ∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) :
    (sourceBank.signed - targetBank.signed) ^ 2 ≤ Content.boxContent imageRoot *
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box *
              ((pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1 -
                (targetBank.samples[index.val]'index.isLt).signed) ^ 2)) := by
  let weights := fun (previous : Fin pairs.length) (index : Fin targetBank.samples.length) =>
    PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
      (targetBank.samples[index.val]'index.isLt).box
  let first := fun previous : Fin pairs.length =>
    (pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1
  let last := fun index : Fin targetBank.samples.length => (targetBank.samples[index.val]'index.isLt).signed
  have readback := sourceBank.mapped_difference targetBank sourceDepth targetDepth sourceRoot imageRoot
    horizontal vertical image pairs pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal
    imageWithin secant secantNonzero imageWeight
  have paid := Squares.weighted_difference_sq_le weights first last
    (fun previous index => PreparedRectangleOverlap.content_nonnegative _ _)
  have centered := (congrArg (fun value : Rational => value ^ 2)
    (Squares.weighted_difference_eq weights first last).symm).trans_le paid
  have sameMass := congrArg (fun mass : Rational => mass *
    sumFin (fun previous => sumFin (fun index => weights previous index * (first previous - last index) ^ 2)))
      readback.2
  exact (congrArg (fun value : Rational => value ^ 2) readback.1).trans_le (centered.trans_eq sameMass)

/-- Increasing mapped cell margins bound independent saved signed banks by their local overlap energy.

The geometric endpoint and partition witnesses derive the exact common mass
and signed difference. Nonnegative overlap content then gives the finite
squared bound, without identifying metric seeds, bracket stages or a cell
secant with a pointwise Jacobian.
-/
theorem mapped_increasing_difference_sq_le
    (sourceBank : Bank expressions factor nonnegative)
    (targetBank : Bank targetExpressions targetFactor targetNonnegative)
    (sourceDepth targetDepth : Nat) (sourceRoot imageRoot : Box)
    (horizontal vertical : Rational → Rational)
    (image : List Box) (pairs : List (Sample expressions × Box))
    (pairSources : pairs.map Prod.fst = sourceBank.samples)
    (pairImages : pairs.map Prod.snd = image)
    (sourceOriginal : sourceBank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot)
    (targetOriginal : targetBank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper)
      (sourceBank.samples.map Sample.box) image)
    (rootOriginal : imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧
      imageRoot.yLower = vertical sourceRoot.yLower ∧ imageRoot.yUpper = vertical sourceRoot.yUpper)
    (imageWithin : ∀ piece ∈ image, piece.Refines imageRoot)
    (secant : Sample expressions → Rational)
    (secantNonzero : ∀ pair ∈ pairs, secant pair.1 ≠ 0)
    (imageWeight : ∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) :
    (sourceBank.signed - targetBank.signed) ^ 2 ≤ Content.boxContent imageRoot *
      sumFin (fun previous : Fin pairs.length =>
        sumFin (fun index : Fin targetBank.samples.length =>
          PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
            (targetBank.samples[index.val]'index.isLt).box *
              ((pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1 -
                (targetBank.samples[index.val]'index.isLt).signed) ^ 2)) := by
  let weights := fun (previous : Fin pairs.length) (index : Fin targetBank.samples.length) =>
    PreparedRectangleOverlap.content (pairs[previous.val]'previous.isLt).2
      (targetBank.samples[index.val]'index.isLt).box
  let first := fun previous : Fin pairs.length =>
    (pairs[previous.val]'previous.isLt).1.signed / secant (pairs[previous.val]'previous.isLt).1
  let last := fun index : Fin targetBank.samples.length => (targetBank.samples[index.val]'index.isLt).signed
  have readback := sourceBank.mapped_increasing_difference targetBank sourceDepth targetDepth sourceRoot imageRoot
    horizontal vertical image pairs pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal
    imageWithin secant secantNonzero imageWeight
  have paid := Squares.weighted_difference_sq_le weights first last
    (fun previous index => PreparedRectangleOverlap.content_nonnegative _ _)
  have centered := (congrArg (fun value : Rational => value ^ 2)
    (Squares.weighted_difference_eq weights first last).symm).trans_le paid
  have sameMass := congrArg (fun mass : Rational => mass *
    sumFin (fun previous => sumFin (fun index => weights previous index * (first previous - last index) ^ 2)))
      readback.2
  exact (congrArg (fun value : Rational => value ^ 2) readback.1).trans_le (centered.trans_eq sameMass)

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Sample

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Data.Nat
open Purelib.Approximation.Rational.SquareRootBracket

/-- Actual metric pullback and two paid physical cells bound the normalized finite-secant discrepancy.

The original map and curvature chains derive Gaussian transport at the
common source/image point. The two samples retain independent point,
bracket and stage caches. Their paid density errors and the genuine signed
Jacobian-versus-secant defect remain separate; no bank, integral, output
or Stokes comparison is supplied or reconstructed.
-/
theorem secant_pullback_sq_le
    {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    {point : Point Rational} {mapAdmitted : mapExpressions.Admitted point}
    (mapData : RationalMap.Differential mapExpressions point mapAdmitted)
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {targetAdmitted : metric.Admitted mapData.image}
    (target : Values targetExpressions mapData.image targetAdmitted)
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    {sourceAdmitted : pullback.source.Admitted point}
    (source : Values sourceExpressions point sourceAdmitted)
    (third : RationalMap.ThirdDerivatives mapExpressions) (thirdData : third.Values mapData)
    (sourceSample : Sample sourceExpressions) (targetSample : Sample targetExpressions)
    {stage : Nat} (bracket : Bracket target stage)
    (orientation secant sourcePayment targetPayment defect : Rational)
    (_orientationSquare : orientation * orientation = 1)
    (_magnitudePositive : 0 < orientation * mapData.factor) (secantNonzero : secant ≠ 0)
    (sourcePaid :
      (source.curvature.gaussian * ((orientation * mapData.factor) * bracket.upper) - sourceSample.signed) ^ 2 ≤
        sourcePayment)
    (targetPaid : (target.curvature.gaussian * bracket.upper - targetSample.signed) ^ 2 ≤ targetPayment)
    (geometricPaid : (orientation * mapData.factor - secant) ^ 2 ≤ defect ^ 2) :
    (sourceSample.signed / secant - targetSample.signed) ^ 2 ≤
      3 * (sourcePayment * secant⁻¹ ^ 2 +
        ((orientation * mapData.factor) / secant) ^ 2 * targetPayment +
          (defect ^ 2 * secant⁻¹ ^ 2) * targetSample.signed ^ 2) := by
  let magnitude := orientation * mapData.factor
  let middle := target.curvature.gaussian * bracket.upper
  have gaussian := Curvature.gaussian_pullback mapData pullback third thirdData
    target.differential source.differential source.curvature target.curvature
  have first : ((sourceSample.signed - magnitude * middle) / secant) ^ 2 ≤
      sourcePayment * secant⁻¹ ^ 2 := by
    exact (show ((sourceSample.signed - magnitude * middle) / secant) ^ 2 =
      (source.curvature.gaussian * ((orientation * mapData.factor) * bracket.upper) - sourceSample.signed) ^ 2 *
        secant⁻¹ ^ 2 by
      rewrite [gaussian]
      dsimp only [magnitude, middle]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct sourcePaid (Arithmetic.sq_nonneg_direct secant⁻¹))
  have second : ((magnitude / secant) * (middle - targetSample.signed)) ^ 2 ≤
      (magnitude / secant) ^ 2 * targetPayment :=
    (show ((magnitude / secant) * (middle - targetSample.signed)) ^ 2 =
      (magnitude / secant) ^ 2 * (target.curvature.gaussian * bracket.upper - targetSample.signed) ^ 2 by
      dsimp only [middle]
      ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct targetPaid (Arithmetic.sq_nonneg_direct (magnitude / secant)))
  have inverse := Fraction.Field.mul_inv_cancel secant secantNonzero
  have thirdTerm : ((magnitude / secant - 1) * targetSample.signed) ^ 2 ≤
      (defect ^ 2 * secant⁻¹ ^ 2) * targetSample.signed ^ 2 := by
    have original : ((magnitude / secant - 1) * targetSample.signed) ^ 2 =
        ((magnitude - secant) ^ 2 * secant⁻¹ ^ 2) * targetSample.signed ^ 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = ((magnitude * secant⁻¹ - secant * secant⁻¹) * targetSample.signed) ^ 2 := by
          rewrite [inverse]
          rfl
        _ = _ := by ring1
    exact original.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct geometricPaid (Arithmetic.sq_nonneg_direct secant⁻¹))
      (Arithmetic.sq_nonneg_direct targetSample.signed))
  have split : sourceSample.signed / secant - targetSample.signed =
      (sourceSample.signed - magnitude * middle) / secant +
        (magnitude / secant) * (middle - targetSample.signed) +
          (magnitude / secant - 1) * targetSample.signed := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact (congrArg (fun reading : Rational => reading ^ 2) split).trans_le
    ((Bounds.Square.Boundary.add_sq_le_three _ _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first second) thirdTerm)
        (by decide : (0 : Rational) ≤ 3)))

/-- A finite maximum retains both saved stages and both independently computed payment ceilings. -/
private def synchronizedStage (sourceStage targetStage candidateStage : Nat)
    (sourceAllowance targetAllowance sourceSpan targetSpan : Rational) : Nat :=
  Nat.max candidateStage (Nat.max sourceStage (Nat.max targetStage
    (Nat.max (Bank.On.bracketStage sourceAllowance sourceSpan) (Bank.On.bracketStage targetAllowance targetSpan))))

/-- Increasing the actual finite bracket stage preserves a nonnegative reciprocal payment. -/
private theorem later_payment (allowance span : Rational) (nonnegative : 0 ≤ allowance)
    {first last : Nat} (later : first ≤ last)
    (paid : allowance / ((first + 1 : Nat) : Rational) ≤ span) :
    allowance / ((last + 1 : Nat) : Rational) ≤ span :=
  (Field.div_le_div_of_nonneg_left_direct nonnegative
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos first))
    (Fraction.Cast.Order.natCast_le_direct (Nat.add_le_add_right later 1))).trans paid

/-- The same finite maximum pays both original positive spans without a bound on either allowance. -/
private theorem synchronizedStage_paid (sourceStage targetStage candidateStage : Nat)
    (sourceAllowance targetAllowance sourceSpan targetSpan : Rational)
    (sourceNonnegative : 0 ≤ sourceAllowance) (targetNonnegative : 0 ≤ targetAllowance)
    (sourcePositive : 0 < sourceSpan) (targetPositive : 0 < targetSpan) :
    let stage := synchronizedStage sourceStage targetStage candidateStage
      sourceAllowance targetAllowance sourceSpan targetSpan
    sourceStage ≤ stage ∧ targetStage ≤ stage ∧
      sourceAllowance / ((stage + 1 : Nat) : Rational) ≤ sourceSpan ∧
      targetAllowance / ((stage + 1 : Nat) : Rational) ≤ targetSpan := by
  let first := Bank.On.bracketStage sourceAllowance sourceSpan
  let last := Bank.On.bracketStage targetAllowance targetSpan
  have inner : Nat.max first last ≤ synchronizedStage sourceStage targetStage candidateStage
      sourceAllowance targetAllowance sourceSpan targetSpan :=
    (Order.le_max_right targetStage _).trans
      ((Order.le_max_right sourceStage _).trans (Order.le_max_right candidateStage _))
  have sourceLater := (Order.le_max_left first last).trans inner
  have targetLater := (Order.le_max_right first last).trans inner
  exact ⟨(Order.le_max_left sourceStage _).trans (Order.le_max_right candidateStage _),
    (Order.le_max_left targetStage _).trans
      ((Order.le_max_right sourceStage _).trans (Order.le_max_right candidateStage _)),
    later_payment sourceAllowance sourceSpan sourceNonnegative sourceLater
      (Bank.On.bracketStage_paid sourceAllowance sourceSpan sourceNonnegative sourcePositive),
    later_payment targetAllowance targetSpan targetNonnegative targetLater
      (Bank.On.bracketStage_paid targetAllowance targetSpan targetNonnegative targetPositive)⟩

variable {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    {point : Point Rational} {mapAdmitted : mapExpressions.Admitted point}
    (mapData : RationalMap.Differential mapExpressions point mapAdmitted)
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {targetAdmitted : metric.Admitted mapData.image}
    (target : Values targetExpressions mapData.image targetAdmitted)
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    {sourceAdmitted : pullback.source.Admitted point}
    (source : Values sourceExpressions point sourceAdmitted)

/-- The executable denominator-one record is the original canonical finite-stage cast. -/
private theorem bracket_denominator_original (stage : Nat) :
    ((stage + 1 : Nat) : Rational) = Fraction.Cast.fromInt (Int.ofNat (stage + 1)) :=
  (Fraction.Cast.natCast_eq_fromInt (stage + 1)).trans
    (congrArg Fraction.Cast.fromInt (Int.ofNat_eq_natCast (stage + 1)).symm)

/-- Adopt a paid target bracket, or compute the one missing bracket paying both physical cells.

The same original target Values and signed map Jacobian determine the two
actual residual allowances. An already paid candidate is retained as a
complete stage/bracket pair. Otherwise the original finite ceiling allocator
pays both positive spans at a stage later than both physical sample stages.
No source bracket, metric chain, physical sample or output is reconstructed.
-/
def pullbackBracket (sourceSample : Sample sourceExpressions) (targetSample : Sample targetExpressions)
    (_sourcePositive : 0 < sourceSample.span) (_targetPositive : 0 < targetSample.span)
    (candidateStage : Nat) (candidate : Bracket target candidateStage) :
    (stage : Nat) × Bracket target stage :=
  let targetAllowance := 2 * target.data.form.determinant + 3
  let sourceAllowance := mapData.factor ^ 2 * targetAllowance
  let denominator := Fraction.Cast.fromInt (Int.ofNat (candidateStage + 1))
  if _paid : sourceAllowance / denominator ≤ sourceSample.span ∧
      targetAllowance / denominator ≤ targetSample.span then
    ⟨candidateStage, candidate⟩
  else
    let stage := synchronizedStage sourceSample.stage targetSample.stage candidateStage
      sourceAllowance targetAllowance sourceSample.span targetSample.span
    ⟨stage, KernelApproximation.sqrtBracket (Area.target target) stage⟩

/-- Both actual coefficient payments retain the complete original candidate stage and bracket. -/
theorem pullbackBracket_paid (sourceSample : Sample sourceExpressions) (targetSample : Sample targetExpressions)
    (sourcePositive : 0 < sourceSample.span) (targetPositive : 0 < targetSample.span)
    (candidateStage : Nat) (candidate : Bracket target candidateStage)
    (sourcePaid : (mapData.factor ^ 2 * (2 * target.data.form.determinant + 3)) /
      ((candidateStage + 1 : Nat) : Rational) ≤ sourceSample.span)
    (targetPaid : (2 * target.data.form.determinant + 3) /
      ((candidateStage + 1 : Nat) : Rational) ≤ targetSample.span) :
    pullbackBracket mapData pullback target sourceSample targetSample sourcePositive targetPositive
      candidateStage candidate = ⟨candidateStage, candidate⟩ := by
  dsimp only [pullbackBracket]
  rewrite [← bracket_denominator_original candidateStage]
  rewrite [dite_eq_left ⟨sourcePaid, targetPaid⟩]
  rfl

/-- The selected bracket pays both original cells and preserves their genuine saved stage floors. -/
private theorem pullbackBracket_coefficients
    (sourceSample : Sample sourceExpressions) (targetSample : Sample targetExpressions)
    (sourcePositive : 0 < sourceSample.span) (targetPositive : 0 < targetSample.span)
    (candidateStage : Nat) (candidate : Bracket target candidateStage)
    (sourceLater : sourceSample.stage ≤ candidateStage) (targetLater : targetSample.stage ≤ candidateStage) :
    let saved := pullbackBracket mapData pullback target sourceSample targetSample sourcePositive targetPositive
      candidateStage candidate
    sourceSample.stage ≤ saved.1 ∧ targetSample.stage ≤ saved.1 ∧
      (mapData.factor ^ 2 * (2 * target.data.form.determinant + 3)) /
        ((saved.1 + 1 : Nat) : Rational) ≤ sourceSample.span ∧
      (2 * target.data.form.determinant + 3) / ((saved.1 + 1 : Nat) : Rational) ≤ targetSample.span := by
  have targetNonnegative : 0 ≤ 2 * target.data.form.determinant + 3 :=
    Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) target.data.positive.2.le)
      (by decide : (0 : Rational) ≤ 3)
  have sourceNonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct mapData.factor)
    targetNonnegative
  dsimp only [pullbackBracket]
  rewrite [← bracket_denominator_original candidateStage]
  split
  · rename_i paid
    exact ⟨sourceLater, targetLater, paid.1, paid.2⟩
  · exact synchronizedStage_paid sourceSample.stage targetSample.stage candidateStage
      (mapData.factor ^ 2 * (2 * target.data.form.determinant + 3))
      (2 * target.data.form.determinant + 3) sourceSample.span targetSample.span
      sourceNonnegative targetNonnegative sourcePositive targetPositive

/-- Actual pullback covariance derives positive source density and both paid determinant residuals.

The source and target physical cells retain their independent original
stages, points and metric caches. The selected target bracket alone supplies
both upper-square densities, using the actual signed Jacobian magnitude.
No contraction bound on that Jacobian or density-reading comparison is input.
-/
theorem pullbackBracket_bounds
    (sourceSample : Sample sourceExpressions) (targetSample : Sample targetExpressions)
    (sourcePositive : 0 < sourceSample.span) (targetPositive : 0 < targetSample.span)
    (candidateStage : Nat) (candidate : Bracket target candidateStage)
    (sourceLater : sourceSample.stage ≤ candidateStage) (targetLater : targetSample.stage ≤ candidateStage)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (magnitudePositive : 0 < orientation * mapData.factor) :
    let saved := pullbackBracket mapData pullback target sourceSample targetSample sourcePositive targetPositive
      candidateStage candidate
    sourceSample.stage ≤ saved.1 ∧ targetSample.stage ≤ saved.1 ∧
      0 < (orientation * mapData.factor) * saved.2.upper ∧
      source.data.form.determinant ≤ ((orientation * mapData.factor) * saved.2.upper) ^ 2 ∧
      ((orientation * mapData.factor) * saved.2.upper) ^ 2 - source.data.form.determinant ≤ sourceSample.span ∧
      saved.2.upper ^ 2 - target.data.form.determinant ≤ targetSample.span := by
  let saved := pullbackBracket mapData pullback target sourceSample targetSample sourcePositive targetPositive
    candidateStage candidate
  have paid := pullbackBracket_coefficients mapData pullback target sourceSample targetSample
    sourcePositive targetPositive candidateStage candidate sourceLater targetLater
  have density := bracket_density_pullback mapData pullback target source orientation orientationSquare
    magnitudePositive saved.2
  have sourcePaid := density.2.2.trans (show mapData.factor ^ 2 *
      ((2 * target.data.form.determinant + 3) / ((saved.1 + 1 : Nat) : Rational)) ≤ sourceSample.span from
    (show mapData.factor ^ 2 * ((2 * target.data.form.determinant + 3) /
      ((saved.1 + 1 : Nat) : Rational)) =
        (mapData.factor ^ 2 * (2 * target.data.form.determinant + 3)) /
          ((saved.1 + 1 : Nat) : Rational) by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1).trans_le paid.2.2.1)
  exact ⟨paid.1, paid.2.1, density.1, density.2.1, sourcePaid,
    saved.2.square_residual.2.trans paid.2.2.2⟩

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Sample

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.List

/-- Actual coefficient and overlap caches bound two independent mapped physical banks.

The original rational views, Horner tables, positive floors and selected
brackets derive each local density payment. Genuine endpoint secants and
the two partition margins then bound the whole signed discrepancy, retaining
the separate mesh, Jacobian and non-affine defect terms. Only positive
overlaps require common-point caches; no reading or integral equality enters.
-/
theorem mapped_density_difference_sq_le_of_rational
    {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    (sourceRoot imageRoot : Box)
    (sourceDet sourceGaussian targetDet targetGaussian : RationalFunction 2)
    (sourceDN sourceDD sourceGN sourceGD targetDN targetDD targetGN targetGD : Horner) :
    sourceDN = Sparse.Bounds.bounds sourceDet.numerator sourceRoot.coordinateSqBound →
    sourceDD = Sparse.Bounds.bounds sourceDet.denominator sourceRoot.coordinateSqBound →
    sourceGN = Sparse.Bounds.bounds sourceGaussian.numerator sourceRoot.coordinateSqBound →
    sourceGD = Sparse.Bounds.bounds sourceGaussian.denominator sourceRoot.coordinateSqBound →
    targetDN = Sparse.Bounds.bounds targetDet.numerator imageRoot.coordinateSqBound →
    targetDD = Sparse.Bounds.bounds targetDet.denominator imageRoot.coordinateSqBound →
    targetGN = Sparse.Bounds.bounds targetGaussian.numerator imageRoot.coordinateSqBound →
    targetGD = Sparse.Bounds.bounds targetGaussian.denominator imageRoot.coordinateSqBound →
    ∀ (sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor : Rational),
    0 < sourceDetLower → 0 < sourceGaussianLower → 0 < sourceFloor →
    0 < targetDetLower → 0 < targetGaussianLower → 0 < targetFloor →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDet.eval (Point.environment point) = values.data.form.determinant ∧
      sourceGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDet.eval (Point.environment point) = values.data.form.determinant ∧
      targetGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ point : Point Rational, sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDetLower ≤ sourceDet.denominator.eval (Point.environment point) ^ 2 ∧
      sourceGaussianLower ≤ sourceGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ point : Point Rational, imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDetLower ≤ targetDet.denominator.eval (Point.environment point) ^ 2 ∧
      targetGaussianLower ≤ targetGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceFloor ^ 2 ≤ values.data.form.determinant) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetFloor ^ 2 ≤ values.data.form.determinant) →
    ∀ {sourceFactor targetFactor : Rational} {sourceNonnegative : 0 ≤ sourceFactor}
      {targetNonnegative : 0 ≤ targetFactor}
      (sourceSaved : On (expressions := sourceExpressions) (factor := sourceFactor)
        (nonnegative := sourceNonnegative) sourceRoot (rationalAllowance sourceDN sourceDetLower))
      (targetSaved : On (expressions := targetExpressions) (factor := targetFactor)
        (nonnegative := targetNonnegative) imageRoot (rationalAllowance targetDN targetDetLower))
      (sourceDepth targetDepth : Nat) (horizontal vertical : Rational → Rational)
      (image : List Box) (pairs : List (Sample sourceExpressions × Box)),
    pairs.map Prod.fst = sourceSaved.bank.samples →
    pairs.map Prod.snd = image →
    sourceSaved.bank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot →
    targetSaved.bank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot →
    List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower)
      (sourceSaved.bank.samples.map Sample.box) image →
    (imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧ imageRoot.yLower = vertical sourceRoot.yUpper ∧
      imageRoot.yUpper = vertical sourceRoot.yLower) →
    (∀ piece ∈ image, piece.Refines imageRoot) →
    ∀ (secant : Sample sourceExpressions → Rational),
    (∀ pair ∈ pairs, secant pair.1 ≠ 0) →
    (∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) →
    ∀ (point : (i : Fin pairs.length) → (j : Fin targetSaved.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.bank.samples[j.val]'j.isLt).box → Point Rational)
      (mapAdmitted : ∀ i j positive, mapExpressions.Admitted (point i j positive))
      (data : ∀ i j positive, RationalMap.Differential mapExpressions (point i j positive) (mapAdmitted i j positive))
      (sourceAdmitted : ∀ i j positive, pullback.source.Admitted (point i j positive))
      (targetAdmitted : ∀ i j positive, metric.Admitted (data i j positive).image),
    (∀ i j positive, Values sourceExpressions (point i j positive) (sourceAdmitted i j positive)) →
    ∀ (targetValues : ∀ i j positive, Values targetExpressions (data i j positive).image (targetAdmitted i j positive))
      (third : RationalMap.ThirdDerivatives mapExpressions),
    (∀ i j positive, third.Values (data i j positive)) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) positive,
      (pairs[i.val]'i.isLt).1.box.Contains ⟨(point i j positive).x, (point i j positive).y⟩) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) positive,
      (targetSaved.bank.samples[j.val]'j.isLt).box.Contains
        ⟨(data i j positive).image.x, (data i j positive).image.y⟩) →
    ∀ (sourceSpanPositive : ∀ i, 0 < (pairs[i.val]'i.isLt).1.span)
      (targetSpanPositive : ∀ j, 0 < (targetSaved.bank.samples[j.val]'j.isLt).span)
      (candidateStage : (i : Fin pairs.length) → (j : Fin targetSaved.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.bank.samples[j.val]'j.isLt).box → Nat)
      (candidate : ∀ i j positive, Bracket (targetValues i j positive) (candidateStage i j positive)),
    (∀ i j positive, (pairs[i.val]'i.isLt).1.stage ≤ candidateStage i j positive) →
    (∀ i j positive, (targetSaved.bank.samples[j.val]'j.isLt).stage ≤ candidateStage i j positive) →
    ∀ (selected : ∀ i j positive, (stage : Nat) × Bracket (targetValues i j positive) stage),
    (∀ i j positive, selected i j positive =
      Sample.pullbackBracket (data i j positive) pullback (targetValues i j positive)
        (pairs[i.val]'i.isLt).1 (targetSaved.bank.samples[j.val]'j.isLt)
        (sourceSpanPositive i) (targetSpanPositive j) (candidateStage i j positive) (candidate i j positive)) →
    ∀ (orientation : Rational), orientation * orientation = 1 →
    (∀ i j positive, 0 < orientation * (data i j positive).factor) →
    ∀ (jacobianBound defect : Fin pairs.length → Fin targetSaved.bank.samples.length → Rational),
    (∀ i j positive, (data i j positive).factor ^ 2 ≤ jacobianBound i j) →
    (∀ i j positive,
      (orientation * (data i j positive).factor - secant (pairs[i.val]'i.isLt).1) ^ 2 ≤ (defect i j) ^ 2) →
    (sourceSaved.bank.signed - targetSaved.bank.signed) ^ 2 ≤
      3 * Content.boxContent imageRoot * sumFin (fun i : Fin pairs.length =>
        sumFin (fun j : Fin targetSaved.bank.samples.length =>
          let pair := pairs[i.val]'i.isLt
          let target := targetSaved.bank.samples[j.val]'j.isLt
          PreparedRectangleOverlap.content pair.2 target.box * (secant pair.1)⁻¹ ^ 2 *
            ((rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
              sourceDetLower sourceGaussianLower sourceFloor / 2 - 1) * pair.1.span ^ 2 +
              jacobianBound i j * (rationalFactor imageRoot targetDN targetDD targetGN targetGD
                targetDetLower targetGaussianLower targetFloor / 2 - 1) * target.span ^ 2 +
              (defect i j) ^ 2 * target.signed ^ 2))) := by
  intro sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
    targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
    sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor
    sourceDetPositive sourceGaussianPositive sourceFloorPositive
    targetDetPositive targetGaussianPositive targetFloorPositive
    sourceReadbacks targetReadbacks sourceDenominators targetDenominators sourceMetricFloor targetMetricFloor
    _sourceFactor _targetFactor _sourceNonnegative _targetNonnegative sourceSaved targetSaved
    sourceDepth targetDepth horizontal vertical image pairs
    pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal imageWithin
    secant secantNonzero imageWeight point _mapAdmitted data sourceAdmitted targetAdmitted
    sourceValues targetValues third thirdValues sourceInside targetInside
    sourceSpanPositive targetSpanPositive candidateStage candidate sourceLater targetLater
    selected selectedOriginal orientation orientationSquare magnitudePositive
    jacobianBound defect jacobianPaid geometricPaid
  let sourceCoefficient := rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
    sourceDetLower sourceGaussianLower sourceFloor / 2 - 1
  let targetCoefficient := rationalFactor imageRoot targetDN targetDD targetGN targetGD
    targetDetLower targetGaussianLower targetFloor / 2 - 1
  let energy := fun (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) =>
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.bank.samples[j.val]'j.isLt
    PreparedRectangleOverlap.content pair.2 target.box * (secant pair.1)⁻¹ ^ 2 *
      (sourceCoefficient * pair.1.span ^ 2 + jacobianBound i j * targetCoefficient * target.span ^ 2 +
        (defect i j) ^ 2 * target.signed ^ 2)
  have localBound (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) :
      PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2 (targetSaved.bank.samples[j.val]'j.isLt).box *
        ((pairs[i.val]'i.isLt).1.signed / secant (pairs[i.val]'i.isLt).1 -
          (targetSaved.bank.samples[j.val]'j.isLt).signed) ^ 2 ≤ 3 * energy i j := by
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.bank.samples[j.val]'j.isLt
    let weight := PreparedRectangleOverlap.content pair.2 target.box
    have weightNonnegative := PreparedRectangleOverlap.content_nonnegative pair.2 target.box
    by_cases zero : weight = 0
    · have first : weight * (pair.1.signed / secant pair.1 - target.signed) ^ 2 = 0 := by
        rewrite [zero]
        exact Fraction.Field.zero_mul_direct _
      have last : 3 * energy i j = 0 := by
        dsimp only [energy]
        change 3 * (weight * _ * _) = 0
        rewrite [zero, Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct,
          Fraction.Field.mul_zero_direct]
        rfl
      exact first.trans_le ((Basic.le_refl 0).trans_eq last.symm)
    · have positive : 0 < weight :=
        ⟨weightNonnegative, fun reverse => zero (Basic.le_antisymm weight 0 reverse weightNonnegative)⟩
      have sourceMember := Map.mem_map_of_mem (f := Prod.fst) (List.getElem_mem i.isLt)
      rewrite [pairSources] at sourceMember
      have targetMember := List.getElem_mem j.isLt
      let actual := data i j positive
      let source := sourceValues i j positive
      let last := targetValues i j positive
      let row := selected i j positive
      have density := Sample.pullbackBracket_bounds actual pullback last source pair.1 target
        (sourceSpanPositive i) (targetSpanPositive j) (candidateStage i j positive) (candidate i j positive)
        (sourceLater i j positive) (targetLater i j positive) orientation orientationSquare
        (magnitudePositive i j positive)
      rewrite [← selectedOriginal i j positive] at density
      have firstReading := density_reading_sq_le_of_rational sourceRoot sourceDet sourceGaussian
        sourceDN sourceDD sourceGN sourceGD sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
        sourceDetLower sourceGaussianLower sourceFloor sourceDetPositive sourceGaussianPositive sourceFloorPositive
        sourceReadbacks sourceDenominators sourceMetricFloor sourceSaved pair.1 sourceMember
        (point i j positive) (sourceAdmitted i j positive) source (sourceInside i j positive)
        ((orientation * actual.factor) * row.2.upper) density.2.2.1 density.2.2.2.1 density.2.2.2.2.1
      have lastReading := density_reading_sq_le_of_rational imageRoot targetDet targetGaussian
        targetDN targetDD targetGN targetGD targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
        targetDetLower targetGaussianLower targetFloor targetDetPositive targetGaussianPositive targetFloorPositive
        targetReadbacks targetDenominators targetMetricFloor targetSaved target targetMember
        actual.image (targetAdmitted i j positive) last (targetInside i j positive)
        row.2.upper row.2.upper_positive row.2.value_lt_upper_square.le density.2.2.2.2.2
      have compared := Sample.secant_pullback_sq_le actual pullback last source third (thirdValues i j positive)
        pair.1 target row.2 orientation (secant pair.1) (sourceCoefficient * pair.1.span ^ 2)
        (targetCoefficient * target.span ^ 2) (defect i j) orientationSquare (magnitudePositive i j positive)
        (secantNonzero pair (List.getElem_mem i.isLt)) firstReading lastReading (geometricPaid i j positive)
      have targetNonnegative : 0 ≤ targetCoefficient * target.span ^ 2 :=
        (Arithmetic.sq_nonneg_direct _).trans lastReading
      have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct (jacobianPaid i j positive)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (secant pair.1)⁻¹) targetNonnegative)
      have targetTerm : ((orientation * actual.factor) / secant pair.1) ^ 2 *
          (targetCoefficient * target.span ^ 2) ≤
          jacobianBound i j * ((secant pair.1)⁻¹ ^ 2 * (targetCoefficient * target.span ^ 2)) := by
        have original : ((orientation * actual.factor) / secant pair.1) ^ 2 *
            (targetCoefficient * target.span ^ 2) =
            actual.factor ^ 2 * ((secant pair.1)⁻¹ ^ 2 * (targetCoefficient * target.span ^ 2)) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          calc
            _ = (orientation * orientation) *
                (actual.factor ^ 2 * ((secant pair.1)⁻¹ ^ 2 * (targetCoefficient * target.span ^ 2))) := by ring1
            _ = _ := by
              rewrite [orientationSquare]
              exact Fraction.Field.one_mul _
        exact original.trans_le scaled
      have pointwise := compared.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) targetTerm)
          (Basic.le_refl _)) (by decide : (0 : Rational) ≤ 3))
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct pointwise weightNonnegative).trans_eq (by
        dsimp only [energy]
        change weight * _ = 3 * (weight * _ * _)
        ring1)
  have pointwise := Order.IndexedBudget.sumFin_le (fun i : Fin pairs.length =>
    Order.IndexedBudget.sumFin_le (fun j : Fin targetSaved.bank.samples.length => localBound i j))
  have extracted : sumFin (fun i : Fin pairs.length =>
      sumFin (fun j : Fin targetSaved.bank.samples.length => 3 * energy i j)) =
        3 * sumFin (fun i => sumFin (energy i)) :=
    (sumFin_congr (fun i => sumFin_mul_left 3 (energy i))).trans (sumFin_mul_left 3 _)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct (pointwise.trans_eq extracted)
    (Content.boxContent_nonneg imageRoot)
  exact (sourceSaved.bank.mapped_difference_sq_le targetSaved.bank sourceDepth targetDepth sourceRoot imageRoot
    horizontal vertical image pairs pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal
    imageWithin secant secantNonzero imageWeight).trans (weighted.trans_eq (by dsimp only [energy]; ring1))

/-- Increasing endpoints: Actual coefficient and overlap caches bound two independent mapped physical banks.

The original rational views, Horner tables, positive floors and selected
brackets derive each local density payment. Genuine endpoint secants and
the two partition margins then bound the whole signed discrepancy, retaining
the separate mesh, Jacobian and non-affine defect terms. Only positive
overlaps require common-point caches; no reading or integral equality enters.
-/
theorem mapped_increasing_density_difference_sq_le_of_rational
    {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    (sourceRoot imageRoot : Box)
    (sourceDet sourceGaussian targetDet targetGaussian : RationalFunction 2)
    (sourceDN sourceDD sourceGN sourceGD targetDN targetDD targetGN targetGD : Horner) :
    sourceDN = Sparse.Bounds.bounds sourceDet.numerator sourceRoot.coordinateSqBound →
    sourceDD = Sparse.Bounds.bounds sourceDet.denominator sourceRoot.coordinateSqBound →
    sourceGN = Sparse.Bounds.bounds sourceGaussian.numerator sourceRoot.coordinateSqBound →
    sourceGD = Sparse.Bounds.bounds sourceGaussian.denominator sourceRoot.coordinateSqBound →
    targetDN = Sparse.Bounds.bounds targetDet.numerator imageRoot.coordinateSqBound →
    targetDD = Sparse.Bounds.bounds targetDet.denominator imageRoot.coordinateSqBound →
    targetGN = Sparse.Bounds.bounds targetGaussian.numerator imageRoot.coordinateSqBound →
    targetGD = Sparse.Bounds.bounds targetGaussian.denominator imageRoot.coordinateSqBound →
    ∀ (sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor : Rational),
    0 < sourceDetLower → 0 < sourceGaussianLower → 0 < sourceFloor →
    0 < targetDetLower → 0 < targetGaussianLower → 0 < targetFloor →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDet.eval (Point.environment point) = values.data.form.determinant ∧
      sourceGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDet.eval (Point.environment point) = values.data.form.determinant ∧
      targetGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ point : Point Rational, sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDetLower ≤ sourceDet.denominator.eval (Point.environment point) ^ 2 ∧
      sourceGaussianLower ≤ sourceGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ point : Point Rational, imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDetLower ≤ targetDet.denominator.eval (Point.environment point) ^ 2 ∧
      targetGaussianLower ≤ targetGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceFloor ^ 2 ≤ values.data.form.determinant) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetFloor ^ 2 ≤ values.data.form.determinant) →
    ∀ {sourceFactor targetFactor : Rational} {sourceNonnegative : 0 ≤ sourceFactor}
      {targetNonnegative : 0 ≤ targetFactor}
      (sourceSaved : On (expressions := sourceExpressions) (factor := sourceFactor)
        (nonnegative := sourceNonnegative) sourceRoot (rationalAllowance sourceDN sourceDetLower))
      (targetSaved : On (expressions := targetExpressions) (factor := targetFactor)
        (nonnegative := targetNonnegative) imageRoot (rationalAllowance targetDN targetDetLower))
      (sourceDepth targetDepth : Nat) (horizontal vertical : Rational → Rational)
      (image : List Box) (pairs : List (Sample sourceExpressions × Box)),
    pairs.map Prod.fst = sourceSaved.bank.samples →
    pairs.map Prod.snd = image →
    sourceSaved.bank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot →
    targetSaved.bank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot →
    List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper)
      (sourceSaved.bank.samples.map Sample.box) image →
    (imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧ imageRoot.yLower = vertical sourceRoot.yLower ∧
      imageRoot.yUpper = vertical sourceRoot.yUpper) →
    (∀ piece ∈ image, piece.Refines imageRoot) →
    ∀ (secant : Sample sourceExpressions → Rational),
    (∀ pair ∈ pairs, secant pair.1 ≠ 0) →
    (∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) →
    ∀ (point : (i : Fin pairs.length) → (j : Fin targetSaved.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.bank.samples[j.val]'j.isLt).box → Point Rational)
      (mapAdmitted : ∀ i j positive, mapExpressions.Admitted (point i j positive))
      (data : ∀ i j positive, RationalMap.Differential mapExpressions (point i j positive) (mapAdmitted i j positive))
      (sourceAdmitted : ∀ i j positive, pullback.source.Admitted (point i j positive))
      (targetAdmitted : ∀ i j positive, metric.Admitted (data i j positive).image),
    (∀ i j positive, Values sourceExpressions (point i j positive) (sourceAdmitted i j positive)) →
    ∀ (targetValues : ∀ i j positive, Values targetExpressions (data i j positive).image (targetAdmitted i j positive))
      (third : RationalMap.ThirdDerivatives mapExpressions),
    (∀ i j positive, third.Values (data i j positive)) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) positive,
      (pairs[i.val]'i.isLt).1.box.Contains ⟨(point i j positive).x, (point i j positive).y⟩) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) positive,
      (targetSaved.bank.samples[j.val]'j.isLt).box.Contains
        ⟨(data i j positive).image.x, (data i j positive).image.y⟩) →
    ∀ (sourceSpanPositive : ∀ i, 0 < (pairs[i.val]'i.isLt).1.span)
      (targetSpanPositive : ∀ j, 0 < (targetSaved.bank.samples[j.val]'j.isLt).span)
      (candidateStage : (i : Fin pairs.length) → (j : Fin targetSaved.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.bank.samples[j.val]'j.isLt).box → Nat)
      (candidate : ∀ i j positive, Bracket (targetValues i j positive) (candidateStage i j positive)),
    (∀ i j positive, (pairs[i.val]'i.isLt).1.stage ≤ candidateStage i j positive) →
    (∀ i j positive, (targetSaved.bank.samples[j.val]'j.isLt).stage ≤ candidateStage i j positive) →
    ∀ (selected : ∀ i j positive, (stage : Nat) × Bracket (targetValues i j positive) stage),
    (∀ i j positive, selected i j positive =
      Sample.pullbackBracket (data i j positive) pullback (targetValues i j positive)
        (pairs[i.val]'i.isLt).1 (targetSaved.bank.samples[j.val]'j.isLt)
        (sourceSpanPositive i) (targetSpanPositive j) (candidateStage i j positive) (candidate i j positive)) →
    (∀ i j positive, 0 < (1 : Rational) * (data i j positive).factor) →
    ∀ (jacobianBound defect : Fin pairs.length → Fin targetSaved.bank.samples.length → Rational),
    (∀ i j positive, (data i j positive).factor ^ 2 ≤ jacobianBound i j) →
    (∀ i j positive,
      ((1 : Rational) * (data i j positive).factor - secant (pairs[i.val]'i.isLt).1) ^ 2 ≤ (defect i j) ^ 2) →
    (sourceSaved.bank.signed - targetSaved.bank.signed) ^ 2 ≤
      3 * Content.boxContent imageRoot * sumFin (fun i : Fin pairs.length =>
        sumFin (fun j : Fin targetSaved.bank.samples.length =>
          let pair := pairs[i.val]'i.isLt
          let target := targetSaved.bank.samples[j.val]'j.isLt
          PreparedRectangleOverlap.content pair.2 target.box * (secant pair.1)⁻¹ ^ 2 *
            ((rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
              sourceDetLower sourceGaussianLower sourceFloor / 2 - 1) * pair.1.span ^ 2 +
              jacobianBound i j * (rationalFactor imageRoot targetDN targetDD targetGN targetGD
                targetDetLower targetGaussianLower targetFloor / 2 - 1) * target.span ^ 2 +
              (defect i j) ^ 2 * target.signed ^ 2))) := by
  intro sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
    targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
    sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor
    sourceDetPositive sourceGaussianPositive sourceFloorPositive
    targetDetPositive targetGaussianPositive targetFloorPositive
    sourceReadbacks targetReadbacks sourceDenominators targetDenominators sourceMetricFloor targetMetricFloor
    _sourceFactor _targetFactor _sourceNonnegative _targetNonnegative sourceSaved targetSaved
    sourceDepth targetDepth horizontal vertical image pairs
    pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal imageWithin
    secant secantNonzero imageWeight point _mapAdmitted data sourceAdmitted targetAdmitted
    sourceValues targetValues third thirdValues sourceInside targetInside
    sourceSpanPositive targetSpanPositive candidateStage candidate sourceLater targetLater
    selected selectedOriginal magnitudePositive jacobianBound defect jacobianPaid geometricPaid
  let sourceCoefficient := rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
    sourceDetLower sourceGaussianLower sourceFloor / 2 - 1
  let targetCoefficient := rationalFactor imageRoot targetDN targetDD targetGN targetGD
    targetDetLower targetGaussianLower targetFloor / 2 - 1
  let energy := fun (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) =>
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.bank.samples[j.val]'j.isLt
    PreparedRectangleOverlap.content pair.2 target.box * (secant pair.1)⁻¹ ^ 2 *
      (sourceCoefficient * pair.1.span ^ 2 + jacobianBound i j * targetCoefficient * target.span ^ 2 +
        (defect i j) ^ 2 * target.signed ^ 2)
  have localBound (i : Fin pairs.length) (j : Fin targetSaved.bank.samples.length) :
      PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2 (targetSaved.bank.samples[j.val]'j.isLt).box *
        ((pairs[i.val]'i.isLt).1.signed / secant (pairs[i.val]'i.isLt).1 -
          (targetSaved.bank.samples[j.val]'j.isLt).signed) ^ 2 ≤ 3 * energy i j := by
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.bank.samples[j.val]'j.isLt
    let weight := PreparedRectangleOverlap.content pair.2 target.box
    have weightNonnegative := PreparedRectangleOverlap.content_nonnegative pair.2 target.box
    by_cases zero : weight = 0
    · have first : weight * (pair.1.signed / secant pair.1 - target.signed) ^ 2 = 0 := by
        rewrite [zero]
        exact Fraction.Field.zero_mul_direct _
      have last : 3 * energy i j = 0 := by
        dsimp only [energy]
        change 3 * (weight * _ * _) = 0
        rewrite [zero, Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct,
          Fraction.Field.mul_zero_direct]
        rfl
      exact first.trans_le ((Basic.le_refl 0).trans_eq last.symm)
    · have positive : 0 < weight :=
        ⟨weightNonnegative, fun reverse => zero (Basic.le_antisymm weight 0 reverse weightNonnegative)⟩
      have sourceMember := Map.mem_map_of_mem (f := Prod.fst) (List.getElem_mem i.isLt)
      rewrite [pairSources] at sourceMember
      have targetMember := List.getElem_mem j.isLt
      let actual := data i j positive
      let source := sourceValues i j positive
      let last := targetValues i j positive
      let row := selected i j positive
      have density := Sample.pullbackBracket_bounds actual pullback last source pair.1 target
        (sourceSpanPositive i) (targetSpanPositive j) (candidateStage i j positive) (candidate i j positive)
        (sourceLater i j positive) (targetLater i j positive) (1 : Rational) (by decide : (1 : Rational) * 1 = 1)
        (magnitudePositive i j positive)
      rewrite [← selectedOriginal i j positive] at density
      have firstReading := density_reading_sq_le_of_rational sourceRoot sourceDet sourceGaussian
        sourceDN sourceDD sourceGN sourceGD sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
        sourceDetLower sourceGaussianLower sourceFloor sourceDetPositive sourceGaussianPositive sourceFloorPositive
        sourceReadbacks sourceDenominators sourceMetricFloor sourceSaved pair.1 sourceMember
        (point i j positive) (sourceAdmitted i j positive) source (sourceInside i j positive)
        (((1 : Rational) * actual.factor) * row.2.upper) density.2.2.1 density.2.2.2.1 density.2.2.2.2.1
      have lastReading := density_reading_sq_le_of_rational imageRoot targetDet targetGaussian
        targetDN targetDD targetGN targetGD targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
        targetDetLower targetGaussianLower targetFloor targetDetPositive targetGaussianPositive targetFloorPositive
        targetReadbacks targetDenominators targetMetricFloor targetSaved target targetMember
        actual.image (targetAdmitted i j positive) last (targetInside i j positive)
        row.2.upper row.2.upper_positive row.2.value_lt_upper_square.le density.2.2.2.2.2
      have compared := Sample.secant_pullback_sq_le actual pullback last source third (thirdValues i j positive)
        pair.1 target row.2 (1 : Rational) (secant pair.1) (sourceCoefficient * pair.1.span ^ 2)
        (targetCoefficient * target.span ^ 2) (defect i j) (by decide : (1 : Rational) * 1 = 1)
        (magnitudePositive i j positive)
        (secantNonzero pair (List.getElem_mem i.isLt)) firstReading lastReading (geometricPaid i j positive)
      have targetNonnegative : 0 ≤ targetCoefficient * target.span ^ 2 :=
        (Arithmetic.sq_nonneg_direct _).trans lastReading
      have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct (jacobianPaid i j positive)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (secant pair.1)⁻¹) targetNonnegative)
      have targetTerm : (((1 : Rational) * actual.factor) / secant pair.1) ^ 2 *
          (targetCoefficient * target.span ^ 2) ≤
          jacobianBound i j * ((secant pair.1)⁻¹ ^ 2 * (targetCoefficient * target.span ^ 2)) := by
        have original : (((1 : Rational) * actual.factor) / secant pair.1) ^ 2 *
            (targetCoefficient * target.span ^ 2) =
            actual.factor ^ 2 * ((secant pair.1)⁻¹ ^ 2 * (targetCoefficient * target.span ^ 2)) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          calc
            _ = ((1 : Rational) * (1 : Rational)) *
                (actual.factor ^ 2 * ((secant pair.1)⁻¹ ^ 2 * (targetCoefficient * target.span ^ 2))) := by ring1
            _ = _ := by
              rewrite [(by decide : (1 : Rational) * 1 = 1)]
              exact Fraction.Field.one_mul _
        exact original.trans_le scaled
      have pointwise := compared.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) targetTerm)
          (Basic.le_refl _)) (by decide : (0 : Rational) ≤ 3))
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct pointwise weightNonnegative).trans_eq (by
        dsimp only [energy]
        change weight * _ = 3 * (weight * _ * _)
        ring1)
  have pointwise := Order.IndexedBudget.sumFin_le (fun i : Fin pairs.length =>
    Order.IndexedBudget.sumFin_le (fun j : Fin targetSaved.bank.samples.length => localBound i j))
  have extracted : sumFin (fun i : Fin pairs.length =>
      sumFin (fun j : Fin targetSaved.bank.samples.length => 3 * energy i j)) =
        3 * sumFin (fun i => sumFin (energy i)) :=
    (sumFin_congr (fun i => sumFin_mul_left 3 (energy i))).trans (sumFin_mul_left 3 _)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct (pointwise.trans_eq extracted)
    (Content.boxContent_nonneg imageRoot)
  exact (sourceSaved.bank.mapped_increasing_difference_sq_le targetSaved.bank sourceDepth targetDepth
    sourceRoot imageRoot
    horizontal vertical image pairs pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal
    imageWithin secant secantNonzero imageWeight).trans (weighted.trans_eq (by dsimp only [energy]; ring1))

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.List

namespace Reachable

/-- Raw coefficient and geometric ceilings derive a two-width rate for independent physical banks.

Each original trajectory retains its own initial uniform span and positive
width. Its actual current width pays its mesh, while genuine inverse-secant,
Jacobian and secant-defect bounds control the same overlap energy. Both
coefficient factors and the target reading ceiling are derived from the
retained Horner/floor data; no physical discrepancy is an input.
-/
theorem mapped_density_rate_sq_le_of_rational
    {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    (sourceRoot imageRoot : Box)
    (sourceDet sourceGaussian targetDet targetGaussian : RationalFunction 2)
    (sourceDN sourceDD sourceGN sourceGD targetDN targetDD targetGN targetGD : Horner) :
    sourceDN = Sparse.Bounds.bounds sourceDet.numerator sourceRoot.coordinateSqBound →
    sourceDD = Sparse.Bounds.bounds sourceDet.denominator sourceRoot.coordinateSqBound →
    sourceGN = Sparse.Bounds.bounds sourceGaussian.numerator sourceRoot.coordinateSqBound →
    sourceGD = Sparse.Bounds.bounds sourceGaussian.denominator sourceRoot.coordinateSqBound →
    targetDN = Sparse.Bounds.bounds targetDet.numerator imageRoot.coordinateSqBound →
    targetDD = Sparse.Bounds.bounds targetDet.denominator imageRoot.coordinateSqBound →
    targetGN = Sparse.Bounds.bounds targetGaussian.numerator imageRoot.coordinateSqBound →
    targetGD = Sparse.Bounds.bounds targetGaussian.denominator imageRoot.coordinateSqBound →
    ∀ (sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor : Rational),
    0 < sourceDetLower → 0 < sourceGaussianLower → 0 < sourceFloor →
    0 < targetDetLower → 0 < targetGaussianLower → 0 < targetFloor →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDet.eval (Point.environment point) = values.data.form.determinant ∧
      sourceGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDet.eval (Point.environment point) = values.data.form.determinant ∧
      targetGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ point : Point Rational, sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDetLower ≤ sourceDet.denominator.eval (Point.environment point) ^ 2 ∧
      sourceGaussianLower ≤ sourceGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ point : Point Rational, imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDetLower ≤ targetDet.denominator.eval (Point.environment point) ^ 2 ∧
      targetGaussianLower ≤ targetGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceFloor ^ 2 ≤ values.data.form.determinant) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetFloor ^ 2 ≤ values.data.form.determinant) →
    ∀ {sourceFactor targetFactor : Rational} {sourceNonnegative : 0 ≤ sourceFactor}
      {targetNonnegative : 0 ≤ targetFactor}
      (sourceAdmission : ∀ point : Point Rational, sourceRoot.Contains ⟨point.x, point.y⟩ →
        pullback.source.Admitted point)
      (targetAdmission : ∀ point : Point Rational, imageRoot.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
      (sourceBounds : LocalBounds (expressions := sourceExpressions)
        sourceRoot (rationalAllowance sourceDN sourceDetLower) sourceFactor)
      (targetBounds : LocalBounds (expressions := targetExpressions)
        imageRoot (rationalAllowance targetDN targetDetLower) targetFactor)
      (sourceInitial : On (expressions := sourceExpressions) (factor := sourceFactor)
        (nonnegative := sourceNonnegative) sourceRoot (rationalAllowance sourceDN sourceDetLower))
      (targetInitial : On (expressions := targetExpressions) (factor := targetFactor)
        (nonnegative := targetNonnegative) imageRoot (rationalAllowance targetDN targetDetLower))
      (sourceSaved : Reachable sourceAdmission sourceBounds sourceInitial)
      (targetSaved : Reachable targetAdmission targetBounds targetInitial)
      (sourceSpan targetSpan : Rational),
    (∀ sample ∈ sourceInitial.bank.samples, sample.span = sourceSpan) →
    (∀ sample ∈ targetInitial.bank.samples, sample.span = targetSpan) →
    0 < sourceInitial.bank.bound.width →
    0 < targetInitial.bank.bound.width →
    ∀ (sourceDepth targetDepth : Nat) (horizontal vertical : Rational → Rational)
      (image : List Box) (pairs : List (Sample sourceExpressions × Box)),
    pairs.map Prod.fst = sourceSaved.val.bank.samples →
    pairs.map Prod.snd = image →
    sourceSaved.val.bank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot →
    targetSaved.val.bank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot →
    List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower)
      (sourceSaved.val.bank.samples.map Sample.box) image →
    (imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧ imageRoot.yLower = vertical sourceRoot.yUpper ∧
      imageRoot.yUpper = vertical sourceRoot.yLower) →
    (∀ piece ∈ image, piece.Refines imageRoot) →
    ∀ (secant : Sample sourceExpressions → Rational),
    (∀ pair ∈ pairs, secant pair.1 ≠ 0) →
    (∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) →
    ∀ (point : (i : Fin pairs.length) → (j : Fin targetSaved.val.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.val.bank.samples[j.val]'j.isLt).box → Point Rational)
      (mapAdmitted : ∀ i j positive, mapExpressions.Admitted (point i j positive))
      (data : ∀ i j positive, RationalMap.Differential mapExpressions (point i j positive) (mapAdmitted i j positive))
      (sourceAdmitted : ∀ i j positive, pullback.source.Admitted (point i j positive))
      (targetAdmitted : ∀ i j positive, metric.Admitted (data i j positive).image),
    (∀ i j positive, Values sourceExpressions (point i j positive) (sourceAdmitted i j positive)) →
    ∀ (targetValues : ∀ i j positive, Values targetExpressions (data i j positive).image (targetAdmitted i j positive))
      (third : RationalMap.ThirdDerivatives mapExpressions),
    (∀ i j positive, third.Values (data i j positive)) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) positive,
      (pairs[i.val]'i.isLt).1.box.Contains ⟨(point i j positive).x, (point i j positive).y⟩) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) positive,
      (targetSaved.val.bank.samples[j.val]'j.isLt).box.Contains
        ⟨(data i j positive).image.x, (data i j positive).image.y⟩) →
    ∀ (sourceSpanPositive : ∀ i, 0 < (pairs[i.val]'i.isLt).1.span)
      (targetSpanPositive : ∀ j, 0 < (targetSaved.val.bank.samples[j.val]'j.isLt).span)
      (candidateStage : (i : Fin pairs.length) → (j : Fin targetSaved.val.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.val.bank.samples[j.val]'j.isLt).box → Nat)
      (candidate : ∀ i j positive, Bracket (targetValues i j positive) (candidateStage i j positive)),
    (∀ i j positive, (pairs[i.val]'i.isLt).1.stage ≤ candidateStage i j positive) →
    (∀ i j positive, (targetSaved.val.bank.samples[j.val]'j.isLt).stage ≤ candidateStage i j positive) →
    ∀ (selected : ∀ i j positive, (stage : Nat) × Bracket (targetValues i j positive) stage),
    (∀ i j positive, selected i j positive =
      Sample.pullbackBracket (data i j positive) pullback (targetValues i j positive)
        (pairs[i.val]'i.isLt).1 (targetSaved.val.bank.samples[j.val]'j.isLt)
        (sourceSpanPositive i) (targetSpanPositive j) (candidateStage i j positive) (candidate i j positive)) →
    ∀ (orientation : Rational), orientation * orientation = 1 →
    (∀ i j positive, 0 < orientation * (data i j positive).factor) →
    ∀ (jacobianBound defect : Fin pairs.length → Fin targetSaved.val.bank.samples.length → Rational),
    (∀ i j positive, (data i j positive).factor ^ 2 ≤ jacobianBound i j) →
    (∀ i j positive,
      (orientation * (data i j positive).factor - secant (pairs[i.val]'i.isLt).1) ^ 2 ≤ (defect i j) ^ 2) →
    ∀ (inverseCeiling jacobianCeiling slope : Rational),
    0 ≤ inverseCeiling → 0 ≤ jacobianCeiling →
    (∀ pair ∈ pairs, (secant pair.1)⁻¹ ^ 2 ≤ inverseCeiling) →
    (∀ i j, jacobianBound i j ≤ jacobianCeiling) →
    (∀ i j, (defect i j) ^ 2 ≤ slope ^ 2 * (pairs[i.val]'i.isLt).1.span ^ 2) →
    (sourceSaved.val.bank.signed - targetSaved.val.bank.signed) ^ 2 ≤
      3 * (Content.boxContent imageRoot) ^ 2 * inverseCeiling *
        (((rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
              sourceDetLower sourceGaussianLower sourceFloor / 2 - 1) + slope ^ 2 *
            ((targetGN.value / targetGaussianLower) *
              (targetDN.value / targetDetLower + 1 + PreparedBoxPartitions.span imageRoot))) *
            (sourceSpan / sourceInitial.bank.bound.width) ^ 2 * sourceSaved.val.bank.bound.width ^ 2 +
          jacobianCeiling * (rationalFactor imageRoot targetDN targetDD targetGN targetGD
              targetDetLower targetGaussianLower targetFloor / 2 - 1) *
            (targetSpan / targetInitial.bank.bound.width) ^ 2 * targetSaved.val.bank.bound.width ^ 2) := by
  intro sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
    targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
    sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor
    sourceDetPositive sourceGaussianPositive sourceFloorPositive
    targetDetPositive targetGaussianPositive targetFloorPositive
    sourceReadbacks targetReadbacks sourceDenominators targetDenominators sourceMetricFloor targetMetricFloor
    _sourceFactor _targetFactor _sourceNonnegative _targetNonnegative
    sourceAdmission targetAdmission sourceBounds targetBounds sourceInitial targetInitial sourceSaved targetSaved
    sourceSpan targetSpan sourceUniform targetUniform sourceWidthPositive targetWidthPositive
    sourceDepth targetDepth horizontal vertical image pairs
    pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal imageWithin
    secant secantNonzero imageWeight point mapAdmitted data sourceAdmitted targetAdmitted
    sourceValues targetValues third thirdValues sourceInside targetInside
    sourceSpanPositive targetSpanPositive candidateStage candidate sourceLater targetLater
    selected selectedOriginal orientation orientationSquare magnitudePositive
    jacobianBound defect jacobianPaid geometricPaid
    inverseCeiling jacobianCeiling slope _inverseNonnegative jacobianNonnegative
    inversePaid jacobianUniform defectUniform
  let sourceCoefficient := rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
    sourceDetLower sourceGaussianLower sourceFloor / 2 - 1
  let targetCoefficient := rationalFactor imageRoot targetDN targetDD targetGN targetGD
    targetDetLower targetGaussianLower targetFloor / 2 - 1
  let readingBound := (targetGN.value / targetGaussianLower) *
    (targetDN.value / targetDetLower + 1 + PreparedBoxPartitions.span imageRoot)
  let sourceRadius := sourceSpan / sourceInitial.bank.bound.width * sourceSaved.val.bank.bound.width
  let targetRadius := targetSpan / targetInitial.bank.bound.width * targetSaved.val.bank.bound.width
  let uniform := (sourceCoefficient + slope ^ 2 * readingBound) * sourceRadius ^ 2 +
    jacobianCeiling * targetCoefficient * targetRadius ^ 2
  have sourceLower := rationalFactor_lower sourceRoot sourceDet sourceGaussian sourceDN sourceDD sourceGN sourceGD
    sourceDNOriginal sourceGNOriginal sourceGDOriginal sourceDetLower sourceGaussianLower sourceFloor
    sourceDetPositive sourceGaussianPositive
  have targetLower := rationalFactor_lower imageRoot targetDet targetGaussian targetDN targetDD targetGN targetGD
    targetDNOriginal targetGNOriginal targetGDOriginal targetDetLower targetGaussianLower targetFloor
    targetDetPositive targetGaussianPositive
  have firstNonnegative : 0 ≤ sourceCoefficient := Arithmetic.sub_nonneg_direct
    ((show (1 : Rational) = 2 / 2 by decide).trans_le
      (Field.divide_mono sourceLower (by decide : (0 : Rational) < 2)))
  have lastNonnegative : 0 ≤ targetCoefficient := Arithmetic.sub_nonneg_direct
    ((show (1 : Rational) = 2 / 2 by decide).trans_le
      (Field.divide_mono targetLower (by decide : (0 : Rational) < 2)))
  have detNonnegative := (Sparse.Bounds.nonnegative targetDet.numerator imageRoot.coordinateSqBound
    imageRoot.coordinateSqBound_nonneg).1
  have gaussianNonnegative := (Sparse.Bounds.nonnegative targetGaussian.numerator imageRoot.coordinateSqBound
    imageRoot.coordinateSqBound_nonneg).1
  rewrite [← targetDNOriginal] at detNonnegative
  rewrite [← targetGNOriginal] at gaussianNonnegative
  have readingNonnegative : 0 ≤ readingBound := Arithmetic.mul_nonneg_direct
    (Field.div_nonneg_direct gaussianNonnegative targetGaussianPositive.le)
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Field.div_nonneg_direct detNonnegative targetDetPositive.le)
        (by decide : (0 : Rational) ≤ 1)) (PreparedBoxPartitions.span_nonnegative imageRoot))
  have uniformNonnegative : 0 ≤ uniform := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.add_le_add_direct firstNonnegative
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct slope) readingNonnegative))
      (Arithmetic.sq_nonneg_direct sourceRadius))
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct jacobianNonnegative lastNonnegative)
      (Arithmetic.sq_nonneg_direct targetRadius))
  have recover (value span width current : Rational) (nonzero : width ≠ 0)
      (original : value * width = span * current) : value = span / width * current := by
    calc
      _ = value * (width * width⁻¹) := by rewrite [Fraction.Field.mul_inv_cancel _ nonzero]; ring1
      _ = (value * width) * width⁻¹ := by ring1
      _ = (span * current) * width⁻¹ := congrArg (fun value : Rational => value * width⁻¹) original
      _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  have sourceMember (i : Fin pairs.length) : (pairs[i.val]'i.isLt).1 ∈ sourceSaved.val.bank.samples := by
    have member := Map.mem_map_of_mem (f := Prod.fst) (List.getElem_mem i.isLt)
    rewrite [pairSources] at member
    exact member
  have firstSpan (i : Fin pairs.length) : (pairs[i.val]'i.isLt).1.span = sourceRadius :=
    recover _ _ _ _ sourceWidthPositive.ne'
      (span_width sourceAdmission sourceBounds sourceInitial sourceSaved sourceSpan sourceUniform
        _ (sourceMember i))
  have lastSpan (j : Fin targetSaved.val.bank.samples.length) :
      (targetSaved.val.bank.samples[j.val]'j.isLt).span = targetRadius :=
    recover _ _ _ _ targetWidthPositive.ne'
      (span_width targetAdmission targetBounds targetInitial targetSaved targetSpan targetUniform
        _ (List.getElem_mem j.isLt))
  have reading (j : Fin targetSaved.val.bank.samples.length) :
      (targetSaved.val.bank.samples[j.val]'j.isLt).signed ^ 2 ≤ readingBound := by
    let sample := targetSaved.val.bank.samples[j.val]'j.isLt
    have within := (targetSaved.val.conditions sample (List.getElem_mem j.isLt)).1.contains sample.point_contains
    have floors := targetDenominators sample.point within
    have original := targetReadbacks sample.point sample.admitted sample.values within
    exact signed_sq_le_of_rational imageRoot targetDet targetGaussian targetDN targetGN
      targetDNOriginal targetGNOriginal targetDetLower targetGaussianLower targetDetPositive targetGaussianPositive
      targetSaved.val sample (List.getElem_mem j.isLt) floors.1 floors.2 original.1 original.2
  let weights := fun (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) =>
    PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2 (targetSaved.val.bank.samples[j.val]'j.isLt).box
  let energy := fun (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) =>
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.val.bank.samples[j.val]'j.isLt
    weights i j * (secant pair.1)⁻¹ ^ 2 *
      (sourceCoefficient * pair.1.span ^ 2 + jacobianBound i j * targetCoefficient * target.span ^ 2 +
        (defect i j) ^ 2 * target.signed ^ 2)
  have entryBound (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) :
      energy i j ≤ weights i j * (inverseCeiling * uniform) := by
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.val.bank.samples[j.val]'j.isLt
    have targetTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct (jacobianUniform i j)
      (Arithmetic.mul_nonneg_direct lastNonnegative (Arithmetic.sq_nonneg_direct target.span))
    have targetPaid : jacobianBound i j * targetCoefficient * target.span ^ 2 ≤
        jacobianCeiling * targetCoefficient * target.span ^ 2 :=
      (show jacobianBound i j * targetCoefficient * target.span ^ 2 =
        jacobianBound i j * (targetCoefficient * target.span ^ 2) by ring1).trans_le
        (targetTerm.trans_eq (show jacobianCeiling * (targetCoefficient * target.span ^ 2) =
          jacobianCeiling * targetCoefficient * target.span ^ 2 by ring1))
    have defectFirst := Arithmetic.mul_le_mul_of_nonneg_right_direct (defectUniform i j)
      (Arithmetic.sq_nonneg_direct target.signed)
    have defectLast := Arithmetic.mul_le_mul_of_nonneg_left_direct (reading j)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct slope) (Arithmetic.sq_nonneg_direct pair.1.span))
    have inner : sourceCoefficient * pair.1.span ^ 2 +
        jacobianBound i j * targetCoefficient * target.span ^ 2 + (defect i j) ^ 2 * target.signed ^ 2 ≤
        uniform := by
      have actual := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl (sourceCoefficient * pair.1.span ^ 2))
          targetPaid) (defectFirst.trans defectLast)
      exact actual.trans_eq (by
        change _ + _ + _ = (sourceCoefficient + slope ^ 2 * readingBound) * sourceRadius ^ 2 +
          jacobianCeiling * targetCoefficient * targetRadius ^ 2
        rewrite [firstSpan i, lastSpan j]
        ring1)
    have first := Arithmetic.mul_le_mul_of_nonneg_left_direct inner
      (Arithmetic.sq_nonneg_direct (secant pair.1)⁻¹)
    have last := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (inversePaid pair (List.getElem_mem i.isLt)) uniformNonnegative
    exact (show energy i j = weights i j * ((secant pair.1)⁻¹ ^ 2 *
      (sourceCoefficient * pair.1.span ^ 2 + jacobianBound i j * targetCoefficient * target.span ^ 2 +
        (defect i j) ^ 2 * target.signed ^ 2)) by dsimp only [energy]; ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (first.trans last)
        (PreparedRectangleOverlap.content_nonnegative pair.2 target.box))
  have summed := Order.IndexedBudget.sumFin_le (fun i : Fin pairs.length =>
    Order.IndexedBudget.sumFin_le (fun j : Fin targetSaved.val.bank.samples.length => entryBound i j))
  have extracted : sumFin (fun i => sumFin (fun j => weights i j * (inverseCeiling * uniform))) =
      sumFin (fun i => sumFin (weights i)) * (inverseCeiling * uniform) :=
    (sumFin_congr (fun i => sumFin_mul_right (weights i) (inverseCeiling * uniform))).trans
      (sumFin_mul_right _ (inverseCeiling * uniform))
  have mass := (sourceSaved.val.bank.mapped_difference targetSaved.val.bank sourceDepth targetDepth
    sourceRoot imageRoot horizontal vertical image pairs pairSources pairImages sourceOriginal targetOriginal
    aligned rootOriginal imageWithin secant secantNonzero imageWeight).2
  have complete := (summed.trans_eq extracted).trans_eq
    (congrArg (fun value : Rational => value * (inverseCeiling * uniform)) mass)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct complete
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) (Content.boxContent_nonneg imageRoot))
  have physical := mapped_density_difference_sq_le_of_rational pullback sourceRoot imageRoot
    sourceDet sourceGaussian targetDet targetGaussian sourceDN sourceDD sourceGN sourceGD
    targetDN targetDD targetGN targetGD
    sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
    targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
    sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor
    sourceDetPositive sourceGaussianPositive sourceFloorPositive
    targetDetPositive targetGaussianPositive targetFloorPositive
    sourceReadbacks targetReadbacks sourceDenominators targetDenominators sourceMetricFloor targetMetricFloor
    sourceSaved.val targetSaved.val sourceDepth targetDepth horizontal vertical image pairs pairSources pairImages
    sourceOriginal targetOriginal aligned rootOriginal imageWithin secant secantNonzero imageWeight
    point mapAdmitted data
    sourceAdmitted targetAdmitted sourceValues targetValues third thirdValues sourceInside targetInside
    sourceSpanPositive targetSpanPositive candidateStage candidate sourceLater targetLater selected selectedOriginal
    orientation orientationSquare magnitudePositive jacobianBound defect jacobianPaid geometricPaid
  exact physical.trans (weighted.trans_eq (by
    change 3 * Content.boxContent imageRoot * (Content.boxContent imageRoot * (inverseCeiling * uniform)) =
      3 * (Content.boxContent imageRoot) ^ 2 * inverseCeiling *
        ((sourceCoefficient + slope ^ 2 * readingBound) *
            (sourceSpan / sourceInitial.bank.bound.width) ^ 2 * sourceSaved.val.bank.bound.width ^ 2 +
          jacobianCeiling * targetCoefficient *
            (targetSpan / targetInitial.bank.bound.width) ^ 2 * targetSaved.val.bank.bound.width ^ 2)
    dsimp only [uniform, sourceRadius, targetRadius]
    ring1))

/-- Increasing endpoints: Raw coefficient and geometric ceilings derive a two-width rate for independent physical banks.

Each original trajectory retains its own initial uniform span and positive
width. Its actual current width pays its mesh, while genuine inverse-secant,
Jacobian and secant-defect bounds control the same overlap energy. Both
coefficient factors and the target reading ceiling are derived from the
retained Horner/floor data; no physical discrepancy is an input.
-/
theorem mapped_increasing_density_rate_sq_le_of_rational
    {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    (sourceRoot imageRoot : Box)
    (sourceDet sourceGaussian targetDet targetGaussian : RationalFunction 2)
    (sourceDN sourceDD sourceGN sourceGD targetDN targetDD targetGN targetGD : Horner) :
    sourceDN = Sparse.Bounds.bounds sourceDet.numerator sourceRoot.coordinateSqBound →
    sourceDD = Sparse.Bounds.bounds sourceDet.denominator sourceRoot.coordinateSqBound →
    sourceGN = Sparse.Bounds.bounds sourceGaussian.numerator sourceRoot.coordinateSqBound →
    sourceGD = Sparse.Bounds.bounds sourceGaussian.denominator sourceRoot.coordinateSqBound →
    targetDN = Sparse.Bounds.bounds targetDet.numerator imageRoot.coordinateSqBound →
    targetDD = Sparse.Bounds.bounds targetDet.denominator imageRoot.coordinateSqBound →
    targetGN = Sparse.Bounds.bounds targetGaussian.numerator imageRoot.coordinateSqBound →
    targetGD = Sparse.Bounds.bounds targetGaussian.denominator imageRoot.coordinateSqBound →
    ∀ (sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor : Rational),
    0 < sourceDetLower → 0 < sourceGaussianLower → 0 < sourceFloor →
    0 < targetDetLower → 0 < targetGaussianLower → 0 < targetFloor →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDet.eval (Point.environment point) = values.data.form.determinant ∧
      sourceGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDet.eval (Point.environment point) = values.data.form.determinant ∧
      targetGaussian.eval (Point.environment point) = values.curvature.gaussian) →
    (∀ point : Point Rational, sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceDetLower ≤ sourceDet.denominator.eval (Point.environment point) ^ 2 ∧
      sourceGaussianLower ≤ sourceGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ point : Point Rational, imageRoot.Contains ⟨point.x, point.y⟩ →
      targetDetLower ≤ targetDet.denominator.eval (Point.environment point) ^ 2 ∧
      targetGaussianLower ≤ targetGaussian.denominator.eval (Point.environment point) ^ 2) →
    (∀ (point : Point Rational) (admitted : pullback.source.Admitted point)
      (values : Values sourceExpressions point admitted), sourceRoot.Contains ⟨point.x, point.y⟩ →
      sourceFloor ^ 2 ≤ values.data.form.determinant) →
    (∀ (point : Point Rational) (admitted : metric.Admitted point)
      (values : Values targetExpressions point admitted), imageRoot.Contains ⟨point.x, point.y⟩ →
      targetFloor ^ 2 ≤ values.data.form.determinant) →
    ∀ {sourceFactor targetFactor : Rational} {sourceNonnegative : 0 ≤ sourceFactor}
      {targetNonnegative : 0 ≤ targetFactor}
      (sourceAdmission : ∀ point : Point Rational, sourceRoot.Contains ⟨point.x, point.y⟩ →
        pullback.source.Admitted point)
      (targetAdmission : ∀ point : Point Rational, imageRoot.Contains ⟨point.x, point.y⟩ → metric.Admitted point)
      (sourceBounds : LocalBounds (expressions := sourceExpressions)
        sourceRoot (rationalAllowance sourceDN sourceDetLower) sourceFactor)
      (targetBounds : LocalBounds (expressions := targetExpressions)
        imageRoot (rationalAllowance targetDN targetDetLower) targetFactor)
      (sourceInitial : On (expressions := sourceExpressions) (factor := sourceFactor)
        (nonnegative := sourceNonnegative) sourceRoot (rationalAllowance sourceDN sourceDetLower))
      (targetInitial : On (expressions := targetExpressions) (factor := targetFactor)
        (nonnegative := targetNonnegative) imageRoot (rationalAllowance targetDN targetDetLower))
      (sourceSaved : Reachable sourceAdmission sourceBounds sourceInitial)
      (targetSaved : Reachable targetAdmission targetBounds targetInitial)
      (sourceSpan targetSpan : Rational),
    (∀ sample ∈ sourceInitial.bank.samples, sample.span = sourceSpan) →
    (∀ sample ∈ targetInitial.bank.samples, sample.span = targetSpan) →
    0 < sourceInitial.bank.bound.width →
    0 < targetInitial.bank.bound.width →
    ∀ (sourceDepth targetDepth : Nat) (horizontal vertical : Rational → Rational)
      (image : List Box) (pairs : List (Sample sourceExpressions × Box)),
    pairs.map Prod.fst = sourceSaved.val.bank.samples →
    pairs.map Prod.snd = image →
    sourceSaved.val.bank.samples.map Sample.box = PreparedBoxPartitions.cells sourceDepth sourceRoot →
    targetSaved.val.bank.samples.map Sample.box = PreparedBoxPartitions.cells targetDepth imageRoot →
    List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper)
      (sourceSaved.val.bank.samples.map Sample.box) image →
    (imageRoot.xLower = horizontal sourceRoot.xLower ∧
      imageRoot.xUpper = horizontal sourceRoot.xUpper ∧ imageRoot.yLower = vertical sourceRoot.yLower ∧
      imageRoot.yUpper = vertical sourceRoot.yUpper) →
    (∀ piece ∈ image, piece.Refines imageRoot) →
    ∀ (secant : Sample sourceExpressions → Rational),
    (∀ pair ∈ pairs, secant pair.1 ≠ 0) →
    (∀ pair ∈ pairs, Content.boxContent pair.2 = secant pair.1 * pair.1.weight) →
    ∀ (point : (i : Fin pairs.length) → (j : Fin targetSaved.val.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.val.bank.samples[j.val]'j.isLt).box → Point Rational)
      (mapAdmitted : ∀ i j positive, mapExpressions.Admitted (point i j positive))
      (data : ∀ i j positive, RationalMap.Differential mapExpressions (point i j positive) (mapAdmitted i j positive))
      (sourceAdmitted : ∀ i j positive, pullback.source.Admitted (point i j positive))
      (targetAdmitted : ∀ i j positive, metric.Admitted (data i j positive).image),
    (∀ i j positive, Values sourceExpressions (point i j positive) (sourceAdmitted i j positive)) →
    ∀ (targetValues : ∀ i j positive, Values targetExpressions (data i j positive).image (targetAdmitted i j positive))
      (third : RationalMap.ThirdDerivatives mapExpressions),
    (∀ i j positive, third.Values (data i j positive)) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) positive,
      (pairs[i.val]'i.isLt).1.box.Contains ⟨(point i j positive).x, (point i j positive).y⟩) →
    (∀ (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) positive,
      (targetSaved.val.bank.samples[j.val]'j.isLt).box.Contains
        ⟨(data i j positive).image.x, (data i j positive).image.y⟩) →
    ∀ (sourceSpanPositive : ∀ i, 0 < (pairs[i.val]'i.isLt).1.span)
      (targetSpanPositive : ∀ j, 0 < (targetSaved.val.bank.samples[j.val]'j.isLt).span)
      (candidateStage : (i : Fin pairs.length) → (j : Fin targetSaved.val.bank.samples.length) →
        0 < PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2
          (targetSaved.val.bank.samples[j.val]'j.isLt).box → Nat)
      (candidate : ∀ i j positive, Bracket (targetValues i j positive) (candidateStage i j positive)),
    (∀ i j positive, (pairs[i.val]'i.isLt).1.stage ≤ candidateStage i j positive) →
    (∀ i j positive, (targetSaved.val.bank.samples[j.val]'j.isLt).stage ≤ candidateStage i j positive) →
    ∀ (selected : ∀ i j positive, (stage : Nat) × Bracket (targetValues i j positive) stage),
    (∀ i j positive, selected i j positive =
      Sample.pullbackBracket (data i j positive) pullback (targetValues i j positive)
        (pairs[i.val]'i.isLt).1 (targetSaved.val.bank.samples[j.val]'j.isLt)
        (sourceSpanPositive i) (targetSpanPositive j) (candidateStage i j positive) (candidate i j positive)) →
    (∀ i j positive, 0 < (1 : Rational) * (data i j positive).factor) →
    ∀ (jacobianBound defect : Fin pairs.length → Fin targetSaved.val.bank.samples.length → Rational),
    (∀ i j positive, (data i j positive).factor ^ 2 ≤ jacobianBound i j) →
    (∀ i j positive,
      ((1 : Rational) * (data i j positive).factor - secant (pairs[i.val]'i.isLt).1) ^ 2 ≤ (defect i j) ^ 2) →
    ∀ (inverseCeiling jacobianCeiling slope : Rational),
    0 ≤ inverseCeiling → 0 ≤ jacobianCeiling →
    (∀ pair ∈ pairs, (secant pair.1)⁻¹ ^ 2 ≤ inverseCeiling) →
    (∀ i j, jacobianBound i j ≤ jacobianCeiling) →
    (∀ i j, (defect i j) ^ 2 ≤ slope ^ 2 * (pairs[i.val]'i.isLt).1.span ^ 2) →
    (sourceSaved.val.bank.signed - targetSaved.val.bank.signed) ^ 2 ≤
      3 * (Content.boxContent imageRoot) ^ 2 * inverseCeiling *
        (((rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
              sourceDetLower sourceGaussianLower sourceFloor / 2 - 1) + slope ^ 2 *
            ((targetGN.value / targetGaussianLower) *
              (targetDN.value / targetDetLower + 1 + PreparedBoxPartitions.span imageRoot))) *
            (sourceSpan / sourceInitial.bank.bound.width) ^ 2 * sourceSaved.val.bank.bound.width ^ 2 +
          jacobianCeiling * (rationalFactor imageRoot targetDN targetDD targetGN targetGD
              targetDetLower targetGaussianLower targetFloor / 2 - 1) *
            (targetSpan / targetInitial.bank.bound.width) ^ 2 * targetSaved.val.bank.bound.width ^ 2) := by
  intro sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
    targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
    sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor
    sourceDetPositive sourceGaussianPositive sourceFloorPositive
    targetDetPositive targetGaussianPositive targetFloorPositive
    sourceReadbacks targetReadbacks sourceDenominators targetDenominators sourceMetricFloor targetMetricFloor
    _sourceFactor _targetFactor _sourceNonnegative _targetNonnegative
    sourceAdmission targetAdmission sourceBounds targetBounds sourceInitial targetInitial sourceSaved targetSaved
    sourceSpan targetSpan sourceUniform targetUniform sourceWidthPositive targetWidthPositive
    sourceDepth targetDepth horizontal vertical image pairs
    pairSources pairImages sourceOriginal targetOriginal aligned rootOriginal imageWithin
    secant secantNonzero imageWeight point mapAdmitted data sourceAdmitted targetAdmitted
    sourceValues targetValues third thirdValues sourceInside targetInside
    sourceSpanPositive targetSpanPositive candidateStage candidate sourceLater targetLater
    selected selectedOriginal magnitudePositive jacobianBound defect jacobianPaid geometricPaid
    inverseCeiling jacobianCeiling slope _inverseNonnegative jacobianNonnegative
    inversePaid jacobianUniform defectUniform
  let sourceCoefficient := rationalFactor sourceRoot sourceDN sourceDD sourceGN sourceGD
    sourceDetLower sourceGaussianLower sourceFloor / 2 - 1
  let targetCoefficient := rationalFactor imageRoot targetDN targetDD targetGN targetGD
    targetDetLower targetGaussianLower targetFloor / 2 - 1
  let readingBound := (targetGN.value / targetGaussianLower) *
    (targetDN.value / targetDetLower + 1 + PreparedBoxPartitions.span imageRoot)
  let sourceRadius := sourceSpan / sourceInitial.bank.bound.width * sourceSaved.val.bank.bound.width
  let targetRadius := targetSpan / targetInitial.bank.bound.width * targetSaved.val.bank.bound.width
  let uniform := (sourceCoefficient + slope ^ 2 * readingBound) * sourceRadius ^ 2 +
    jacobianCeiling * targetCoefficient * targetRadius ^ 2
  have sourceLower := rationalFactor_lower sourceRoot sourceDet sourceGaussian sourceDN sourceDD sourceGN sourceGD
    sourceDNOriginal sourceGNOriginal sourceGDOriginal sourceDetLower sourceGaussianLower sourceFloor
    sourceDetPositive sourceGaussianPositive
  have targetLower := rationalFactor_lower imageRoot targetDet targetGaussian targetDN targetDD targetGN targetGD
    targetDNOriginal targetGNOriginal targetGDOriginal targetDetLower targetGaussianLower targetFloor
    targetDetPositive targetGaussianPositive
  have firstNonnegative : 0 ≤ sourceCoefficient := Arithmetic.sub_nonneg_direct
    ((show (1 : Rational) = 2 / 2 by decide).trans_le
      (Field.divide_mono sourceLower (by decide : (0 : Rational) < 2)))
  have lastNonnegative : 0 ≤ targetCoefficient := Arithmetic.sub_nonneg_direct
    ((show (1 : Rational) = 2 / 2 by decide).trans_le
      (Field.divide_mono targetLower (by decide : (0 : Rational) < 2)))
  have detNonnegative := (Sparse.Bounds.nonnegative targetDet.numerator imageRoot.coordinateSqBound
    imageRoot.coordinateSqBound_nonneg).1
  have gaussianNonnegative := (Sparse.Bounds.nonnegative targetGaussian.numerator imageRoot.coordinateSqBound
    imageRoot.coordinateSqBound_nonneg).1
  rewrite [← targetDNOriginal] at detNonnegative
  rewrite [← targetGNOriginal] at gaussianNonnegative
  have readingNonnegative : 0 ≤ readingBound := Arithmetic.mul_nonneg_direct
    (Field.div_nonneg_direct gaussianNonnegative targetGaussianPositive.le)
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Field.div_nonneg_direct detNonnegative targetDetPositive.le)
        (by decide : (0 : Rational) ≤ 1)) (PreparedBoxPartitions.span_nonnegative imageRoot))
  have uniformNonnegative : 0 ≤ uniform := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.add_le_add_direct firstNonnegative
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct slope) readingNonnegative))
      (Arithmetic.sq_nonneg_direct sourceRadius))
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct jacobianNonnegative lastNonnegative)
      (Arithmetic.sq_nonneg_direct targetRadius))
  have recover (value span width current : Rational) (nonzero : width ≠ 0)
      (original : value * width = span * current) : value = span / width * current := by
    calc
      _ = value * (width * width⁻¹) := by rewrite [Fraction.Field.mul_inv_cancel _ nonzero]; ring1
      _ = (value * width) * width⁻¹ := by ring1
      _ = (span * current) * width⁻¹ := congrArg (fun value : Rational => value * width⁻¹) original
      _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  have sourceMember (i : Fin pairs.length) : (pairs[i.val]'i.isLt).1 ∈ sourceSaved.val.bank.samples := by
    have member := Map.mem_map_of_mem (f := Prod.fst) (List.getElem_mem i.isLt)
    rewrite [pairSources] at member
    exact member
  have firstSpan (i : Fin pairs.length) : (pairs[i.val]'i.isLt).1.span = sourceRadius :=
    recover _ _ _ _ sourceWidthPositive.ne'
      (span_width sourceAdmission sourceBounds sourceInitial sourceSaved sourceSpan sourceUniform
        _ (sourceMember i))
  have lastSpan (j : Fin targetSaved.val.bank.samples.length) :
      (targetSaved.val.bank.samples[j.val]'j.isLt).span = targetRadius :=
    recover _ _ _ _ targetWidthPositive.ne'
      (span_width targetAdmission targetBounds targetInitial targetSaved targetSpan targetUniform
        _ (List.getElem_mem j.isLt))
  have reading (j : Fin targetSaved.val.bank.samples.length) :
      (targetSaved.val.bank.samples[j.val]'j.isLt).signed ^ 2 ≤ readingBound := by
    let sample := targetSaved.val.bank.samples[j.val]'j.isLt
    have within := (targetSaved.val.conditions sample (List.getElem_mem j.isLt)).1.contains sample.point_contains
    have floors := targetDenominators sample.point within
    have original := targetReadbacks sample.point sample.admitted sample.values within
    exact signed_sq_le_of_rational imageRoot targetDet targetGaussian targetDN targetGN
      targetDNOriginal targetGNOriginal targetDetLower targetGaussianLower targetDetPositive targetGaussianPositive
      targetSaved.val sample (List.getElem_mem j.isLt) floors.1 floors.2 original.1 original.2
  let weights := fun (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) =>
    PreparedRectangleOverlap.content (pairs[i.val]'i.isLt).2 (targetSaved.val.bank.samples[j.val]'j.isLt).box
  let energy := fun (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) =>
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.val.bank.samples[j.val]'j.isLt
    weights i j * (secant pair.1)⁻¹ ^ 2 *
      (sourceCoefficient * pair.1.span ^ 2 + jacobianBound i j * targetCoefficient * target.span ^ 2 +
        (defect i j) ^ 2 * target.signed ^ 2)
  have entryBound (i : Fin pairs.length) (j : Fin targetSaved.val.bank.samples.length) :
      energy i j ≤ weights i j * (inverseCeiling * uniform) := by
    let pair := pairs[i.val]'i.isLt
    let target := targetSaved.val.bank.samples[j.val]'j.isLt
    have targetTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct (jacobianUniform i j)
      (Arithmetic.mul_nonneg_direct lastNonnegative (Arithmetic.sq_nonneg_direct target.span))
    have targetPaid : jacobianBound i j * targetCoefficient * target.span ^ 2 ≤
        jacobianCeiling * targetCoefficient * target.span ^ 2 :=
      (show jacobianBound i j * targetCoefficient * target.span ^ 2 =
        jacobianBound i j * (targetCoefficient * target.span ^ 2) by ring1).trans_le
        (targetTerm.trans_eq (show jacobianCeiling * (targetCoefficient * target.span ^ 2) =
          jacobianCeiling * targetCoefficient * target.span ^ 2 by ring1))
    have defectFirst := Arithmetic.mul_le_mul_of_nonneg_right_direct (defectUniform i j)
      (Arithmetic.sq_nonneg_direct target.signed)
    have defectLast := Arithmetic.mul_le_mul_of_nonneg_left_direct (reading j)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct slope) (Arithmetic.sq_nonneg_direct pair.1.span))
    have inner : sourceCoefficient * pair.1.span ^ 2 +
        jacobianBound i j * targetCoefficient * target.span ^ 2 + (defect i j) ^ 2 * target.signed ^ 2 ≤
        uniform := by
      have actual := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl (sourceCoefficient * pair.1.span ^ 2))
          targetPaid) (defectFirst.trans defectLast)
      exact actual.trans_eq (by
        change _ + _ + _ = (sourceCoefficient + slope ^ 2 * readingBound) * sourceRadius ^ 2 +
          jacobianCeiling * targetCoefficient * targetRadius ^ 2
        rewrite [firstSpan i, lastSpan j]
        ring1)
    have first := Arithmetic.mul_le_mul_of_nonneg_left_direct inner
      (Arithmetic.sq_nonneg_direct (secant pair.1)⁻¹)
    have last := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (inversePaid pair (List.getElem_mem i.isLt)) uniformNonnegative
    exact (show energy i j = weights i j * ((secant pair.1)⁻¹ ^ 2 *
      (sourceCoefficient * pair.1.span ^ 2 + jacobianBound i j * targetCoefficient * target.span ^ 2 +
        (defect i j) ^ 2 * target.signed ^ 2)) by dsimp only [energy]; ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (first.trans last)
        (PreparedRectangleOverlap.content_nonnegative pair.2 target.box))
  have summed := Order.IndexedBudget.sumFin_le (fun i : Fin pairs.length =>
    Order.IndexedBudget.sumFin_le (fun j : Fin targetSaved.val.bank.samples.length => entryBound i j))
  have extracted : sumFin (fun i => sumFin (fun j => weights i j * (inverseCeiling * uniform))) =
      sumFin (fun i => sumFin (weights i)) * (inverseCeiling * uniform) :=
    (sumFin_congr (fun i => sumFin_mul_right (weights i) (inverseCeiling * uniform))).trans
      (sumFin_mul_right _ (inverseCeiling * uniform))
  have mass := (sourceSaved.val.bank.mapped_increasing_difference targetSaved.val.bank sourceDepth targetDepth
    sourceRoot imageRoot horizontal vertical image pairs pairSources pairImages sourceOriginal targetOriginal
    aligned rootOriginal imageWithin secant secantNonzero imageWeight).2
  have complete := (summed.trans_eq extracted).trans_eq
    (congrArg (fun value : Rational => value * (inverseCeiling * uniform)) mass)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct complete
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) (Content.boxContent_nonneg imageRoot))
  have physical := mapped_increasing_density_difference_sq_le_of_rational pullback sourceRoot imageRoot
    sourceDet sourceGaussian targetDet targetGaussian sourceDN sourceDD sourceGN sourceGD
    targetDN targetDD targetGN targetGD
    sourceDNOriginal sourceDDOriginal sourceGNOriginal sourceGDOriginal
    targetDNOriginal targetDDOriginal targetGNOriginal targetGDOriginal
    sourceDetLower sourceGaussianLower sourceFloor targetDetLower targetGaussianLower targetFloor
    sourceDetPositive sourceGaussianPositive sourceFloorPositive
    targetDetPositive targetGaussianPositive targetFloorPositive
    sourceReadbacks targetReadbacks sourceDenominators targetDenominators sourceMetricFloor targetMetricFloor
    sourceSaved.val targetSaved.val sourceDepth targetDepth horizontal vertical image pairs pairSources pairImages
    sourceOriginal targetOriginal aligned rootOriginal imageWithin secant secantNonzero imageWeight
    point mapAdmitted data
    sourceAdmitted targetAdmitted sourceValues targetValues third thirdValues sourceInside targetInside
    sourceSpanPositive targetSpanPositive candidateStage candidate sourceLater targetLater selected selectedOriginal
    magnitudePositive jacobianBound defect jacobianPaid geometricPaid
  exact physical.trans (weighted.trans_eq (by
    change 3 * Content.boxContent imageRoot * (Content.boxContent imageRoot * (inverseCeiling * uniform)) =
      3 * (Content.boxContent imageRoot) ^ 2 * inverseCeiling *
        ((sourceCoefficient + slope ^ 2 * readingBound) *
            (sourceSpan / sourceInitial.bank.bound.width) ^ 2 * sourceSaved.val.bank.bound.width ^ 2 +
          jacobianCeiling * targetCoefficient *
            (targetSpan / targetInitial.bank.bound.width) ^ 2 * targetSaved.val.bank.bound.width ^ 2)
    dsimp only [uniform, sourceRadius, targetRadius]
    ring1))

end Reachable

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Bank.On

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Sample

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Box
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational.SquareRootBracket

/-- Actual fractional chart coefficients derive the geometric payment between two retained physical samples.

The supplied map differential, metric pullback, curvature and bracket
caches remain operands. Original numerator/denominator tables and a true
positive denominator floor determine the endpoint secant, its sign and
its discrepancy from the signed Jacobian. Only the independent physical
sample payments remain premises; no geometric defect bound is supplied.
-/
theorem fractional_secant_pullback_sq_le
    {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
    {point : Point Rational} {mapAdmitted : mapExpressions.Admitted point}
    (mapData : RationalMap.Differential mapExpressions point mapAdmitted)
    (pullback : Field.Pullback metric mapExpressions)
    {targetPartials : Field.Expressions metric}
    {targetExpressions : Connection.Expressions metric targetPartials}
    {targetAdmitted : metric.Admitted mapData.image}
    (target : Values targetExpressions mapData.image targetAdmitted)
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
    {sourceAdmitted : pullback.source.Admitted point}
    (source : Values sourceExpressions point sourceAdmitted)
    (third : RationalMap.ThirdDerivatives mapExpressions) (thirdData : third.Values mapData)
    (sourceSample : Sample sourceExpressions) (targetSample : Sample targetExpressions)
    {stage : Nat} (bracket : Bracket target stage)
    (a b c d e verticalScale : Rational)
    (horizontalNumerator : map.x.numerator =
      Sparse.add (Sparse.mul (Sparse.constant a) (Sparse.atom 0)) (Sparse.constant b))
    (horizontalDenominator : map.x.denominator =
      Sparse.add (Sparse.mul (Sparse.constant c) (Sparse.atom 0)) (Sparse.constant d))
    (verticalNumerator : map.y.numerator =
      Sparse.add (Sparse.mul (Sparse.constant (-verticalScale)) (Sparse.atom 1)) (Sparse.constant e))
    (verticalDenominator : map.y.denominator = Sparse.constant 1)
    (inside : sourceSample.box.Contains ⟨point.x, point.y⟩)
    (floor : Rational) (positive : 0 < floor) (firstFloor : floor ≤ c * sourceSample.box.xLower + d)
    (slopeNonnegative : 0 ≤ c) (determinantPositive : 0 < a * d - b * c)
    (verticalPositive : 0 < verticalScale) (sourcePayment targetPayment : Rational)
    (sourcePaid :
      (source.curvature.gaussian * (((-1 : Rational) * mapData.factor) * bracket.upper) -
        sourceSample.signed) ^ 2 ≤ sourcePayment)
    (targetPaid : (target.curvature.gaussian * bracket.upper - targetSample.signed) ^ 2 ≤ targetPayment) :
    let secant := verticalScale * (a * d - b * c) /
      ((c * sourceSample.box.xLower + d) * (c * sourceSample.box.xUpper + d))
    let defect := (2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * sourceSample.box.widthX
    (sourceSample.signed / secant - targetSample.signed) ^ 2 ≤
      3 * (sourcePayment * secant⁻¹ ^ 2 +
        (((-1 : Rational) * mapData.factor) / secant) ^ 2 * targetPayment +
          (defect ^ 2 * secant⁻¹ ^ 2) * targetSample.signed ^ 2) := by
  let secant := verticalScale * (a * d - b * c) /
    ((c * sourceSample.box.xLower + d) * (c * sourceSample.box.xUpper + d))
  let defect := (2 * verticalScale * (a * d - b * c) * c / (floor * floor * floor)) * sourceSample.box.widthX
  have firstPositive := positive.trans_le firstFloor
  have lastPositive := firstPositive.trans_le (Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct sourceSample.box.x_valid slopeNonnegative) d)
  have pointPositive := firstPositive.trans_le (Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 slopeNonnegative) d)
  have numeratorPositive := Arithmetic.mul_pos_direct verticalPositive determinantPositive
  have secantPositive : 0 < secant := Fraction.Order.Field.div_pos_direct numeratorPositive
    (Arithmetic.mul_pos_direct firstPositive lastPositive)
  have jacobian := mapCoordinates_fractional_jacobian a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalNumerator verticalDenominator mapExpressions point pointPositive.ne'
  have magnitude : (-1 : Rational) * mapData.factor =
      verticalScale * (a * d - b * c) / ((c * point.x + d) * (c * point.x + d)) := by
    rewrite [mapData.factor_original, jacobian]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have magnitudePositive : 0 < (-1 : Rational) * mapData.factor :=
    (Fraction.Order.Field.div_pos_direct numeratorPositive
      (Arithmetic.mul_pos_direct pointPositive pointPositive)).trans_eq magnitude.symm
  have geometry := mapCoordinates_fractional_secant a b c d e verticalScale horizontalNumerator
    horizontalDenominator verticalNumerator verticalDenominator mapExpressions sourceSample.box
    ⟨point.x, point.y⟩ inside floor positive firstFloor slopeNonnegative determinantPositive verticalPositive
  have geometricSquare : (secant + mapData.factor) ^ 2 ≤ defect ^ 2 := by
    rewrite [mapData.factor_original]
    exact Bounds.Square.sq_le_sq_of_bounds geometry.1 geometry.2
  have geometricPaid : ((-1 : Rational) * mapData.factor - secant) ^ 2 ≤ defect ^ 2 :=
    (show ((-1 : Rational) * mapData.factor - secant) ^ 2 = (secant + mapData.factor) ^ 2 by ring1).trans_le
      geometricSquare
  exact secant_pullback_sq_le mapData pullback target source third thirdData sourceSample targetSample bracket
    (-1) secant sourcePayment targetPayment defect (by decide) magnitudePositive secantPositive.ne'
    sourcePaid targetPaid geometricPaid

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area.Sample
