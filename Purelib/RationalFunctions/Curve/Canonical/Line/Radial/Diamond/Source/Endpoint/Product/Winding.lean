module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Winding
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual product-word scans and their derived branch carry

Both original source and product-image curves retain their supplied genuine
preparation/comparison banks. Their true endpoint products identify actual
normalized relative rays. The same original covers then determine each
step's turn; the canonical source-word lift and exact endpoint incidence
identify the whole image-word count, without a proposed carry or winding.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Winding

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {parameter : Rational}

/-- Actual normalized endpoint products retain the same original source and image direction caches. -/
private theorem normalized_product (positive : 0 < parameter) (factor : Direction parameter)
    (original image : Pair Rational parameter) (nonzero : original ≠ 0)
    (actual : image = factor.value * original) (first last : Direction parameter)
    (first_original : first.value = Direction.normalizedPair original)
    (last_original : last.value = Direction.normalizedPair image) :
    last = Direction.multiply positive factor first := by
  have source : Direction.ofPair original nonzero = first := Direction.ext first_original.symm
  have product := Direction.ofPair_mul positive factor.value original factor.nonzero nonzero
  rewrite [Direction.ofPair_value factor, source] at product
  apply Direction.ext
  calc
    last.value = Direction.normalizedPair image := last_original
    _ = Direction.normalizedPair (factor.value * original) := congrArg Direction.normalizedPair actual
    _ = (Direction.multiply positive factor first).value := (congrArg Direction.value product).symm

variable (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
  (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
  (pointData : VectorData Canonical 5)
  (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
  (curveData : VectorData RationalCurve 5)
  (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
  (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
  (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
  (originalComparisons : DependentVector fun edge => Path.Winding.Comparison (whole.get edge).edge parameter)
  (imagePoints : VectorData Canonical 5)
  (images_original : ∀ vertex, imagePoints vertex =
    metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
  (imageCurves : VectorData RationalCurve 5)
  (curves_original : ∀ edge, imageCurves edge =
    segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
  (imageWhole : DependentVector fun edge => Prepared (imageCurves edge) 0 1)
  (imageComparisons : DependentVector fun edge => Path.Winding.Comparison (imageWhole.get edge).edge parameter)

include diagonal points_original images_original

omit points_original in
/-- Every actual target vertex pair retains the same original point and factor product. -/
theorem vertex_product (vertex : Fin 5) :
    (⟨(imagePoints vertex).re, (imagePoints vertex).im⟩ : Pair Rational parameter) =
      factor.value * (⟨(pointData vertex).re, (pointData vertex).im⟩ : Pair Rational parameter) := by
  have actual := (images_original vertex).trans (metricPoint_product form diagonal factor.value (pointData vertex))
  exact Pair.ext (congrArg Basic.re actual) (congrArg Basic.im actual)

omit diagonal images_original in
/-- The same original physical vertex pair is genuinely nonzero. -/
private theorem source_pair_nonzero (vertex : Fin 5) :
    (⟨(pointData vertex).re, (pointData vertex).im⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  exact Endpoint.points_nonzero source phase arc vertex
    ((points_original vertex).symm.trans (Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero)))

include quarters_original prefix_original curves_original

/-- Actual cached initial image directions are the same retained factor times their original source directions. -/
theorem initial_multiply (edge : Fin 5) : (imageComparisons.get edge).traversal.initial.direction =
    Direction.multiply source.positive factor (originalComparisons.get edge).traversal.initial.direction := by
  apply normalized_product source.positive factor
    (⟨(pointData (start arc.quadrant edge)).re, (pointData (start arc.quadrant edge)).im⟩ : Pair Rational parameter)
    (⟨(imagePoints (start arc.quadrant edge)).re, (imagePoints (start arc.quadrant edge)).im⟩ : Pair Rational parameter)
    (source_pair_nonzero source phase arc pointData points_original _)
    (vertex_product form diagonal factor pointData imagePoints images_original _)
  · exact Primitive.initial_direction_value pointData (start arc.quadrant) finish curveData
      (Endpoint.curves_endpoints source phase arc pointData points_original curveData quarters_original prefix_original)
      whole originalComparisons edge
  · exact Primitive.initial_direction_value imagePoints (start arc.quadrant) finish imageCurves curves_original
      imageWhole imageComparisons edge

/-- Actual cached terminal image directions are the same retained factor times their original source directions. -/
theorem terminal_multiply (edge : Fin 5) : (imageComparisons.get edge).traversal.terminal.direction =
    Direction.multiply source.positive factor (originalComparisons.get edge).traversal.terminal.direction := by
  apply normalized_product source.positive factor
    (⟨(pointData (finish edge)).re, (pointData (finish edge)).im⟩ : Pair Rational parameter)
    (⟨(imagePoints (finish edge)).re, (imagePoints (finish edge)).im⟩ : Pair Rational parameter)
    (source_pair_nonzero source phase arc pointData points_original _)
    (vertex_product form diagonal factor pointData imagePoints images_original _)
  · exact Primitive.terminal_direction_value pointData (start arc.quadrant) finish curveData
      (Endpoint.curves_endpoints source phase arc pointData points_original curveData quarters_original prefix_original)
      whole originalComparisons edge
  · exact Primitive.terminal_direction_value imagePoints (start arc.quadrant) finish imageCurves curves_original
      imageWhole imageComparisons edge

/-- The same actual product-image step has exactly its independently scanned original source displacement.

True endpoint multiplication and relative-direction cancellation identify
both actual positive endpoint turns. A zero original prefix is genuinely
constant in both banks. Both comparisons and original normalization caches
remain supplied; no turn, raw-index or crossing equality is assumed.
-/
theorem step_turn (edge : Fin 5) :
    (imageComparisons.get edge).traversal.turn = (originalComparisons.get edge).traversal.turn := by
  have initial := initial_multiply source phase arc form diagonal factor pointData points_original curveData
    quarters_original prefix_original whole originalComparisons imagePoints images_original imageCurves
    curves_original imageWhole imageComparisons edge
  have terminal := terminal_multiply source phase arc form diagonal factor pointData points_original curveData
    quarters_original prefix_original whole originalComparisons imagePoints images_original imageCurves
    curves_original imageWhole imageComparisons edge
  have relative : Direction.multiply source.positive (imageComparisons.get edge).traversal.initial.direction.conjugate
      (imageComparisons.get edge).traversal.terminal.direction =
      Direction.multiply source.positive (originalComparisons.get edge).traversal.initial.direction.conjugate
        (originalComparisons.get edge).traversal.terminal.direction := by
    rewrite [initial, terminal]
    exact Direction.relative_multiply_left source.positive factor _ _
  have original := Product.turn source phase arc form diagonal Direction.one pointData points_original pointData
    (fun vertex => (metricPoint_one form diagonal (pointData vertex)).symm) curveData
    (Endpoint.curves_endpoints source phase arc pointData points_original curveData quarters_original prefix_original)
    edge (whole.get edge) (originalComparisons.get edge)
  have image := Product.turn source phase arc form diagonal factor pointData points_original imagePoints
    images_original imageCurves curves_original edge (imageWhole.get edge) (imageComparisons.get edge)
  rewrite [relative] at image
  exact image.trans original.symm

/-- The same actual ordered image word has its original canonical phase displacement at every factor.

Both materialized turn banks retain their original scanner readings. The
pointwise step comparison and actual original canonical source-word lift
are composed on the unchanged ordered occurrence word.
-/
theorem word_turn (originalTurns imageTurns : VectorData (Lifted parameter) 5)
    (original_readback : ∀ edge, originalTurns edge = (originalComparisons.get edge).traversal.turn)
    (image_readback : ∀ edge, imageTurns edge = (imageComparisons.get edge).traversal.turn) :
    Lifted.sum source.positive imageTurns (Endpoint.word arc.quadrant) = Lifted.positiveTurn source.positive phase := by
  have same : Lifted.sum source.positive imageTurns (Endpoint.word arc.quadrant) =
      Lifted.sum source.positive originalTurns (Endpoint.word arc.quadrant) := by
    apply Lifted.sum_congr source.positive (Endpoint.word arc.quadrant) imageTurns originalTurns
    intro edge _
    exact (image_readback edge).trans
      ((step_turn source phase arc form diagonal factor pointData points_original curveData quarters_original
        prefix_original whole originalComparisons imagePoints images_original imageCurves curves_original
        imageWhole imageComparisons edge).trans (original_readback edge).symm)
  exact same.trans (Endpoint.Winding.turn_eq source phase arc pointData points_original curveData quarters_original
    prefix_original whole originalComparisons originalTurns original_readback)

/-- The actual image word's independent scanner count is the branch carry of its same retained endpoint product.

The supplied product direction adopts the original factor/phase operation.
Actual point products identify both physical endpoint rays; exact original
path incidence and the independently proved image-word displacement then
derive the integer count. No count, winding, source equality or desired
branch formula is supplied, and no new endpoint normalization is built.
-/
theorem crossings_eq_carry (originalTurns imageTurns : VectorData (Lifted parameter) 5)
    (original_readback : ∀ edge, originalTurns edge = (originalComparisons.get edge).traversal.turn)
    (image_readback : ∀ edge, imageTurns edge = (imageComparisons.get edge).traversal.turn)
    (product : Direction parameter) (product_original : product = Direction.multiply source.positive factor phase) :
    Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant) = Direction.branchCarry factor product := by
  have first : pointData 0 = ⟨1, 0⟩ :=
    (points_original 0).trans (points_axis source phase arc 0)
  have last := (points_original 4).trans (points_direction source phase arc)
  have initialPair := vertex_product form diagonal factor pointData imagePoints images_original 0
  rewrite [first] at initialPair
  have unit : factor.value * (⟨1, 0⟩ : Pair Rational parameter) = factor.value := by
    apply Pair.ext
    · change factor.value.re * 1 - parameter * factor.value.im * 0 = factor.value.re
      ring1
    · change factor.value.re * 0 + factor.value.im * 1 = factor.value.im
      ring1
  have initial : factor.value =
      Direction.normalizedPair (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) := by
    rewrite [initialPair.trans unit]
    exact (congrArg Direction.value (Direction.ofPair_value factor)).symm
  have terminalPair := vertex_product form diagonal factor pointData imagePoints images_original 4
  rewrite [last] at terminalPair
  have terminal : product.value =
      Direction.normalizedPair (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational parameter) := by
    rewrite [terminalPair]
    exact congrArg Direction.value product_original
  have actual := Primitive.word_turn imagePoints (start arc.quadrant) finish imageCurves curves_original
    imageWhole imageComparisons source.positive imageTurns image_readback (Endpoint.path arc.quadrant)
    factor product initial terminal
  have displacement := word_turn source phase arc form diagonal factor pointData points_original curveData
    quarters_original prefix_original whole originalComparisons imagePoints images_original imageCurves
    curves_original imageWhole imageComparisons originalTurns imageTurns original_readback image_readback
  rewrite [displacement] at actual
  have alignment := congrArg (Lifted.compose (Lifted.positiveTurn source.positive factor)) actual
  rewrite [← Lifted.compose_assoc, ← Lifted.compose_assoc, Lifted.compose_inverse, Lifted.zero_compose] at alignment
  have winding := congrArg Lifted.winding alignment
  change 0 + 0 + Direction.carry source.positive factor phase =
    0 + Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant) +
      Direction.carry source.positive product Direction.one at winding
  rewrite [Direction.carry_one_right] at winding
  have cancel : ∀ first last : Int, 0 + 0 + first = 0 + last + 0 → last = first := by
    intro first last equality
    omega0
  exact (cancel _ _ winding).trans (Direction.carry_of_product source.positive factor phase product product_original)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Winding
