module

public import Purelib.Examples.RationalFunctions.ReversingChart.Source
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Map
public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
public import Purelib.Geometry.Rational.Box.CoordinateMap
import Purelib.Data.Rat.Bounds.Square
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Tactic.Ring

/-!
# Original mapped source cells

Each nonlinear image retains its original source box, endpoint order,
partition witnesses and separately selected source and mesh caches.
-/

public section

namespace Purelib.Examples.RationalFunctions.MappedBoxes

open Purelib.Examples.RationalFunctions.ReversingChart
open Purelib.Examples.RationalFunctions.ReversingChart.Source
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.List

/-- Read the actual retained first map coordinate on its original horizontal axis. -/
@[expose] def horizontal (value : Rational) : Rational := (map.eval ⟨value, 0⟩).x

/-- Read the actual retained second map coordinate on its original vertical axis. -/
@[expose] def vertical (value : Rational) : Rational := (map.eval ⟨0, value⟩).y

/-- The retained map's original first-coordinate table reads its genuine nonlinear quotient. -/
theorem horizontal_value (value : Rational) : horizontal value = value / (1 + value) :=
  congrArg (fun point => point.x) (map_value ⟨value, 0⟩)

/-- The retained original ordinate coordinate reverses its supplied axis parameter. -/
theorem vertical_value (value : Rational) : vertical value = -value :=
  congrArg (fun point => point.y) (map_value ⟨0, value⟩)

/-- The exact original quotient secant uses both true endpoint denominator factors. -/
private theorem horizontal_difference (first last : Rational) (firstPositive : 0 < 1 + first)
    (lastPositive : 0 < 1 + last) :
    horizontal last - horizontal first = (last - first) / ((1 + first) * (1 + last)) := by
  rewrite [horizontal_value, horizontal_value,
    Fraction.Field.div_sub_div_direct _ _ _ _ lastPositive.ne' firstPositive.ne']
  exact congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
    (by ring1) (Fraction.Field.mul_comm _ _)

/-- Actual nonnegative source coordinates make the same retained quotient increasing. -/
theorem horizontal_monotone (first last : Rational) (firstNonnegative : 0 ≤ first)
    (ordered : first ≤ last) : horizontal first ≤ horizontal last := by
  have firstPositive := (by decide : (0 : Rational) < 1).trans_le
    ((show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) firstNonnegative))
  have lastPositive := firstPositive.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) ordered)
  exact Arithmetic.le_of_sub_nonneg_direct
    ((horizontal_difference first last firstPositive lastPositive).symm ▸
      Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct ordered)
        (Arithmetic.mul_pos_direct firstPositive lastPositive).le)

/-- Construct only the missing actual image box from the same supplied original source box. -/
@[expose] def image (source : Box) (within : source.Refines box) : Box :=
  source.mapCoordinates horizontal vertical (horizontal_monotone _ _ within.1 source.x_valid)
    (by rewrite [vertical_value, vertical_value]; exact Arithmetic.neg_le_neg_direct source.y_valid)

/-- Every image-cell endpoint is the original map coordinate applied to its actual retained source endpoint. -/
theorem image_original (source : Box) (within : source.Refines box) :
    (image source within).xLower = horizontal source.xLower ∧
      (image source within).xUpper = horizontal source.xUpper ∧
      (image source within).yLower = vertical source.yUpper ∧
      (image source within).yUpper = vertical source.yLower := ⟨rfl, rfl, rfl, rfl⟩

/-- Every supplied source point has its genuine same-map image inside that actual retained image cell. -/
private theorem image_contains (source : Box) (within : source.Refines box) (point : Canonical)
    (inside : source.Contains point) :
    (image source within).Contains ⟨(map.eval ⟨point.re, point.im⟩).x, (map.eval ⟨point.re, point.im⟩).y⟩ := by
  have mapped := source.mapCoordinates_contains horizontal vertical
    (fun first last lower ordered _ => horizontal_monotone first last (within.1.trans lower) ordered)
    (by intro first last _ ordered _; rewrite [vertical_value, vertical_value]
        exact Arithmetic.neg_le_neg_direct ordered) point inside
  rewrite [map_value]
  change (image source within).Contains ⟨horizontal point.re, vertical point.im⟩ at mapped
  rewrite [horizontal_value, vertical_value] at mapped
  exact mapped

/-- The actual retained root image is the original covered non-affine target rectangle. -/
theorem root_original : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
    imageBox.yLower = vertical box.yUpper ∧ imageBox.yUpper = vertical box.yLower := by
  rewrite [horizontal_value, horizontal_value, vertical_value, vertical_value]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The original quotient's genuine positive denominator floors reflect its coordinate order. -/
private theorem horizontal_reflect (first last : Rational) (firstNonnegative : 0 ≤ first)
    (lastNonnegative : 0 ≤ last) (ordered : horizontal first ≤ horizontal last) : first ≤ last := by
  have firstPositive : 0 < 1 + first :=
    (by decide : (0 : Rational) < 1).trans_le
      ((show (1 : Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) firstNonnegative))
  have lastPositive : 0 < 1 + last :=
    (by decide : (0 : Rational) < 1).trans_le
      ((show (1 : Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) lastNonnegative))
  have gap := Arithmetic.sub_nonneg_direct ordered
  rewrite [horizontal_difference first last firstPositive lastPositive] at gap
  have numerator := (Fraction.Order.Field.le_div_iff_pos
    (Arithmetic.mul_pos_direct firstPositive lastPositive)).mp gap
  exact Arithmetic.le_of_sub_nonneg_direct
    ((show (0 : Rational) = 0 * ((1 + first) * (1 + last)) by ring1).trans_le numerator)

/-- Every actual mapped source cell refines the SAME original covered target rectangle. -/
private theorem image_refines (source : Box) (within : source.Refines box) :
    (image source within).Refines imageBox := by
  change imageBox.xLower ≤ horizontal source.xLower ∧ horizontal source.xUpper ≤ imageBox.xUpper ∧
    imageBox.yLower ≤ vertical source.yUpper ∧ vertical source.yLower ≤ imageBox.yUpper
  rewrite [root_original.1, root_original.2.1, root_original.2.2.1, root_original.2.2.2]
  refine ⟨horizontal_monotone _ _ (by decide) within.1,
    horizontal_monotone _ _ (within.1.trans source.x_valid) within.2.1, ?_, ?_⟩
  · rewrite [vertical_value, vertical_value]
    exact Arithmetic.neg_le_neg_direct within.2.2.2
  · rewrite [vertical_value, vertical_value]
    exact Arithmetic.neg_le_neg_direct within.2.2.1

/-- The SAME admitted rational inverse returns every actual image-cell point to its own original source cell.

The inverse and its genuine global denominator domain are retained from
the original chart. Its local source membership is derived by quotient
order reflection and the actual reversing ordinate endpoint readings.
No coverage is inferred from forward containment alone.
-/
private theorem inverse_cell_contains (source : Box) (within : source.Refines box) (point : Canonical)
    (inside : (image source within).Contains point) :
    source.Contains ⟨(inverse.eval ⟨point.re, point.im⟩).x, (inverse.eval ⟨point.re, point.im⟩).y⟩ := by
  let back := inverse.eval ⟨point.re, point.im⟩
  have rootInside := (image_refines source within).contains inside
  have backInside := inverse_contains point rootInside
  have returned := inverse_image point rootInside
  have hBack : horizontal back.x = point.re :=
    (horizontal_value back.x).trans
      ((congrArg (fun value => value.x) (map_value back)).symm.trans
        (congrArg (fun value => value.x) returned))
  have vBack : vertical back.y = point.im :=
    (vertical_value back.y).trans
      ((congrArg (fun value => value.y) (map_value back)).symm.trans
        (congrArg (fun value => value.y) returned))
  have left : horizontal source.xLower ≤ horizontal back.x := inside.1.trans_eq hBack.symm
  have right : horizontal back.x ≤ horizontal source.xUpper := hBack.trans_le inside.2.1
  have lower : vertical source.yUpper ≤ vertical back.y := inside.2.2.1.trans_eq vBack.symm
  have upper : vertical back.y ≤ vertical source.yLower := vBack.trans_le inside.2.2.2
  rewrite [vertical_value, vertical_value] at lower upper
  refine ⟨horizontal_reflect _ _ within.1 backInside.1 left,
    horizontal_reflect _ _ backInside.1 (within.1.trans source.x_valid) right, ?_, ?_⟩
  · exact (show source.yLower = -(-source.yLower) by ring1).trans_le
      ((Arithmetic.neg_le_neg_direct upper).trans_eq (by ring1))
  · exact (show back.y = -(-back.y) by ring1).trans_le
      ((Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1))

/-- Actual per-cell coverage retains the original inverse domain, same source cell and exact original return map. -/
theorem image_covers (source : Box) (within : source.Refines box) (point : Canonical)
    (inside : (image source within).Contains point) :
    inverse.Defined ⟨point.re, point.im⟩ ∧
      source.Contains ⟨(inverse.eval ⟨point.re, point.im⟩).x, (inverse.eval ⟨point.re, point.im⟩).y⟩ ∧
      map.eval (inverse.eval ⟨point.re, point.im⟩) = ⟨point.re, point.im⟩ :=
  ⟨inverse_defined point ((image_refines source within).contains inside),
    inverse_cell_contains source within point inside,
    inverse_image point ((image_refines source within).contains inside)⟩

/-- The retained first numerator is its exact fractional-linear coefficient table. -/
theorem map_horizontal_numerator : map.x.numerator =
    Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 0)) (Sparse.constant 0) := rfl

/-- The retained first denominator is its exact positive affine coefficient table. -/
theorem map_horizontal_denominator : map.x.denominator =
    Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 0)) (Sparse.constant 1) := rfl

/-- The retained ordinate numerator is its exact original reversing affine table. -/
theorem map_vertical_numerator : map.y.numerator =
    Sparse.add (Sparse.mul (Sparse.constant (-1)) (Sparse.atom 1)) (Sparse.constant 0) := rfl

/-- The retained ordinate keeps its original unit denominator. -/
theorem map_vertical_denominator : map.y.denominator = Sparse.constant 1 := rfl

/-- The exact image weight is its original source coordinate weight times the genuine endpoint secant.

The secant uses both actual cell endpoints. A sampled Jacobian is generally
different on a finite non-affine cell and is not substituted for this weight.
-/
theorem image_weight (source : Box) (within : source.Refines box) :
    Content.boxContent (image source within) =
      Content.boxContent source / ((1 + source.xLower) * (1 + source.xUpper)) := by
  have firstPositive := (by decide : (0 : Rational) < 1).trans_le
    ((show (1 : Rational) = 1 * 0 + 1 by decide).trans_le
      ((Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct within.1 (by decide : (0 : Rational) ≤ 1)) 1)))
  have lastPositive := firstPositive.trans_le (Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct source.x_valid (by decide : (0 : Rational) ≤ 1)) 1)
  have actual := mapCoordinates_fractional_content (map := map) 1 0 1 1 0 1
    map_horizontal_numerator map_horizontal_denominator map_vertical_numerator map_vertical_denominator
    source (image source within) (horizontal_monotone _ _ within.1 source.x_valid)
    (by
      change vertical source.yUpper ≤ vertical source.yLower
      rewrite [vertical_value, vertical_value]
      exact Arithmetic.neg_le_neg_direct source.y_valid)
    rfl firstPositive.ne' lastPositive.ne'
  have numerator : (1 : Rational) * (1 * 1 - 0 * 1) = 1 := by decide
  rewrite [numerator, show (1 : Rational) * source.xLower + 1 = 1 + source.xLower by ring1,
    show (1 : Rational) * source.xUpper + 1 = 1 + source.xUpper by ring1] at actual
  exact actual.trans (by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Actual source-cell denominator floors derive a paid secant-versus-signed-Jacobian error at every retained tag. -/
theorem secant_jacobian (source : Box) (within : source.Refines box) (point : Canonical)
    (inside : source.Contains point) :
    -(2 * source.widthX) ≤ 1 / ((1 + source.xLower) * (1 + source.xUpper)) +
      expressions.determinant.eval (environment point) ∧
      1 / ((1 + source.xLower) * (1 + source.xUpper)) +
        expressions.determinant.eval (environment point) ≤ 2 * source.widthX := by
  have floor : (1 : Rational) ≤ 1 * source.xLower + 1 :=
    (show (1 : Rational) = 1 * 0 + 1 by decide).trans_le
      (Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct within.1 (by decide : (0 : Rational) ≤ 1)) 1)
  have actual := mapCoordinates_fractional_secant (map := map) 1 0 1 1 0 1
    map_horizontal_numerator map_horizontal_denominator map_vertical_numerator map_vertical_denominator
    expressions source point inside 1 (by decide) floor (by decide) (by decide) (by decide)
  have coefficient : (2 : Rational) * 1 * (1 * 1 - 0 * 1) * 1 / (1 * 1 * 1) = 2 := by decide
  have numerator : (1 : Rational) * (1 * 1 - 0 * 1) = 1 := by decide
  rewrite [coefficient, numerator,
    show (1 : Rational) * source.xLower + 1 = 1 + source.xLower by ring1,
    show (1 : Rational) * source.xUpper + 1 = 1 + source.xUpper by ring1] at actual
  exact actual

/-- Genuine source and image coordinate weights preserve the paid signed-Jacobian defect.

The original negative Jacobian keeps its sign. Both actual cell contents
are geometric endpoint weights; no equality with a tag Jacobian is assumed.
Zero-width and zero-height cells are included.
-/
theorem image_weight_error (source : Box) (within : source.Refines box) (point : Canonical)
    (inside : source.Contains point) :
    -(2 * Content.boxContent source * source.widthX) ≤ Content.boxContent (image source within) +
      Content.boxContent source * expressions.determinant.eval (environment point) ∧
      Content.boxContent (image source within) +
        Content.boxContent source * expressions.determinant.eval (environment point) ≤
          2 * Content.boxContent source * source.widthX := by
  have floor : (1 : Rational) ≤ 1 * source.xLower + 1 :=
    (show (1 : Rational) = 1 * 0 + 1 by decide).trans_le
      (Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct within.1 (by decide : (0 : Rational) ≤ 1)) 1)
  have actual := mapCoordinates_fractional_weight_error (map := map) 1 0 1 1 0 1
    map_horizontal_numerator map_horizontal_denominator map_vertical_numerator map_vertical_denominator
    expressions source (image source within) (horizontal_monotone _ _ within.1 source.x_valid)
    (by
      change vertical source.yUpper ≤ vertical source.yLower
      rewrite [vertical_value, vertical_value]
      exact Arithmetic.neg_le_neg_direct source.y_valid)
    rfl point inside 1 (by decide) floor (by decide) (by decide) (by decide)
  have coefficient : (2 : Rational) * 1 * (1 * 1 - 0 * 1) * 1 / (1 * 1 * 1) = 2 := by decide
  rewrite [coefficient,
    show Content.boxContent source * (2 * source.widthX) = 2 * Content.boxContent source * source.widthX by
      ring1] at actual
  exact actual

/-- Read the same endpoint secant which determines the actual image cell weight. -/
@[expose] def secant (source : Box) : Rational :=
  1 / ((1 + source.xLower) * (1 + source.xUpper))

/-- The original reciprocal curl and a genuine polynomial residual derive the same-cell model-to-secant bound. -/
private theorem polynomial_secant (source : Box) (within : source.Refines box)
    (polynomial : Sparse Rational 2) (radius : Rational) (nonnegative : 0 ≤ radius)
    (residual : ∀ point : Canonical, source.Contains point →
      (density.eval (environment point) - polynomial.eval (environment point)) ^ 2 ≤ radius ^ 2)
    (point : Canonical) (inside : source.Contains point) :
    (polynomial.eval (environment point) - secant source) ^ 2 ≤
      (radius + 2 * source.widthX) ^ 2 := by
  have raw := residual point inside
  have modelLower := Arithmetic.neg_le_of_sq_le_sq_direct nonnegative raw
  have modelUpper := Arithmetic.le_of_sq_le_sq_direct nonnegative raw
  have geometric := secant_jacobian source within point inside
  rewrite [determinant_value point (within.contains inside)] at geometric
  have actualDensity := density_value point (within.contains inside)
  have secantLower : -(2 * source.widthX) ≤ secant source - density.eval (environment point) := by
    dsimp only [secant]
    rewrite [actualDensity]
    exact geometric.1
  have secantUpper : secant source - density.eval (environment point) ≤ 2 * source.widthX := by
    dsimp only [secant]
    rewrite [actualDensity]
    exact geometric.2
  have modelNegUpper : -(density.eval (environment point) - polynomial.eval (environment point)) ≤ radius :=
    (Arithmetic.neg_le_neg_direct modelLower).trans_eq (by ring1)
  have secantNegUpper : -(secant source - density.eval (environment point)) ≤ 2 * source.widthX :=
    (Arithmetic.neg_le_neg_direct secantLower).trans_eq (by ring1)
  have upper : polynomial.eval (environment point) - secant source ≤ radius + 2 * source.widthX :=
    (show polynomial.eval (environment point) - secant source =
      -(density.eval (environment point) - polynomial.eval (environment point)) +
        -(secant source - density.eval (environment point)) by ring1).trans_le
      (Arithmetic.add_le_add_direct modelNegUpper secantNegUpper)
  have lower : -(radius + 2 * source.widthX) ≤ polynomial.eval (environment point) - secant source :=
    (show -(radius + 2 * source.widthX) = -radius + -(2 * source.widthX) by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Arithmetic.neg_le_neg_direct modelUpper)
        (Arithmetic.neg_le_neg_direct secantUpper)).trans_eq (by ring1))
  exact Bounds.Square.sq_le_sq_of_bounds lower upper

/-- Read only the same original family stage's actual differentiated coefficient tables. -/
private def curl (stage : Nat) : Sparse Rational 2 :=
  Sparse.sub (Sparse.derivative 0 (Source.vertical stage))
    (Sparse.derivative 1 (Source.horizontal stage))

/-- The exact ordered endpoint provenance of two supplied original box words. -/
@[expose] def EndpointImages (source target : List Box) : Prop :=
  List.Forall₂ (fun first last : Box =>
    last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
      last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower) source target

/-- Materialize only actual missing image boxes from the same supplied bounded source word. -/
@[expose] def images (source : List Box) (within : ∀ small, small ∈ source → small.Refines box) : List Box :=
  (source.attachWith (fun small => small.Refines box) within).map (fun small => image small.val small.property)

/-- Exact paired words retain the original source partition and actual mapped endpoint caches in the same order. -/
@[expose] def Cells (depth : Nat) : Type :=
  (source : {value : List Box // value = PreparedBoxPartitions.cells depth box}) ×
    {target : List Box // EndpointImages source.val target}

namespace Cells

/-- The original finite attachment and map retain exact ordered endpoint readbacks for each actual image. -/
theorem image_alignment : ∀ (source : List Box) (within : ∀ small, small ∈ source → small.Refines box),
    EndpointImages source (images source within)
  | [], _ => List.Forall₂.nil
  | head :: tail, within =>
      List.Forall₂.cons (image_original head (within head List.mem_cons_self))
        (image_alignment tail (fun small member => within small (List.mem_cons_of_mem head member)))

/-- Construct the actual missing image boxes from a supplied original cached source word. -/
@[expose] def ofBoxes (depth : Nat) (source : List Box) (original : source = PreparedBoxPartitions.cells depth box) :
    Cells depth :=
  let within : ∀ small : Box, small ∈ source → small.Refines box :=
    fun _ member => PreparedBoxPartitions.cells_refine depth box (original ▸ member)
  let target := images source within
  ⟨⟨source, original⟩, ⟨target, image_alignment source within⟩⟩

/-- Construct the original requested source partition once before adopting its actual image word. -/
@[expose] def build (depth : Nat) : Cells depth :=
  let source := PreparedBoxPartitions.cells depth box
  ofBoxes depth source rfl

/-- Read the same retained source-box word without rebuilding its partition. -/
@[expose] def source {depth : Nat} (actual : Cells depth) : List Box := actual.1.val

/-- Read the same newly retained actual image-box word without rebuilding any image. -/
@[expose] def target {depth : Nat} (actual : Cells depth) : List Box := actual.2.val

/-- Every retained source occurrence refines its same original physical box. -/
theorem refines {depth : Nat} (actual : Cells depth) (small : Box) (member : small ∈ actual.source) :
    small.Refines box := by
  change small ∈ actual.1.val at member
  rewrite [actual.1.property] at member
  exact PreparedBoxPartitions.cells_refine depth box member

/-- Every retained image occurrence has its genuine original covered target-box containment. -/
theorem targets_refine (source target : List Box) (aligned : EndpointImages source target)
    (within : ∀ small, small ∈ source → small.Refines box) :
    ∀ small, small ∈ target → small.Refines imageBox := by
  induction aligned with
  | nil => intro small member; exact (List.not_mem_nil member).elim
  | @cons first last source target original remaining inductionHypothesis =>
      intro small member
      rcases Purelib.Data.List.Membership.mem_cons.mp member with same | member
      · cases same
        have sourceWithin := within first List.mem_cons_self
        have imageOriginal : last = image first sourceWithin :=
          Box.ext original.1 original.2.1 original.2.2.1 original.2.2.2
        rewrite [imageOriginal]
        exact image_refines first sourceWithin
      · exact inductionHypothesis (fun small member => within small (List.mem_cons_of_mem first member)) small member

/-- Independent actual source-image and target-dyadic words derive both true overlap-weight inventories.

The original Cells cache supplies both source and image occurrence words.
The independent target word is supplied with its exact original dyadic
readback. Source stages, target depths, endpoint caches and actual order
remain distinct; the overlap law derives every row and column total.
-/
theorem frontier_weights {depth : Nat} (actual : Cells depth) (targetDepth : Nat) (target : List Box)
    (targetOriginal : target = PreparedBoxPartitions.cells targetDepth imageBox) :
    (∀ piece ∈ actual.target, PreparedBoxPartitions.sumCells
      (PreparedRectangleOverlap.content piece) target = Content.boxContent piece) ∧
      (∀ piece ∈ target, PreparedBoxPartitions.sumCells
        (fun observed => PreparedRectangleOverlap.content observed piece) actual.target = Content.boxContent piece) :=
  PreparedRectangleOverlap.mapped_frontier_weights depth targetDepth box imageBox horizontal vertical
    actual.source actual.target target actual.1.property targetOriginal actual.2.property root_original
    (targets_refine actual.source actual.target actual.2.property actual.refines)

/-- A genuinely positive shared weight derives actual tag and inverse-source domains from the same retained image cell.

The supplied point keeps its max-lower coordinate cache. Genuine endpoint
provenance identifies the original source image, and the retained admitted
inverse supplies its source membership. No shared tag, inverse domain or
physical coverage claim is assumed.
-/
theorem overlap_point {depth : Nat} (actual : Cells depth) (sourcePiece imagePiece targetPiece : Box)
    (sourceMember : sourcePiece ∈ actual.source)
    (paired : imagePiece.xLower = horizontal sourcePiece.xLower ∧
      imagePiece.xUpper = horizontal sourcePiece.xUpper ∧ imagePiece.yLower = vertical sourcePiece.yUpper ∧
      imagePiece.yUpper = vertical sourcePiece.yLower)
    (point : Canonical)
    (pointOriginal : point.re = max imagePiece.xLower targetPiece.xLower ∧
      point.im = max imagePiece.yLower targetPiece.yLower)
    (positive : 0 < PreparedRectangleOverlap.content imagePiece targetPiece) :
    imagePiece.Contains point ∧ targetPiece.Contains point ∧ inverse.Defined ⟨point.re, point.im⟩ ∧
      sourcePiece.Contains ⟨(inverse.eval ⟨point.re, point.im⟩).x, (inverse.eval ⟨point.re, point.im⟩).y⟩ := by
  have common := PreparedRectangleOverlap.point_contains_of_positive imagePiece targetPiece point pointOriginal positive
  have within := actual.refines sourcePiece sourceMember
  have same : imagePiece = image sourcePiece within := Box.ext paired.1 paired.2.1 paired.2.2.1 paired.2.2.2
  have imageContains : (image sourcePiece within).Contains point := same ▸ common.1
  have covered := image_covers sourcePiece within point imageContains
  exact ⟨common.1, common.2, covered.1, covered.2.1⟩

/-- The actual ordered image-box weights total the original target box area by finite partition transport. -/
theorem weight {depth : Nat} (actual : Cells depth) :
    PreparedBoxPartitions.sumCells Content.boxContent actual.target = Content.boxContent imageBox :=
  PreparedBoxPartitions.mapped_cells_content depth box imageBox horizontal vertical actual.source actual.target
    actual.1.property actual.2.property root_original

/-- The retained image-box word and source endpoint secants have the same exact ordered total weight. -/
private theorem secant_alignment (source target : List Box) (aligned : EndpointImages source target)
    (within : ∀ small, small ∈ source → small.Refines box) :
    PreparedBoxPartitions.sumCells (fun small => secant small * Content.boxContent small) source =
      PreparedBoxPartitions.sumCells Content.boxContent target := by
  induction aligned with
  | nil => rfl
  | @cons first last source target original remaining inductionHypothesis =>
      have firstWithin := within first List.mem_cons_self
      have same : last = image first firstWithin :=
        Box.ext original.1 original.2.1 original.2.2.1 original.2.2.2
      change secant first * Content.boxContent first + _ = Content.boxContent last + _
      apply congrArg₂ (fun first last : Rational => first + last) _
        (inductionHypothesis (fun small member => within small (List.mem_cons_of_mem first member)))
      rewrite [same, image_weight]
      dsimp only [secant]
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Actual retained source secants total the original covered target rectangle's genuine coordinate weight. -/
private theorem secant_weight {depth : Nat} (actual : Cells depth) :
    PreparedBoxPartitions.sumCells (fun small => secant small * Content.boxContent small) actual.source =
      Content.boxContent imageBox :=
  (secant_alignment actual.source actual.target actual.2.property actual.refines).trans actual.weight

/-- The same original source stage and genuine mapped partition have a finite model-plus-mesh error.

The source residual is the original reciprocal family's actual whole-box
certificate. Endpoint secants and exact image-cell weights derive the
change-of-variables contribution; the source-stage radius and geometric
partition remain independent and retain their separate payments.
-/
theorem sample_image_error {depth : Nat} (actual : Cells depth) (stage : Nat)
    (radius : Rational) (nonnegative : 0 ≤ radius)
    (paid : quarterRadius (Family.reciprocalCurlScale data) stage ≤ radius ^ 2) :
    -(PreparedBoxPartitions.sumCells (fun small =>
      2 * Content.boxContent small * (radius + 2 * small.widthX)) actual.source) ≤
        (areaProgram.approximation.sample stage).re - Content.boxContent imageBox ∧
      (areaProgram.approximation.sample stage).re - Content.boxContent imageBox ≤
        PreparedBoxPartitions.sumCells (fun small =>
          2 * Content.boxContent small * (radius + 2 * small.widthX)) actual.source := by
  have estimate := PreparedBoxPartitions.cells_moment_readings_le depth box (curl stage)
    actual.source actual.1.property secant (fun small => radius + 2 * small.widthX)
    (fun small _ => (Arithmetic.add_le_add_direct nonnegative
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) small.widthX_nonneg)).trans_eq (by ring1)) (by
        intro small member abscissa ordinate left right lower upper
        have within := actual.refines small member
        exact polynomial_secant small within (curl stage) radius nonnegative
          (fun point inside => (integrates.residual stage point (within.contains inside)).trans paid)
          ⟨abscissa, ordinate⟩ ⟨left, right, lower, upper⟩)
  rewrite [actual.secant_weight] at estimate
  have reading := congrArg (fun value => value.re) (integrates.sample_moment stage)
  dsimp only [] at reading
  dsimp only [curl] at estimate
  rewrite [← reading] at estimate
  exact estimate

/-- Independent geometric subdivision pays the finite secant defect without changing the source stage. -/
theorem mesh_budget {mesh : Nat} (actual : Cells (2 * mesh)) (radius : Rational) :
    PreparedBoxPartitions.sumCells (fun small =>
      2 * Content.boxContent small * (radius + 2 * small.widthX)) actual.source ≤
        2 * Content.boxContent box * radius +
          quarterRadius (4 * (Content.boxContent box * PreparedBoxPartitions.span box)) mesh := by
  let power : Rational := (1 / 2 : Rational) ^ (2 * mesh)
  have width (small : Box) (member : small ∈ actual.source) :
      small.widthX ≤ PreparedBoxPartitions.span box * power := by
    have below : small.widthX ≤ PreparedBoxPartitions.span small :=
      (show small.widthX = small.widthX + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) small.widthY_nonneg)
    change small ∈ actual.1.val at member
    rewrite [actual.1.property] at member
    exact below.trans_eq (PreparedBoxPartitions.cells_span (2 * mesh) box member)
  have total := PreparedBoxPartitions.sumCells_mono
    (fun small => 2 * Content.boxContent small * (radius + 2 * small.widthX))
    (fun small => Content.boxContent small * (2 * radius + 4 * PreparedBoxPartitions.span box * power))
    actual.source (by
      intro small member
      have localBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl radius)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (width small member)
            (by decide : (0 : Rational) ≤ 2)))
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Content.boxContent_nonneg small))
      have scalar (area radius span power : Rational) :
          2 * area * (radius + 2 * (span * power)) = area * (2 * radius + 4 * span * power) := by ring1
      exact localBound.trans_eq (scalar _ _ _ _))
  rewrite [PreparedBoxPartitions.sumCells_mul_right] at total
  have area : PreparedBoxPartitions.sumCells Content.boxContent actual.source = Content.boxContent box := by
    change PreparedBoxPartitions.sumCells Content.boxContent actual.1.val = _
    rewrite [actual.1.property, PreparedBoxPartitions.cells_content]
    rfl
  rewrite [area] at total
  have halfPower : power = (1 / 4 : Rational) ^ mesh := by
    dsimp only [power]
    rewrite [pow_mul, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide]
    rfl
  rewrite [quarterRadius_eq_mul_pow, ← halfPower]
  have scalar (area radius span power : Rational) :
      area * (2 * radius + 4 * span * power) = 2 * area * radius + 4 * (area * span) * power := by ring1
  exact total.trans_eq (scalar _ _ _ _)

end Cells

/-- The positive original source request pays only its actual polynomial residual radius. -/
@[expose] def sourceRequest (current : Nat) (target : Rational) (positive : 0 < target) :
    CertifiedProgram.Request :=
  let radius := target / 8
  ⟨current, radius ^ 2,
    Arithmetic.pow_pos_direct (Fraction.Order.Field.div_pos_direct positive (by decide)) 2⟩

/-- Exact original prepared source and independently selected mapped-cell caches retain both chronological starts. -/
@[expose] def Chosen (sourceCurrent meshCurrent : Nat) (target : Rational) (positive : 0 < target) : Type :=
  CertifiedProgram.Program.Prepared areaProgram (sourceRequest sourceCurrent target positive) ×
    ((mesh : Search.Selection 24 meshCurrent (target / 2)) × Cells (2 * mesh.stage))

/-- Select the original source radius and genuine geometric mesh separately, retaining each missing image once. -/
@[expose] def choose (sourceCurrent meshCurrent : Nat) (target : Rational) (positive : 0 < target) :
    Chosen sourceCurrent meshCurrent target positive :=
  let source := areaProgram.prepare (sourceRequest sourceCurrent target positive)
  let mesh := Search.Selection.build 24 (by decide) meshCurrent (target / 2)
    (Fraction.Order.Field.div_pos_direct positive (by decide))
  let sourceBoxes := PreparedBoxPartitions.cells (2 * mesh.stage) box
  let mapped := Cells.ofBoxes (2 * mesh.stage) sourceBoxes rfl
  ⟨source, mesh, mapped⟩

end Purelib.Examples.RationalFunctions.MappedBoxes
