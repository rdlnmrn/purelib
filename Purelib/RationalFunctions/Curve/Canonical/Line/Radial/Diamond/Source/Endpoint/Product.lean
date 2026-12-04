module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Path
public import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Tactic.Ring

/-!
# Actual quadratic-product images of original phase paths

Both original source and image banks retain their actual endpoints, curve
parents and supplied preparations. The same original Gram form and factor
compute the target point bank once. True affine derivative/product laws,
rather than desired source readings, transport the original admissions.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

/-- Compute the five actual metric-product points once from the same original point bank, Gram form and factor.

The factor's genuine original coordinates determine one retained Gram base
outside the five point operations. Every actual target point reads its
same original source occurrence and supplied Gram form.
-/
def points (form : Gram Rational) (factor : Direction parameter) (original : VectorData Canonical 5) :
    VectorData Canonical 5 :=
  let base : Point Rational := ⟨factor.value.re, -factor.value.im⟩
  .cons (metricPoint form base (original 0)) (.cons (metricPoint form base (original 1))
    (.cons (metricPoint form base (original 2)) (.cons (metricPoint form base (original 3))
      (.cons (metricPoint form base (original 4)) .nil))))

/-- Projection proof for the same original point occurrence's actual retained metric product. -/
private theorem points_readback_proof (form : Gram Rational) (factor : Direction parameter)
    (original : VectorData Canonical 5) (vertex : Fin 5) :
    points form factor original vertex = metricPoint form ⟨factor.value.re, -factor.value.im⟩ (original vertex) := by
  have positions : ∀ vertex : Fin 5, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨ vertex = 3 ∨ vertex = 4 := by decide
  rcases positions vertex with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every actual image point retains the same original point, factor and Gram owners. -/
theorem points_original (form : Gram Rational) (factor : Direction parameter) (original : VectorData Canonical 5)
    (vertex : Fin 5) : points form factor original vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (original vertex) :=
  points_readback_proof form factor original vertex

/-- Construct five actual image segments from the supplied same retained endpoint bank.

Each new curve is constructed once. Existing target curves may instead be
supplied directly to the comparison laws with their actual endpoint
readbacks; no computing factory is required to adopt an existing bank.
-/
def curves (entry : Quadrant) (pointData : VectorData Canonical 5) : VectorData RationalCurve 5 :=
  .cons (segment (pointData 0) (pointData 1)) (.cons (segment (pointData 1) (pointData 2))
    (.cons (segment (pointData 2) (pointData 3)) (.cons (segment (pointData 3) (pointData 0))
      (.cons (segment (pointData (edgeIndex (some entry))) (pointData 4)) .nil))))

/-- Projection proof for the same original image curve's exact typed endpoint occurrences. -/
private theorem curves_readback_proof (entry : Quadrant) (pointData : VectorData Canonical 5) (edge : Fin 5) :
    curves entry pointData edge = segment (pointData (start entry edge)) (pointData (finish edge)) := by
  have positions : ∀ edge : Fin 5, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 ∨ edge = 4 := by decide
  rcases positions edge with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Each actual new image segment has its same original bounded source and target occurrence points. -/
theorem curves_endpoints (entry : Quadrant) (pointData : VectorData Canonical 5) (edge : Fin 5) :
    curves entry pointData edge = segment (pointData (start entry edge)) (pointData (finish edge)) :=
  curves_readback_proof entry pointData edge

/-- Materialize each genuine original image preparation once at its same retained curve index.

The original source preparation bank is independent and remains supplied
by the source path. Clients with an existing actual image preparation bank
can supply it directly to the mathematical transports below.
-/
def preparations (actual : VectorData RationalCurve 5) :
    DependentVector fun edge : Fin 5 => Prepared (actual edge) 0 1 :=
  DependentVector.ofFn fun edge => Prepared.ofCurve (actual edge) 0 1

/-- Projection proof for the actual computing image-preparation bank. -/
private theorem preparations_readback_proof (actual : VectorData RationalCurve 5) (edge : Fin 5) :
    (preparations actual).get edge = Prepared.ofCurve (actual edge) 0 1 :=
  DependentVector.ofFn_get _ edge

/-- Every newly materialized image preparation belongs to its same original curve and actual unit parameter. -/
theorem preparations_original (actual : VectorData RationalCurve 5) (edge : Fin 5) :
    (preparations actual).get edge = Prepared.ofCurve (actual edge) 0 1 :=
  preparations_readback_proof actual edge

/-- The same original canonical side's entire affine line is nonzero by its true local unit coordinate sum. -/
private theorem source_point_nonzero (source : Source parameter) (entry : Quadrant) (time : Rational) :
    (⟨((source.curves entry).point time).re, ((source.curves entry).point time).im⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  rewrite [source.curves_eq] at zero
  have real := congrArg (fun value : Pair Rational parameter => value.re) zero
  have imaginary := congrArg (fun value : Pair Rational parameter => value.im) zero
  have origin : (⟨((diamondSide entry).point time).re,
      ((diamondSide entry).point time).im⟩ : Point Rational) = ⟨0, 0⟩ := Point.ext real imaginary
  have localOrigin := (Quadrant.unrotate_eq_origin entry _).mpr origin
  have original : (⟨1 - time, time⟩ : Point Rational) = ⟨0, 0⟩ :=
    (diamondSide_local entry time).symm.trans localOrigin
  have first := congrArg Point.x original
  have last := congrArg Point.y original
  have unit : (1 : Rational) = 0 := by
    calc
      1 = (1 - time) + time := by ring1
      _ = 0 + 0 := congrArg₂ (fun x y : Rational => x + y) first last
      _ = 0 := by ring1
  exact (by decide : (1 : Rational) ≠ 0) unit

/-- Genuine original endpoint geometry excludes zero on every supplied actual unit phase curve. -/
private theorem source_position_nonzero (source : Source parameter) (phase : Direction parameter)
    (arc : Prefix source phase) (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
    (edge : Fin 5) {first last : Rational} (prepared : Prepared (curveData edge) first last) (time : Rational) :
    prepared.position parameter time ≠ 0 := by
  intro zero
  dsimp only [Prepared.position] at zero
  have positions : ∀ edge : Fin 5, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 ∨ edge = 4 := by decide
  rcases positions edge with rfl | rfl | rfl | rfl | rfl
  · have actual : curveData 0 = source.curves 0 := quarters_original 0
    rewrite [actual] at zero
    exact source_point_nonzero source 0 time zero
  · have actual : curveData 1 = source.curves 1 := quarters_original 1
    rewrite [actual] at zero
    exact source_point_nonzero source 1 time zero
  · have actual : curveData 2 = source.curves 2 := quarters_original 2
    rewrite [actual] at zero
    exact source_point_nonzero source 2 time zero
  · have actual : curveData 3 = source.curves 3 := quarters_original 3
    rewrite [actual] at zero
    exact source_point_nonzero source 3 time zero
  · have initial := (points_original _).trans (points_quarter source phase arc arc.quadrant)
    have terminal := (points_original _).trans (points_prefix source phase arc)
    have actual := segment_interval_point (source.curves arc.quadrant)
      ⟨(Quadrant.axis arc.quadrant).x, (Quadrant.axis arc.quadrant).y⟩
      ⟨(Quadrant.axis (Quadrant.next arc.quadrant)).x, (Quadrant.axis (Quadrant.next arc.quadrant)).y⟩
      (source.curves_eq arc.quadrant) 0 arc.time
      (pointData (edgeIndex (some arc.quadrant))) (pointData 4) initial terminal time
    rewrite [prefix_original, actual] at zero
    exact source_point_nonzero source arc.quadrant _ zero

/-- True original affine identities specialize the product derivative law with both supplied preparations. -/
private theorem coefficient_of_curves (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (factor : Direction parameter) (initial terminal : Canonical) (originalCurve imageCurve : RationalCurve)
    (original_eq : originalCurve = segment initial terminal)
    (image_eq : imageCurve = metricSegment form ⟨factor.value.re, -factor.value.im⟩ initial terminal)
    {first last : Rational} (original : Prepared originalCurve first last) (image : Prepared imageCurve first last)
    (positive : 0 < parameter) (time : Rational)
    (nonzero : original.position parameter (first + (last - first) * time) ≠ 0) :
    image.turningCoefficient parameter time = original.turningCoefficient parameter time := by
  cases original_eq
  cases image_eq
  exact metric_product_coefficient form diagonal factor.value initial terminal original image positive factor.nonzero
    time nonzero

/-- Actual source and image phase cells have the same genuine turning coefficient in the original parameter.

Both actual point/curve banks and supplied preparations remain inputs.
Original source occurrence readbacks and the genuine image endpoint map
identify their affine curves. True original derivative/product laws then
cancel the same nonzero factor, including descending and zero-width cells.
No coefficient, scanner or source-output comparison is a premise.
-/
theorem coefficient (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (edge : Fin 5) {first last : Rational}
    (original : Prepared (curveData edge) first last) (image : Prepared (imageCurves edge) first last)
    (time : Rational) : image.turningCoefficient parameter time = original.turningCoefficient parameter time := by
  have original_eq := Endpoint.curves_endpoints source phase arc pointData points_original curveData
    quarters_original prefix_original edge
  have image_eq : imageCurves edge = metricSegment form ⟨factor.value.re, -factor.value.im⟩
      (pointData (start arc.quadrant edge)) (pointData (finish edge)) :=
    (curves_original edge).trans (congrArg₂ segment (images_original _) (images_original _))
  exact coefficient_of_curves form diagonal factor _ _ _ _ original_eq image_eq original image source.positive time
    (source_position_nonzero source phase arc pointData points_original curveData quarters_original prefix_original
      edge original _)

/-- The same actual admitted source-cell program admits its genuine retained quadratic-product image cell.

The original program and its true original admission are consumed directly.
Both point banks, original curve parents and actual derivative/preparation
caches enter the genuine coefficient transport; no new program is produced.
-/
theorem admitted (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (curveData : VectorData RationalCurve 5)
    (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (edge : Fin 5) {first last : Rational}
    (original : Prepared (curveData edge) first last) (image : Prepared (imageCurves edge) first last)
    (actual : RefinementProgram) (original_admitted : actual.Admits (original.turningCoefficient parameter)) :
    actual.Admits (image.turningCoefficient parameter) :=
  original_admitted.congr (fun time _ _ =>
    (coefficient source phase arc form diagonal factor pointData points_original curveData quarters_original
      prefix_original imagePoints images_original imageCurves curves_original edge original image time).symm)

/-- Every actual product-image endpoint is nonzero by its same original point and quadratic factor. -/
theorem point_nonzero (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex)) (vertex : Fin 5) :
    imagePoints vertex ≠ 0 := by
  have nonzero : pointData vertex ≠ 0 := fun zero =>
    Endpoint.points_nonzero source phase arc vertex ((points_original vertex).symm.trans zero)
  have pairNonzero : (⟨(pointData vertex).re, (pointData vertex).im⟩ : Pair Rational parameter) ≠ 0 := by
    intro zero
    exact nonzero (Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter source.positive _ _ factor.nonzero pairNonzero
  have actual := (images_original vertex).trans (metricPoint_product form diagonal factor.value (pointData vertex))
  intro zero
  have complete : factor.value * (⟨(pointData vertex).re, (pointData vertex).im⟩ : Pair Rational parameter) = 0 :=
    Pair.ext (congrArg Basic.re (actual.symm.trans zero)) (congrArg Basic.im (actual.symm.trans zero))
  exact productNonzero complete

/-- Actual product-image determinants retain the same positive factor norm and original occurrence widths.

Both endpoint banks remain supplied. Original quarter/prefix incidences
compute the source determinant; the retained diagonal Gram form gives
exactly the original factor norm, rather than a newly selected scale.
-/
theorem determinant (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex)) (edge : Fin 5) :
    (imagePoints (start arc.quadrant edge)).re * (imagePoints (finish edge)).im -
        (imagePoints (start arc.quadrant edge)).im * (imagePoints (finish edge)).re =
      factor.value.norm * match edgeOccurrence edge with
        | some _ => 1
        | none => arc.time := by
  rewrite [images_original (start arc.quadrant edge), images_original (finish edge), metricPoint_determinant]
  have norm : form.quadrance ⟨factor.value.re, -factor.value.im⟩ = factor.value.norm := by
    dsimp only [Gram.quadrance, Gram.pairing]
    rewrite [diagonal]
    dsimp only [Pair.norm]
    ring1
  rewrite [norm]
  have actual := Endpoint.points_determinant source phase arc pointData points_original edge
  have reorder : positionDeterminant
      ⟨(pointData (start arc.quadrant edge)).re, (pointData (start arc.quadrant edge)).im⟩
      ⟨(pointData (finish edge)).re, (pointData (finish edge)).im⟩ =
      (pointData (start arc.quadrant edge)).re * (pointData (finish edge)).im -
        (pointData (start arc.quadrant edge)).im * (pointData (finish edge)).re := by
    dsimp only [positionDeterminant]
    ring1
  exact congrArg (fun width : Rational => factor.value.norm * width) (reorder.trans actual)

/-- Independently scan a supplied actual affine curve using the original retained unit preparation. -/
private def affineComparison (positive : 0 < parameter) (initial terminal : Canonical) (curve : RationalCurve)
    (original : curve = segment initial terminal) (prepared : Prepared curve 0 1)
    (oriented : 0 < initial.re * terminal.im - initial.im * terminal.re) :
    Path.Winding.Comparison prepared.edge parameter := by
  cases original
  exact Path.Winding.Comparison.ofAffine prepared.edge positive initial terminal
    (segment_edge_real initial terminal prepared) (segment_edge_imaginary initial terminal prepared)
    prepared.edge_start prepared.edge_stop oriented.ne'

/-- Independently scan a supplied actual constant affine curve using its genuine nonzero original endpoint. -/
private def constantComparison (positive : 0 < parameter) (point : Canonical) (curve : RationalCurve)
    (original : curve = segment point point) (prepared : Prepared curve 0 1) (nonzero : point ≠ 0) :
    Path.Winding.Comparison prepared.edge parameter := by
  cases original
  exact Path.Winding.Comparison.ofConstant prepared.edge positive point
    (fun time => (segment_edge_real point point prepared time).trans (by ring1))
    (fun time => (segment_edge_imaginary point point prepared time).trans (by ring1))
    prepared.edge_start prepared.edge_stop nonzero

/-- Any supplied actual affine scan retains its genuine positive endpoint turn. -/
private theorem affine_turn (positive : 0 < parameter) (initial terminal : Canonical) (curve : RationalCurve)
    (original : curve = segment initial terminal) (prepared : Prepared curve 0 1)
    (actual : Path.Winding.Comparison prepared.edge parameter)
    (oriented : 0 < initial.re * terminal.im - initial.im * terminal.re) :
    actual.traversal.turn = Lifted.positiveTurn positive
      (Direction.multiply positive actual.traversal.initial.direction.conjugate
        actual.traversal.terminal.direction) := by
  cases original
  exact Path.Winding.Comparison.turn_of_affine prepared.edge initial terminal
    (segment_edge_real initial terminal prepared) (segment_edge_imaginary initial terminal prepared)
    prepared.edge_start prepared.edge_stop actual oriented

/-- Any supplied actual constant scan retains its genuine zero displacement. -/
private theorem constant_turn (positive : 0 < parameter) (point : Canonical) (curve : RationalCurve)
    (original : curve = segment point point) (prepared : Prepared curve 0 1)
    (actual : Path.Winding.Comparison prepared.edge parameter) : actual.traversal.turn = Lifted.zero positive := by
  cases original
  exact Path.Winding.Comparison.turn_of_constant prepared.edge point
    (fun time => (segment_edge_real point point prepared time).trans (by ring1))
    (fun time => (segment_edge_imaginary point point prepared time).trans (by ring1)) actual

/-- Construct an actual product-image scan from its original occurrence and supplied target curve/preparation.

Every full quarter has positive original determinant. The genuine final
prefix either has positive width or is an actual nonzero constant curve.
Both branches construct clearance for the same retained target edge and
invoke its original scanner; no count, desired turn or comparison is input.
-/
def comparison (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (edge : Fin 5) (prepared : Prepared (imageCurves edge) 0 1) : Path.Winding.Comparison prepared.edge parameter := by
  have normPositive := Pair.norm_pos source.positive factor.value factor.nonzero
  have oriented := determinant source phase arc form diagonal factor pointData points_original imagePoints
    images_original edge
  cases actual : edgeOccurrence edge with
  | some entry =>
      rewrite [actual] at oriented
      exact affineComparison source.positive _ _ _ (curves_original edge) prepared
        (oriented.trans_gt (Arithmetic.mul_pos_direct normPositive (by change (0 : Rational) < 1; decide)))
  | none =>
      rewrite [actual] at oriented
      have index : edge = 4 := by
        have retained := edgeIndex_occurrence edge
        rewrite [actual] at retained
        exact retained.symm
      by_cases zero : arc.time = 0
      · have same : pointData 4 = pointData (edgeIndex (some arc.quadrant)) :=
          (points_original 4).trans ((points_prefix_of_zero source phase arc zero).trans
            (points_original _).symm)
        have images : imagePoints 4 = imagePoints (edgeIndex (some arc.quadrant)) :=
          (images_original 4).trans ((congrArg (metricPoint form ⟨factor.value.re, -factor.value.im⟩) same).trans
            (images_original _).symm)
        have curve : imageCurves edge = segment (imagePoints (start arc.quadrant edge))
            (imagePoints (start arc.quadrant edge)) := by
          rewrite [index]
          exact (curves_original 4).trans (congrArg (segment (imagePoints (start arc.quadrant 4))) images)
        exact constantComparison source.positive _ _ curve prepared
          (point_nonzero source phase arc form diagonal factor pointData points_original imagePoints images_original _)
      · have widthPositive : 0 < arc.time := by
          rcases lt_trichotomy 0 arc.time with positive | same | negative
          · exact positive
          · exact False.elim (zero same.symm)
          · exact False.elim (negative.not_ge arc.bounds.1)
        exact affineComparison source.positive _ _ _ (curves_original edge) prepared
          (oriented.trans_gt (Arithmetic.mul_pos_direct normPositive widthPositive))

/-- Materialize each actual product-image scan once from the same supplied point, curve and preparation banks. -/
def comparisons (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (prepared : DependentVector fun edge => Prepared (imageCurves edge) 0 1) :
    DependentVector fun edge => Path.Winding.Comparison (prepared.get edge).edge parameter :=
  DependentVector.ofFn fun edge => comparison source phase arc form diagonal factor pointData points_original
    imagePoints images_original imageCurves curves_original edge (prepared.get edge)

/-- Projection proof for the same retained actual product-image comparison bank. -/
private theorem comparisons_readback_proof (source : Source parameter) (phase : Direction parameter)
    (arc : Prefix source phase) (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (factor : Direction parameter) (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (prepared : DependentVector fun edge => Prepared (imageCurves edge) 0 1) (edge : Fin 5) :
    (comparisons source phase arc form diagonal factor pointData points_original imagePoints images_original
      imageCurves curves_original prepared).get edge =
      comparison source phase arc form diagonal factor pointData points_original imagePoints images_original
        imageCurves curves_original edge (prepared.get edge) := DependentVector.ofFn_get _ edge

/-- Every retained product scan is the same original occurrence's once-materialized independent comparison. -/
theorem comparisons_original (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (prepared : DependentVector fun edge => Prepared (imageCurves edge) 0 1) (edge : Fin 5) :
    (comparisons source phase arc form diagonal factor pointData points_original imagePoints images_original
      imageCurves curves_original prepared).get edge =
      comparison source phase arc form diagonal factor pointData points_original imagePoints images_original
        imageCurves curves_original edge (prepared.get edge) :=
  comparisons_readback_proof source phase arc form diagonal factor pointData points_original imagePoints
    images_original imageCurves curves_original prepared edge

/-- Each supplied actual product-image traversal reads its genuine oriented endpoint turn or constant displacement.

The same original occurrence determines whether the geometric source width
is positive or zero. The proof consumes the actual retained comparison and
its own endpoint normalization caches; it constructs no scan or target
winding and assumes no desired turn equality.
-/
theorem turn (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (pointData : VectorData Canonical 5)
    (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (pointData vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (edge : Fin 5) (prepared : Prepared (imageCurves edge) 0 1)
    (actual : Path.Winding.Comparison prepared.edge parameter) :
    actual.traversal.turn = match edgeOccurrence edge with
      | some _ => Lifted.positiveTurn source.positive
          (Direction.multiply source.positive actual.traversal.initial.direction.conjugate
            actual.traversal.terminal.direction)
      | none => if arc.time = 0 then Lifted.zero source.positive else Lifted.positiveTurn source.positive
          (Direction.multiply source.positive actual.traversal.initial.direction.conjugate
            actual.traversal.terminal.direction) := by
  have normPositive := Pair.norm_pos source.positive factor.value factor.nonzero
  have oriented := determinant source phase arc form diagonal factor pointData points_original imagePoints
    images_original edge
  cases occurrence : edgeOccurrence edge with
  | some entry =>
      rewrite [occurrence] at oriented
      exact affine_turn source.positive _ _ _ (curves_original edge) prepared actual
        (oriented.trans_gt (Arithmetic.mul_pos_direct normPositive (by change (0 : Rational) < 1; decide)))
  | none =>
      rewrite [occurrence] at oriented
      have index : edge = 4 := by
        have retained := edgeIndex_occurrence edge
        rewrite [occurrence] at retained
        exact retained.symm
      by_cases zero : arc.time = 0
      · rewrite [ite_eq_left zero]
        have same : pointData 4 = pointData (edgeIndex (some arc.quadrant)) :=
          (points_original 4).trans ((points_prefix_of_zero source phase arc zero).trans
            (points_original _).symm)
        have images : imagePoints 4 = imagePoints (edgeIndex (some arc.quadrant)) :=
          (images_original 4).trans ((congrArg (metricPoint form ⟨factor.value.re, -factor.value.im⟩) same).trans
            (images_original _).symm)
        have curve : imageCurves edge = segment (imagePoints (start arc.quadrant edge))
            (imagePoints (start arc.quadrant edge)) := by
          rewrite [index]
          exact (curves_original 4).trans (congrArg (segment (imagePoints (start arc.quadrant 4))) images)
        exact constant_turn source.positive _ _ curve prepared actual
      · rewrite [ite_eq_right zero]
        have widthPositive : 0 < arc.time := by
          rcases lt_trichotomy 0 arc.time with positive | same | negative
          · exact positive
          · exact False.elim (zero same.symm)
          · exact False.elim (negative.not_ge arc.bounds.1)
        exact affine_turn source.positive _ _ _ (curves_original edge) prepared actual
          (oriented.trans_gt (Arithmetic.mul_pos_direct normPositive widthPositive))

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
