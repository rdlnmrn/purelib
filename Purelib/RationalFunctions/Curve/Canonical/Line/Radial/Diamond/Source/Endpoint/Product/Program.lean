module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Tactic.Ring

/-!
# Original admitted cells of a quadratic-product phase word

Each actual image edge retains its complete original axis partition.
The same bounded cells select intervals of the original source quarters;
the genuine prefix uses its actual retained endpoint scale. Source and
image preparations remain separate, with their original curve parents.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

/-- The same original phase occurrence selects its actual parent quarter. -/
@[expose] def originalQuarter {source : Source parameter} {phase : Direction parameter}
    (arc : Prefix source phase) (edge : Fin 5) : Quadrant :=
  match edgeOccurrence edge with
  | some entry => entry
  | none => arc.quadrant

/-- The same original phase occurrence retains its full-side or genuine prefix endpoint scale. -/
@[expose] def originalWidth {source : Source parameter} {phase : Direction parameter}
    (arc : Prefix source phase) (edge : Fin 5) : Rational :=
  match edgeOccurrence edge with
  | some _ => 1
  | none => arc.time

/-- Every actual occurrence's original endpoint scale lies in the closed original unit side. -/
theorem originalWidth_bounds {source : Source parameter} {phase : Direction parameter}
    (arc : Prefix source phase) (edge : Fin 5) : 0 ≤ originalWidth arc edge ∧ originalWidth arc edge ≤ 1 := by
  dsimp only [originalWidth]
  cases edgeOccurrence edge with
  | some entry =>
      change (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1
      exact ⟨by decide, Basic.le_refl _⟩
  | none =>
      change 0 ≤ arc.time ∧ arc.time ≤ 1
      exact arc.bounds

/-- Materialize all five original image-axis partitions once, retaining their actual endpoint parents. -/
def partitions (entry : Quadrant) (pointData : VectorData Canonical 5) :
    DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))) :=
  DependentVector.ofFn fun edge => partition (pointData (start entry edge)) (pointData (finish edge))

/-- Each retained image partition is the original complete axis-cut construction on its same endpoints. -/
theorem partitions_get (entry : Quadrant) (pointData : VectorData Canonical 5) (edge : Fin 5) :
    (partitions entry pointData).get edge = partition (pointData (start entry edge)) (pointData (finish edge)) :=
  DependentVector.ofFn_get _ edge

variable {entry : Quadrant} {pointData : VectorData Canonical 5}
  (actual : DependentVector fun edge : Fin 5 =>
    AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))

/-- Every bounded actual partition cell has both endpoints in the original closed unit edge. -/
theorem cell_bounds (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    (0 ≤ (cellAt (actual.get edge) cell).lower ∧ (cellAt (actual.get edge) cell).lower ≤ 1) ∧
      (0 ≤ (cellAt (actual.get edge) cell).upper ∧ (cellAt (actual.get edge) cell).upper ≤ 1) := by
  have bounds := (actual.get edge).interval_bounds (cellAt_mem (actual.get edge) cell)
  exact ⟨⟨bounds.1, (cellAt (actual.get edge) cell).ordered.le.trans bounds.2⟩,
    ⟨bounds.1.trans (cellAt (actual.get edge) cell).ordered.le, bounds.2⟩⟩

/-- Materialize the actual original radial parameter matrix for every retained bounded image cell. -/
def matrices : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (actual.get edge).count :=
  DependentVector.ofFn fun edge => vectorOfFn fun cell =>
    parameterMatrix (quadrant (pointData (start entry edge)) (pointData (finish edge))
      (cellAt (actual.get edge) cell)) (pointData (start entry edge)) (pointData (finish edge))

/-- Read the same retained original radial parameter matrix without reconstructing a partition. -/
theorem matrices_get (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((matrices actual).get edge) cell =
      parameterMatrix (quadrant (pointData (start entry edge)) (pointData (finish edge))
        (cellAt (actual.get edge) cell)) (pointData (start entry edge)) (pointData (finish edge)) := by
  dsimp only [matrices]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Materialize the original affine-restricted matrices from the supplied actual matrix bank once. -/
def restrictedMatrices
    (maps : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (actual.get edge).count) :
    DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (actual.get edge).count :=
  DependentVector.ofFn fun edge => vectorOfFn fun cell =>
    Parameter.restrict ((maps.get edge) cell)
      (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper

/-- Every restricted matrix consumes the same supplied original matrix and actual bounded endpoints. -/
theorem restrictedMatrices_get
    (maps : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (actual.get edge).count)
    (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((restrictedMatrices actual maps).get edge) cell = Parameter.restrict ((maps.get edge) cell)
      (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper := by
  dsimp only [restrictedMatrices]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Materialize each actual original radial denominator floor from its same bounded endpoint pair. -/
def floors : DependentVector fun edge : Fin 5 => VectorData Rational (actual.get edge).count :=
  DependentVector.ofFn fun edge => vectorOfFn fun cell =>
    Radial.floor (quadrant (pointData (start entry edge)) (pointData (finish edge))
      (cellAt (actual.get edge) cell)) (pointData (start entry edge)) (pointData (finish edge))
      (cellAt (actual.get edge) cell)

/-- Read the retained actual floor on the same original edge and bounded cell. -/
theorem floors_get (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((floors actual).get edge) cell =
      Radial.floor (quadrant (pointData (start entry edge)) (pointData (finish edge))
        (cellAt (actual.get edge) cell)) (pointData (start entry edge)) (pointData (finish edge))
        (cellAt (actual.get edge) cell) := by
  dsimp only [floors]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Restrict each supplied actual image preparation while retaining its original curve and differential bank. -/
def physicalPreparations (curveData : VectorData RationalCurve 5)
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1) :
    DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (actual.get edge).count =>
      Prepared (curveData edge) (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper :=
  DependentVector.ofFn fun edge => DependentVector.ofFn fun cell =>
    (whole.get edge).restrict (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper

/-- Each actual physical cell adopts the same complete original restricted preparation. -/
theorem physicalPreparations_get (curveData : VectorData RationalCurve 5)
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((physicalPreparations actual curveData whole).get edge).get cell =
      (whole.get edge).restrict (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper := by
  dsimp only [physicalPreparations]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Prepare each genuine projected cell once using its same original physical curve and supplied radial matrix. -/
def projectedPreparations (curveData : VectorData RationalCurve 5)
    (maps : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (actual.get edge).count) :
    DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (actual.get edge).count =>
      Prepared (project (curveData edge) ((maps.get edge) cell))
        (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper :=
  DependentVector.ofFn fun edge => DependentVector.ofFn fun cell =>
    Prepared.ofCurve (project (curveData edge) ((maps.get edge) cell))
      (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper

/-- The actual projected cell retains its once-computed original curve preparation. -/
theorem projectedPreparations_get (curveData : VectorData RationalCurve 5)
    (maps : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (actual.get edge).count)
    (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((projectedPreparations actual curveData maps).get edge).get cell =
      Prepared.ofCurve (project (curveData edge) ((maps.get edge) cell))
        (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper := by
  dsimp only [projectedPreparations]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

variable (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)

/-- The same original source-parent interval lies in its closed unit side, including a zero prefix. -/
theorem sourceCell_bounds (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    (0 ≤ 0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower ∧
      0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower ≤ 1) ∧
    (0 ≤ 0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper ∧
      0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper ≤ 1) := by
  have endpoints := cell_bounds actual edge cell
  have first := Purelib.Geometry.Rational.Box.coordinate_between
    (show (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 from ⟨Basic.le_refl _, by decide⟩)
    (originalWidth_bounds arc edge) endpoints.1
  have last := Purelib.Geometry.Rational.Box.coordinate_between
    (show (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 from ⟨Basic.le_refl _, by decide⟩)
    (originalWidth_bounds arc edge) endpoints.2
  have scalar (time : Rational) : 0 + time * (originalWidth arc edge - 0) =
      0 + (originalWidth arc edge - 0) * time := by ring1
  rewrite [scalar] at first last
  exact ⟨first, last⟩

/-- Retain each original source quarter's supplied differential while preparing its actual preimage cell. -/
def sourcePreparations :
    DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (actual.get edge).count =>
      Prepared (source.curves (originalQuarter arc edge))
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper) :=
  DependentVector.ofFn fun edge => DependentVector.ofFn fun cell =>
    (source.preparations.get (originalQuarter arc edge)).restrict
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper)

/-- Every actual source preimage preparation keeps the same complete original restricted cache. -/
theorem sourcePreparations_get (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((sourcePreparations actual source phase arc).get edge).get cell =
      (source.preparations.get (originalQuarter arc edge)).restrict
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper) := by
  dsimp only [sourcePreparations]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Construct each genuine source-parent rational coefficient once from the same retained bounded interval. -/
def sourceExpressions :
    DependentVector fun edge : Fin 5 => VectorData RationalPolynomial (actual.get edge).count :=
  DependentVector.ofFn fun edge => vectorOfFn fun cell =>
    source.intervalExpression (originalQuarter arc edge)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper)

/-- Read the original retained coefficient expression on its same source quarter and exact preimage endpoints. -/
theorem sourceExpressions_get (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((sourceExpressions actual source phase arc).get edge) cell =
      source.intervalExpression (originalQuarter arc edge)
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper) := by
  dsimp only [sourceExpressions]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

variable (originalPreparations :
  DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (actual.get edge).count =>
    Prepared (source.curves (originalQuarter arc edge))
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper))
  (expressions : DependentVector fun edge : Fin 5 => VectorData RationalPolynomial (actual.get edge).count)
  (expressions_original : ∀ edge cell, (expressions.get edge) cell =
    source.intervalExpression (originalQuarter arc edge)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper))

/-- Construct the original bounded rational programs from supplied actual expressions and source preparation caches.

Every row shares the same source floor, ceiling, reciprocal and contraction
block. The actual expression's numerator/residual tables are computed once
per bounded cell by the original interval constructor; no source, curve or
derivative bank is reconstructed.
-/
def sourcePrograms :
    DependentVector fun edge : Fin 5 => VectorData RefinementProgram (actual.get edge).count :=
  DependentVector.ofFn fun edge => vectorOfFn fun cell =>
    source.intervalProgram (originalQuarter arc edge)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper)
      (sourceCell_bounds actual source phase arc edge cell).1
      (sourceCell_bounds actual source phase arc edge cell).2
      ((originalPreparations.get edge).get cell) ((expressions.get edge) cell) (expressions_original edge cell)

/-- Each retained program consumes the same supplied expression and preparation heads. -/
theorem sourcePrograms_get (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    ((sourcePrograms actual source phase arc originalPreparations expressions expressions_original).get edge) cell =
      source.intervalProgram (originalQuarter arc edge)
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
        (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper)
        (sourceCell_bounds actual source phase arc edge cell).1
        (sourceCell_bounds actual source phase arc edge cell).2
        ((originalPreparations.get edge).get cell) ((expressions.get edge) cell) (expressions_original edge cell) := by
  dsimp only [sourcePrograms]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Genuine original side bounds admit every constructed source-parent program on its same supplied preparation. -/
theorem sourcePrograms_admitted (edge : Fin 5) (cell : Fin (actual.get edge).count) :
    (((sourcePrograms actual source phase arc originalPreparations expressions expressions_original).get edge)
      cell).Admits
      (((originalPreparations.get edge).get cell).turningCoefficient parameter) := by
  rewrite [sourcePrograms_get]
  exact source.interval_admitted (originalQuarter arc edge)
    (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
    (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper)
    (sourceCell_bounds actual source phase arc edge cell).1
    (sourceCell_bounds actual source phase arc edge cell).2
    ((originalPreparations.get edge).get cell) ((expressions.get edge) cell) (expressions_original edge cell)

omit originalPreparations expressions expressions_original in
/-- A true parent-quarter cell admission transports to the same actual phase-word edge cell.

Full quarters retain their literal original source parent. The prefix
uses the true affine endpoint map with the actual Prefix scale, including
scale zero. Genuine derivative laws derive the coefficient identity;
neither admission on the target nor a desired output equality is supplied.
-/
theorem sourceCell_admitted (originalPoints : VectorData Canonical 5)
    (points_original : ∀ vertex, originalPoints vertex = Endpoint.points source phase arc vertex)
    (curves : VectorData RationalCurve 5)
    (quarters_original : ∀ quarter, curves (edgeIndex (some quarter)) = source.curves quarter)
    (prefix_original : curves 4 =
      segment (originalPoints (edgeIndex (some arc.quadrant))) (originalPoints 4))
    (edge : Fin 5) (cell : Fin (actual.get edge).count)
    (original : Prepared (source.curves (originalQuarter arc edge))
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper))
    (physical : Prepared (curves edge) (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper)
    (program : RefinementProgram) (admitted : program.Admits (original.turningCoefficient parameter)) :
    program.Admits (physical.turningCoefficient parameter) := by
  cases occurrence : edgeOccurrence edge with
  | some quarter =>
      have parent : originalQuarter arc edge = quarter := by
        dsimp only [originalQuarter]
        rewrite [occurrence]
        rfl
      have width : originalWidth arc edge = 1 := by
        dsimp only [originalWidth]
        rewrite [occurrence]
        rfl
      have index := edgeIndex_occurrence edge
      rewrite [occurrence] at index
      have curve_original : source.curves (originalQuarter arc edge) = curves edge :=
        (congrArg source.curves parent).trans ((quarters_original quarter).symm.trans (congrArg curves index))
      have scalar (time : Rational) : 0 + (originalWidth arc edge - 0) * time = time := by
        rewrite [width]
        ring1
      exact admitted.congr (fun time _ _ => original.turningCoefficient_congr physical
        curve_original (scalar _) (scalar _) parameter time)
  | none =>
      have index := edgeIndex_occurrence edge
      rewrite [occurrence] at index
      change (4 : Fin 5) = edge at index
      subst edge
      let retained : Prepared
          (segment (originalPoints (edgeIndex (some arc.quadrant))) (originalPoints 4))
          (cellAt (actual.get 4) cell).lower (cellAt (actual.get 4) cell).upper := prefix_original ▸ physical
      have initial := (points_original (edgeIndex (some arc.quadrant))).trans
        (points_quarter source phase arc arc.quadrant)
      have terminal := (points_original 4).trans (points_prefix source phase arc)
      have genuine := segment_interval_restrict_admitted (source.curves arc.quadrant)
        ⟨(Quadrant.axis arc.quadrant).x, (Quadrant.axis arc.quadrant).y⟩
        ⟨(Quadrant.axis (Quadrant.next arc.quadrant)).x, (Quadrant.axis (Quadrant.next arc.quadrant)).y⟩
        (source.curves_eq arc.quadrant) 0 arc.time
        (originalPoints (edgeIndex (some arc.quadrant))) (originalPoints 4) initial terminal
        (cellAt (actual.get 4) cell).lower (cellAt (actual.get 4) cell).upper
        original retained parameter program admitted
      exact genuine.congr (fun time _ _ => retained.turningCoefficient_congr physical
        prefix_original.symm rfl rfl parameter time)

omit originalPreparations expressions expressions_original in
/-- The same genuine source-parent program admits its actual bounded product-image cell.

Actual parent-quarter and prefix incidences derive the source-cell
coefficient. The original quadratic-product tangent laws then transport
that same admitted program to the supplied image preparation. All curve,
derivative, program and bounded-cell owners remain inputs; neither a
target admission nor a desired source comparison is a premise.
-/
theorem imageCell_admitted (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (factor : Direction parameter)
    (originalPoints : VectorData Canonical 5)
    (points_original : ∀ vertex, originalPoints vertex = Endpoint.points source phase arc vertex)
    (curves : VectorData RationalCurve 5)
    (quarters_original : ∀ quarter, curves (edgeIndex (some quarter)) = source.curves quarter)
    (prefix_original : curves 4 =
      segment (originalPoints (edgeIndex (some arc.quadrant))) (originalPoints 4))
    (imagePoints : VectorData Canonical 5)
    (images_original : ∀ vertex, imagePoints vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (originalPoints vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    (edge : Fin 5) (cell : Fin (actual.get edge).count)
    (original : Prepared (source.curves (originalQuarter arc edge))
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (actual.get edge) cell).upper))
    (physical : Prepared (curves edge) (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper)
    (image : Prepared (imageCurves edge) (cellAt (actual.get edge) cell).lower (cellAt (actual.get edge) cell).upper)
    (program : RefinementProgram) (genuine : program.Admits (original.turningCoefficient parameter)) :
    program.Admits (image.turningCoefficient parameter) :=
  admitted source phase arc form diagonal factor originalPoints points_original curves quarters_original
    prefix_original imagePoints images_original imageCurves curves_original edge physical image program
    (sourceCell_admitted actual source phase arc originalPoints points_original curves quarters_original
      prefix_original edge cell original physical program genuine)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
