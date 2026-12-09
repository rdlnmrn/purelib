module

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Program
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Winding
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Winding
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
public import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Integration.CertifiedProgram
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Tactic.Ring

/-!
# Actual product-source endpoint composition

The same original whole source, exhaustive radial cells, supplied scan
banks and materialized reassembly determine an operational endpoint
comparison. Its integer term is derived from the actual product-image
scans. No source balance, desired carry or normalized reading is input.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective.Homography

namespace Cells

/-- Original source-quarter preparations at every retained product-image cell's true preimage interval. -/
abbrev Preparations {parameter : Rational} {entry : Quadrant} {pointData : VectorData Canonical 5}
    (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))
    (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase) :=
  DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (partitions.get edge).count =>
    Prepared (source.curves (originalQuarter arc edge))
      (0 + (originalWidth arc edge - 0) * (cellAt (partitions.get edge) cell).lower)
      (0 + (originalWidth arc edge - 0) * (cellAt (partitions.get edge) cell).upper)

universe u

/-- An ordered bounded row bank indexed by the unchanged actual product-image axis partitions. -/
abbrev Rows {entry : Quadrant} {pointData : VectorData Canonical 5}
    (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge)))) (value : Type u) :=
  DependentVector fun edge : Fin 5 => VectorData value (partitions.get edge).count

/-- Exact original source-expression provenance at each retained bounded preimage interval. -/
@[expose] def ExpressionsOriginal {parameter : Rational} {entry : Quadrant} {pointData : VectorData Canonical 5}
    (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))
    (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (expressions : Rows partitions RationalPolynomial) : Prop :=
  ∀ edge cell, (expressions.get edge) cell = source.intervalExpression (originalQuarter arc edge)
    (0 + (originalWidth arc edge - 0) * (cellAt (partitions.get edge) cell).lower)
    (0 + (originalWidth arc edge - 0) * (cellAt (partitions.get edge) cell).upper)

set_option genInjectivity false in
/-- Exact original provenance and fold equations for retained product-image cell caches. -/
structure Laws {parameter : Rational} {entry : Quadrant} {pointData : VectorData Canonical 5}
    (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))
    (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (preparations : Preparations partitions source phase arc)
    (expressions : Rows partitions RationalPolynomial)
    (programs : Rows partitions RefinementProgram)
    (heads : Rows partitions CoherentNamed)
    (pieceWords : VectorData (List RefinementProgram) 5)
    (occurrences : List (Primitive.CellOccurrence partitions))
    (geometric : GeometricApproximation) (output : CoherentNamed) : Prop where
  /-- The retained expression bank uses the original source-quarter interval constructor. -/
  expressions_eq : ExpressionsOriginal partitions source phase arc expressions
  /-- The retained programmes are exactly the original factory on the same supplied source preparations and tables. -/
  programs_eq : programs =
    sourcePrograms partitions source phase arc preparations expressions expressions_eq
  /-- Every saved bounded output head belongs to its same retained programme. -/
  heads_eq : ∀ (edge : Fin 5) (cell : Fin (partitions.get edge).count),
    (heads.get edge) cell = ((programs.get edge) cell).output
  /-- Every saved programme row preserves the original bounded index order. -/
  pieceWords_eq : ∀ edge : Fin 5, pieceWords edge = List.ofFn (fun cell => (programs.get edge) cell)
  /-- The saved occurrence inventory is the exhaustive original cell word, including its order. -/
  occurrences_eq : occurrences = Primitive.wordCells partitions (Endpoint.word arc.quadrant)
  /-- The whole geometric fold retains precisely the saved programme occurrences. -/
  geometric_eq : geometric = RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)
  /-- The whole output fold retains precisely the saved programme occurrences. -/
  output_eq : output = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)

end Cells

set_option genInjectivity false in
/-- Retained original source-cell programmes, observations and ordered whole folds of a product-image word.

The nominal structure keeps each original preparation, coefficient expression,
programme and head, together with its actual constructor equations in `laws`.
The cell inventory preserves signed word order. Only one whole geometric fold
and one fold of the saved heads are retained; no per-head geometric
observation or source/count relation is added.
-/
structure Cells {parameter : Rational} {entry : Quadrant} {pointData : VectorData Canonical 5}
    (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))
    (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase) where
  /-- The same retained source-parent preparation bank. -/
  preparations : Cells.Preparations partitions source phase arc
  /-- The same retained coefficient-expression bank. -/
  expressions : Cells.Rows partitions RationalPolynomial
  /-- The same original bounded programme bank. -/
  programs : Cells.Rows partitions RefinementProgram
  /-- The same saved output heads, without observing a programme again. -/
  heads : Cells.Rows partitions CoherentNamed
  /-- Each same retained bounded programme row. -/
  pieceWords : VectorData (List RefinementProgram) 5
  /-- The unchanged original word's ordered bounded occurrences. -/
  occurrences : List (Primitive.CellOccurrence partitions)
  /-- The single saved whole-cell geometric fold. -/
  geometric : GeometricApproximation
  /-- The single saved fold of the retained bounded output heads. -/
  output : CoherentNamed
  /-- Exact original constructor and fold provenance for every retained cell cache. -/
  laws : Cells.Laws partitions source phase arc preparations expressions programs heads
    pieceWords occurrences geometric output

namespace Cells

variable {parameter : Rational} {entry : Quadrant} {pointData : VectorData Canonical 5}
  {partitions : DependentVector fun edge : Fin 5 =>
    AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge)))}
  {source : Source parameter} {phase : Direction parameter} {arc : Prefix source phase}

/-- The retained expression bank uses the original source-quarter interval constructor. -/
theorem expressions_original (actual : Cells partitions source phase arc) :
    ExpressionsOriginal partitions source phase arc actual.expressions :=
  actual.laws.expressions_eq

/-- The retained programmes are exactly the original factory on the same supplied source preparations and tables. -/
theorem programs_original (actual : Cells partitions source phase arc) :
    actual.programs =
      sourcePrograms partitions source phase arc actual.preparations actual.expressions actual.expressions_original :=
  actual.laws.programs_eq

/-- Every saved bounded output head belongs to its same retained programme. -/
theorem heads_original (actual : Cells partitions source phase arc)
    (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
    (actual.heads.get edge) cell = ((actual.programs.get edge) cell).output :=
  actual.laws.heads_eq edge cell

/-- Every saved programme row preserves the original bounded index order. -/
theorem pieceWords_original (actual : Cells partitions source phase arc) (edge : Fin 5) :
    actual.pieceWords edge = List.ofFn (fun cell => (actual.programs.get edge) cell) :=
  actual.laws.pieceWords_eq edge

/-- The saved occurrence inventory is the exhaustive original cell word, including its order. -/
theorem occurrences_original (actual : Cells partitions source phase arc) :
    actual.occurrences = Primitive.wordCells partitions (Endpoint.word arc.quadrant) :=
  actual.laws.occurrences_eq

/-- The whole geometric fold retains precisely the saved programme occurrences. -/
theorem geometric_original (actual : Cells partitions source phase arc) :
    actual.geometric = RefinementProgram.geometricSum
      (actual.occurrences.map fun occurrence => (actual.programs.get occurrence.1) occurrence.2) :=
  actual.laws.geometric_eq

/-- The whole output fold retains precisely the saved programme occurrences. -/
theorem output_original (actual : Cells partitions source phase arc) :
    actual.output = RefinementProgram.outputSum
      (actual.occurrences.map fun occurrence => (actual.programs.get occurrence.1) occurrence.2) :=
  actual.laws.output_eq

/-- Original factory provenance derives admission on the same retained source-parent preparation. -/
theorem admitted (actual : Cells partitions source phase arc) (edge : Fin 5)
    (cell : Fin (partitions.get edge).count) : ((actual.programs.get edge) cell).Admits
      (((actual.preparations.get edge).get cell).turningCoefficient parameter) := by
  have same := congrArg (fun values : Rows partitions RefinementProgram => (values.get edge) cell)
    actual.programs_original
  rewrite [same]
  exact sourcePrograms_admitted partitions source phase arc actual.preparations actual.expressions
    actual.expressions_original edge cell

/-- Genuine source-parent admission transports the same cached programme to its actual product-image cell.

Both original and image preparations retain their actual curve parents.
The original affine product identities derive coefficient transport and
nonzero provenance; no target admission or output relation is supplied.
-/
theorem image_admitted (actual : Cells partitions source phase arc)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
    (originalPoints : VectorData Canonical 5)
    (points_original : ∀ vertex, originalPoints vertex = Endpoint.points source phase arc vertex)
    (curves : VectorData RationalCurve 5)
    (quarters_original : ∀ quarter, curves (edgeIndex (some quarter)) = source.curves quarter)
    (prefix_original : curves 4 =
      segment (originalPoints (edgeIndex (some arc.quadrant))) (originalPoints 4))
    (images_original : ∀ vertex, pointData vertex =
      metricPoint form ⟨factor.value.re, -factor.value.im⟩ (originalPoints vertex))
    (imageCurves : VectorData RationalCurve 5)
    (curves_original : ∀ edge, imageCurves edge =
      segment (pointData (start arc.quadrant edge)) (pointData (finish edge)))
    (edge : Fin 5) (cell : Fin (partitions.get edge).count)
    (physical : Prepared (curves edge)
      (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
    (image : Prepared (imageCurves edge)
      (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper) :
    ((actual.programs.get edge) cell).Admits (image.turningCoefficient parameter) :=
  imageCell_admitted partitions source phase arc form diagonal factor originalPoints points_original curves
    quarters_original prefix_original pointData images_original imageCurves curves_original edge cell
    ((actual.preparations.get edge).get cell) physical image ((actual.programs.get edge) cell)
    (actual.admitted edge cell)

/-- Adopt complete existing cell caches by their original constructor and fold equations.

Every supplied runtime value remains the same tuple field. The equations
certify actual programme ownership and inventory; they supply no desired
source reading, carry or admission on a different curve.
-/
@[expose] def ofCaches
    (original : Preparations partitions source phase arc)
    (expressions : Rows partitions RationalPolynomial)
    (expressionsOriginal : ExpressionsOriginal partitions source phase arc expressions)
    (programs : Rows partitions RefinementProgram)
    (programsOriginal : programs = sourcePrograms partitions source phase arc original expressions expressionsOriginal)
    (heads : Rows partitions CoherentNamed)
    (headsOriginal : ∀ edge cell, (heads.get edge) cell = ((programs.get edge) cell).output)
    (pieceWords : VectorData (List RefinementProgram) 5)
    (pieceWordsOriginal : ∀ edge, pieceWords edge = List.ofFn (fun cell => (programs.get edge) cell))
    (occurrences : List (Primitive.CellOccurrence partitions))
    (inventory : occurrences = Primitive.wordCells partitions (Endpoint.word arc.quadrant))
    (geometric : GeometricApproximation)
    (geometricOriginal : geometric = RefinementProgram.geometricSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
    (output : CoherentNamed)
    (outputOriginal : output = RefinementProgram.outputSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)) :
    Cells partitions source phase arc :=
  ⟨original, expressions, programs, heads, pieceWords, occurrences, geometric, output,
    ⟨expressionsOriginal, programsOriginal, headsOriginal, pieceWordsOriginal,
      inventory, geometricOriginal, outputOriginal⟩⟩

/-- Folding the saved heads preserves the same programme word without another head observation. -/
private theorem sum_heads (programs : Rows partitions RefinementProgram)
    (heads : Rows partitions CoherentNamed)
    (original : ∀ edge cell, (heads.get edge) cell = ((programs.get edge) cell).output)
    (occurrences : List (Primitive.CellOccurrence partitions)) :
    Coherent.Additive.Sum.sumList (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2) =
      RefinementProgram.outputSum
        (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  rewrite [Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Map.map_congr_left
  intro occurrence _
  exact original occurrence.1 occurrence.2

/-- Construct only missing source-cell caches on the same actual bounded image partitions.

The original source provides the shared floor, ceiling, reciprocal and
contraction block. Each source preparation, coefficient table, programme,
head and row is materialized once, then the same tuple adopter retains
the ordered inventory and its two whole folds.
-/
def prepare (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))
    (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase) :
    Cells partitions source phase arc :=
  let original := sourcePreparations partitions source phase arc
  let expressions := sourceExpressions partitions source phase arc
  let expressionsOriginal := sourceExpressions_get partitions source phase arc
  let programs := sourcePrograms partitions source phase arc original expressions expressionsOriginal
  let heads := DependentVector.ofFn fun edge : Fin 5 =>
    vectorOfFn fun cell : Fin (partitions.get edge).count => ((programs.get edge) cell).output
  have headsOriginal : ∀ edge cell, (heads.get edge) cell = ((programs.get edge) cell).output := by
    intro edge cell
    dsimp only [heads]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    rfl
  let pieceWords := vectorOfFn fun edge : Fin 5 =>
    List.ofFn fun cell : Fin (partitions.get edge).count => (programs.get edge) cell
  let occurrences := Primitive.wordCells partitions (Endpoint.word arc.quadrant)
  let geometric := RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)
  let output := Coherent.Additive.Sum.sumList
    (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2)
  ofCaches original expressions expressionsOriginal programs rfl heads headsOriginal pieceWords
    (vectorOfFn_apply _) occurrences rfl geometric rfl output (sum_heads programs heads headsOriginal occurrences)

/-- Missing-cell preparation returns its exact original cache tuple and ordered whole folds.

All-input agreement exposes no implementation body: each source-parent
preparation, programme, head and fold is the original retained constructor
value. The proof fields are immaterial to that complete tuple identity.
-/
theorem prepare_original (partitions : DependentVector fun edge : Fin 5 =>
      AxisPartition 0 1 (cuts (pointData (start entry edge)) (pointData (finish edge))))
    (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase) :
    prepare partitions source phase arc =
    (
      let original := sourcePreparations partitions source phase arc
      let expressions := sourceExpressions partitions source phase arc
      let expressionsOriginal := sourceExpressions_get partitions source phase arc
      let programs := sourcePrograms partitions source phase arc original expressions expressionsOriginal
      let heads := DependentVector.ofFn fun edge : Fin 5 =>
        vectorOfFn fun cell : Fin (partitions.get edge).count => ((programs.get edge) cell).output
      have headsOriginal : ∀ edge cell, (heads.get edge) cell = ((programs.get edge) cell).output := by
        intro edge cell
        dsimp only [heads]
        rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
        rfl
      let pieceWords := vectorOfFn fun edge : Fin 5 =>
        List.ofFn fun cell : Fin (partitions.get edge).count => (programs.get edge) cell
      let occurrences := Primitive.wordCells partitions (Endpoint.word arc.quadrant)
      let geometric := RefinementProgram.geometricSum
        (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)
      let output := Coherent.Additive.Sum.sumList
        (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2)
      ofCaches original expressions expressionsOriginal programs rfl heads headsOriginal pieceWords
        (vectorOfFn_apply _) occurrences rfl geometric rfl output (by
        rewrite [RefinementProgram.outputSum_eq_sumList, Map.map_map]
        apply congrArg Coherent.Additive.Sum.sumList
        apply Map.map_congr_left
        intro occurrence _
        exact headsOriginal occurrence.1 occurrence.2)
    ) := by
  rfl

end Cells

/-- Compose the retained reassembly and cell endpoint comparison through their exact original names. -/
private def compose_comparisons {parameter : Rational} {firstWord lastWord : List RefinementProgram}
    (reassembly : RefinementProgram.OutputSumComparison firstWord lastWord)
    (source cells initial terminal period : CoherentNamed)
    (source_original : reassembly.first = source) (cells_original : reassembly.last = cells)
    (factor product : Direction parameter) (crossings : Int)
    (semantic : NamedEquivalent cells.name
      (CoherentNamed.add (Coherent.Additive.subtractName terminal initial)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (crossings : Canonical)) period)).name)
    (carry : crossings = Direction.branchCarry factor product) :
    NamedEquivalent source.name
      (CoherentNamed.add (Coherent.Additive.subtractName terminal initial)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor product : Canonical)) period)).name :=
  let target := Eq.ndrec (motive := fun name => NamedEquivalent reassembly.first.name name)
    reassembly.equivalent (congrArg CoherentNamed.name cells_original)
  let before := Eq.ndrec (motive := fun name => NamedEquivalent name cells.name)
    target (congrArg CoherentNamed.name source_original)
  let corrected := Eq.ndrec (motive := fun name => NamedEquivalent cells.name name) semantic
    (congrArg (fun count : Int => (CoherentNamed.add
      (Coherent.Additive.subtractName terminal initial)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period)).name) carry)
  before.trans corrected

section SourceComposition

variable {parameter : Rational}
  (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
  (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩) (factor : Direction parameter)
  (pointData : VectorData Canonical 5)
  (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
  (curveData : VectorData RationalCurve 5)
  (curves_quarter_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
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
  (originalTurns imageTurns : VectorData (Lifted parameter) 5)
  (original_readback : ∀ edge, originalTurns edge = (originalComparisons.get edge).traversal.turn)
  (image_readback : ∀ edge, imageTurns edge = (imageComparisons.get edge).traversal.turn)
  (product : Direction parameter) (product_original : product = Direction.multiply source.positive factor phase)

include diagonal points_original images_original product_original

/-- Actual endpoint products retain the original factor and product rays and exclude zero before normalization. -/
private theorem endpoint_pairs :
    (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) ≠ 0 ∧
    (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational parameter) ≠ 0 ∧
    factor.value = Direction.normalizedPair ⟨(imagePoints 0).re, (imagePoints 0).im⟩ ∧
    product.value = Direction.normalizedPair ⟨(imagePoints 4).re, (imagePoints 4).im⟩ := by
  have first : pointData 0 = ⟨1, 0⟩ := (points_original 0).trans (points_axis source phase arc 0)
  have last := (points_original 4).trans (points_direction source phase arc)
  have initialPair := Winding.vertex_product form diagonal factor pointData imagePoints images_original 0
  rewrite [first] at initialPair
  have unit : factor.value * (⟨1, 0⟩ : Pair Rational parameter) = factor.value := by
    apply Pair.ext
    · change factor.value.re * 1 - parameter * factor.value.im * 0 = factor.value.re
      ring1
    · change factor.value.re * 0 + factor.value.im * 1 = factor.value.im
      ring1
  have initial : (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) = factor.value :=
    initialPair.trans unit
  have terminal := Winding.vertex_product form diagonal factor pointData imagePoints images_original 4
  rewrite [last] at terminal
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun zero => factor.nonzero (initial.symm.trans zero)
  · exact fun zero => Pair.mul_ne_zero_of_pos_parameter source.positive factor.value phase.value
      factor.nonzero phase.nonzero (terminal.symm.trans zero)
  · rewrite [initial]
    exact (congrArg Direction.value (Direction.ofPair_value factor)).symm
  · rewrite [terminal]
    exact congrArg Direction.value product_original

variable
  (partitions : DependentVector fun edge : Fin 5 =>
    AxisPartition 0 1 (cuts (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge))))
  (matrices restricted : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (partitions.get edge).count)
  (minimum : DependentVector fun edge : Fin 5 => VectorData Rational (partitions.get edge).count)
  (matrices_original : ∀ edge cell, (matrices.get edge) cell = parameterMatrix
    (quadrant (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge))
      (cellAt (partitions.get edge) cell)) (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
  (restricted_original : ∀ edge cell, (restricted.get edge) cell = Parameter.restrict ((matrices.get edge) cell)
    (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
  (minimum_original : ∀ edge cell, (minimum.get edge) cell = Radial.floor
    (quadrant (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge))
      (cellAt (partitions.get edge) cell)) (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge))
        (cellAt (partitions.get edge) cell))
  (physical : DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (partitions.get edge).count =>
    Prepared (imageCurves edge) (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
  (projected : DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (partitions.get edge).count =>
    Prepared (project (imageCurves edge) ((matrices.get edge) cell))
      (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
  (wholePrograms : VectorData RefinementProgram 5)
  (programs : DependentVector fun edge : Fin 5 => VectorData RefinementProgram (partitions.get edge).count)
  (wholeAdmitted : ∀ edge, (wholePrograms edge).Admits ((imageWhole.get edge).turningCoefficient parameter))
  (admitted : ∀ edge cell, ((programs.get edge) cell).Admits
    (((physical.get edge).get cell).turningCoefficient parameter))
  (pieceWords : VectorData (List RefinementProgram) 5)
  (pieceWords_original : ∀ edge, pieceWords edge = List.ofFn (fun cell => (programs.get edge) cell))
  (occurrences : List (Primitive.CellOccurrence partitions))
  (inventory : occurrences = Primitive.wordCells partitions (Endpoint.word arc.quadrant))
  (wholeHeads : VectorData CoherentNamed 5)
  (wholeHeads_original : ∀ edge, wholeHeads edge = (wholePrograms edge).output)
  (heads : DependentVector fun edge : Fin 5 => VectorData CoherentNamed (partitions.get edge).count)
  (heads_original : ∀ edge cell, (heads.get edge) cell = ((programs.get edge) cell).output)
  (sourceFold : CoherentNamed × GeometricApproximation) (cellOutput : CoherentNamed)
  (geometric : GeometricApproximation)
  (source_output : sourceFold.1 = RefinementProgram.outputSum ((Endpoint.word arc.quadrant).map wholePrograms))
  (cell_output : cellOutput = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
  (source_geometric : sourceFold.2 = RefinementProgram.geometricSum ((Endpoint.word arc.quadrant).map wholePrograms))
  (cell_geometric : geometric = RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
  (reassembly : RefinementProgram.OutputSumComparison ((Endpoint.word arc.quadrant).map wholePrograms)
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
  (reassembly_original : reassembly = Prepared.partition_word_compare imageCurves
    (fun edge => cuts (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    partitions (fun edge cell => cellAt (partitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms programs parameter wholeAdmitted admitted pieceWords pieceWords_original
    (Endpoint.word arc.quadrant) occurrences
    (inventory.trans (Primitive.wordCells_eq partitions (Endpoint.word arc.quadrant)))
    wholeHeads wholeHeads_original heads heads_original sourceFold.1 cellOutput sourceFold.2 geometric
    source_output cell_output source_geometric cell_geometric)
  (period : CertifiedProgram.Program periodOperations) (period_original : period = source.periodProgram)
  (initial : Prefix source factor) (terminal : Prefix source product)
  (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
  (firstRaw_original : firstRaw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences initial.quadrant).map (Endpoint.program source initial.program)))
  (lastRaw_original : lastRaw.2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program source terminal.program)))
  (periodGeometric_original : periodFold.2 = RefinementProgram.geometricSum source.word)
  (firstFold_original : firstFold = Endpoint.ofFolds initial.quadrant initial.time firstRaw periodFold)
  (lastFold_original : lastFold = Endpoint.ofFolds terminal.quadrant terminal.time lastRaw periodFold)
  (quarterOutputs : VectorData CoherentNamed 4)
  (quarters_original : ∀ entry, quarterOutputs entry = (source.programs entry).output)
  (firstOutput lastOutput : CoherentNamed)
  (firstOutput_original : firstOutput = initial.program.output)
  (lastOutput_original : lastOutput = terminal.program.output)
  (firstRaw_output : firstRaw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences initial.quadrant).map (Endpoint.program source initial.program)))
  (lastRaw_output : lastRaw.1 = RefinementProgram.outputSum
    ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program source terminal.program)))
  (periodOutput_original : periodFold.1 = RefinementProgram.outputSum source.word)

include reassembly_original matrices_original restricted_original minimum_original curves_original
  curves_quarter_original prefix_original original_readback image_readback firstRaw_original lastRaw_original
  periodGeometric_original firstFold_original lastFold_original quarters_original firstOutput_original
  lastOutput_original firstRaw_output lastRaw_output periodOutput_original period_original

/-- Adopt the same actual cell endpoint comparison while deriving the whole product-source composition.

The supplied comparison is certified to be the original primitive
constructor on these same preparations, heads, whole folds and endpoint
rays. The actual reassembly and comparison are read as runtime operands;
neither original comparison nor any source/scan bank is reconstructed.
The actual independent scans derive the carry in the returned relation.
-/
def source_composition_ofCaches
    (firstNonzero : (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational parameter) ≠ 0)
    (firstOriginal : factor.value = Direction.normalizedPair ⟨(imagePoints 0).re, (imagePoints 0).im⟩)
    (lastOriginal : product.value = Direction.normalizedPair ⟨(imagePoints 4).re, (imagePoints 4).im⟩)
    (semantic : NamedEquivalent cellOutput.name
      (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant) : Canonical)) periodFold.1)).name)
    (_semantic_original : semantic = Primitive.word_output_equivalent_of_prefixes source period period_original
    imagePoints (start arc.quadrant) finish imageCurves curves_original imageWhole imageComparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted (Endpoint.path arc.quadrant) occurrences inventory geometric cell_geometric
    factor product initial terminal firstNonzero lastNonzero firstOriginal lastOriginal
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original (fun occurrence => (heads.get occurrence.1) occurrence.2)
    (fun occurrence => heads_original occurrence.1 occurrence.2) quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original cellOutput cell_output
    firstRaw_output lastRaw_output periodOutput_original) :
    NamedEquivalent sourceFold.1.name
    (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Direction.branchCarry factor product : Canonical)) periodFold.1)).name :=
  let retained := Prepared.partition_word_compare_original imageCurves
    (fun edge => cuts (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    partitions (fun edge cell => cellAt (partitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms programs parameter wholeAdmitted admitted pieceWords pieceWords_original
    (Endpoint.word arc.quadrant) occurrences
    (inventory.trans (Primitive.wordCells_eq partitions (Endpoint.word arc.quadrant)))
    wholeHeads wholeHeads_original heads heads_original sourceFold.1 cellOutput sourceFold.2 geometric
    source_output cell_output source_geometric cell_geometric
  let firstCache : reassembly.first = sourceFold.1 :=
    (congrArg (fun actual : RefinementProgram.OutputSumComparison
      ((Endpoint.word arc.quadrant).map wholePrograms)
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) => actual.first)
      reassembly_original).trans retained.1
  let lastCache : reassembly.last = cellOutput :=
    (congrArg (fun actual : RefinementProgram.OutputSumComparison
      ((Endpoint.word arc.quadrant).map wholePrograms)
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) => actual.last)
      reassembly_original).trans retained.2
  let carry := Winding.crossings_eq_carry source phase arc form diagonal factor pointData points_original
    curveData curves_quarter_original prefix_original whole originalComparisons imagePoints images_original
    imageCurves curves_original imageWhole imageComparisons originalTurns imageTurns original_readback image_readback
    product product_original
  compose_comparisons reassembly sourceFold.1 cellOutput firstFold.1 lastFold.1 periodFold.1
    firstCache lastCache factor product (Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant))
    semantic carry

/-- Actual source reassembly and independent image scans derive the original product endpoint source composition.

Both full folds, all heads, every physical/projected preparation and the
materialized original partition comparison remain supplied caches. Its
provenance identifies the genuine admission-derived original constructor;
it is not a desired source or output balance. Original physical endpoint
products derive the normalized rays, and the retained independent scans
derive the exact carry. No whole fold, program or scanner is regenerated.
-/
def source_composition : NamedEquivalent sourceFold.1.name
    (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Direction.branchCarry factor product : Canonical)) periodFold.1)).name :=
  let retained := Prepared.partition_word_compare_original imageCurves
    (fun edge => cuts (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    partitions (fun edge cell => cellAt (partitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms programs parameter wholeAdmitted admitted pieceWords pieceWords_original
    (Endpoint.word arc.quadrant) occurrences
    (inventory.trans (Primitive.wordCells_eq partitions (Endpoint.word arc.quadrant)))
    wholeHeads wholeHeads_original heads heads_original sourceFold.1 cellOutput sourceFold.2 geometric
    source_output cell_output source_geometric cell_geometric
  let firstCache : reassembly.first = sourceFold.1 :=
    (congrArg (fun actual : RefinementProgram.OutputSumComparison
      ((Endpoint.word arc.quadrant).map wholePrograms)
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) => actual.first)
      reassembly_original).trans retained.1
  let lastCache : reassembly.last = cellOutput :=
    (congrArg (fun actual : RefinementProgram.OutputSumComparison
      ((Endpoint.word arc.quadrant).map wholePrograms)
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) => actual.last)
      reassembly_original).trans retained.2
  let endpoints := endpoint_pairs source phase arc form diagonal factor pointData points_original
    imagePoints images_original product product_original
  let semantic := Primitive.word_output_equivalent_of_prefixes source period period_original
    imagePoints (start arc.quadrant) finish imageCurves curves_original imageWhole imageComparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted (Endpoint.path arc.quadrant) occurrences inventory geometric cell_geometric
    factor product initial terminal endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original (fun occurrence => (heads.get occurrence.1) occurrence.2)
    (fun occurrence => heads_original occurrence.1 occurrence.2) quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original cellOutput cell_output
    firstRaw_output lastRaw_output periodOutput_original
  let carry := Winding.crossings_eq_carry source phase arc form diagonal factor pointData points_original
    curveData curves_quarter_original prefix_original whole originalComparisons imagePoints images_original
    imageCurves curves_original imageWhole imageComparisons originalTurns imageTurns original_readback image_readback
    product product_original
  compose_comparisons reassembly sourceFold.1 cellOutput firstFold.1 lastFold.1 periodFold.1
    firstCache lastCache factor product (Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant))
    semantic carry

/-- The complete supplied comparison cache yields the same original computing composition data.

The actual intermediate comparison has literal original-constructor
provenance. Eliminating that equality retains the same reassembly,
primitive comparison and operational transitivity branch; both complete
comparison values agree, not only their endpoint readings.
-/
theorem source_composition_ofCaches_eq
    (firstNonzero : (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational parameter) ≠ 0)
    (firstOriginal : factor.value = Direction.normalizedPair ⟨(imagePoints 0).re, (imagePoints 0).im⟩)
    (lastOriginal : product.value = Direction.normalizedPair ⟨(imagePoints 4).re, (imagePoints 4).im⟩)
    (semantic : NamedEquivalent cellOutput.name
      (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant) : Canonical)) periodFold.1)).name)
    (_semantic_original : semantic = Primitive.word_output_equivalent_of_prefixes source period period_original
    imagePoints (start arc.quadrant) finish imageCurves curves_original imageWhole imageComparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted (Endpoint.path arc.quadrant) occurrences inventory geometric cell_geometric
    factor product initial terminal firstNonzero lastNonzero firstOriginal lastOriginal
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original (fun occurrence => (heads.get occurrence.1) occurrence.2)
    (fun occurrence => heads_original occurrence.1 occurrence.2) quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original cellOutput cell_output
    firstRaw_output lastRaw_output periodOutput_original) :
    source_composition_ofCaches
    (parameter := parameter) (source := source)
    (phase := phase) (arc := arc)
    (form := form) (diagonal := diagonal)
    (factor := factor) (pointData := pointData)
    (points_original := points_original) (curveData := curveData)
    (curves_quarter_original := curves_quarter_original) (prefix_original := prefix_original)
    (whole := whole) (originalComparisons := originalComparisons)
    (imagePoints := imagePoints) (images_original := images_original)
    (imageCurves := imageCurves) (curves_original := curves_original)
    (imageWhole := imageWhole) (imageComparisons := imageComparisons)
    (originalTurns := originalTurns) (imageTurns := imageTurns)
    (original_readback := original_readback) (image_readback := image_readback)
    (product := product) (product_original := product_original)
    (partitions := partitions) (matrices := matrices)
    (restricted := restricted) (minimum := minimum)
    (matrices_original := matrices_original) (restricted_original := restricted_original)
    (minimum_original := minimum_original) (physical := physical)
    (projected := projected) (wholePrograms := wholePrograms)
    (programs := programs) (wholeAdmitted := wholeAdmitted)
    (admitted := admitted) (pieceWords := pieceWords)
    (pieceWords_original := pieceWords_original) (occurrences := occurrences)
    (inventory := inventory) (wholeHeads := wholeHeads)
    (wholeHeads_original := wholeHeads_original) (heads := heads)
    (heads_original := heads_original) (sourceFold := sourceFold)
    (cellOutput := cellOutput) (geometric := geometric)
    (source_output := source_output) (cell_output := cell_output)
    (source_geometric := source_geometric) (cell_geometric := cell_geometric)
    (reassembly := reassembly) (reassembly_original := reassembly_original)
    (period := period) (period_original := period_original)
    (initial := initial) (terminal := terminal)
    (firstRaw := firstRaw) (lastRaw := lastRaw)
    (periodFold := periodFold) (firstFold := firstFold)
    (lastFold := lastFold) (firstRaw_original := firstRaw_original)
    (lastRaw_original := lastRaw_original) (periodGeometric_original := periodGeometric_original)
    (firstFold_original := firstFold_original) (lastFold_original := lastFold_original)
    (quarterOutputs := quarterOutputs) (quarters_original := quarters_original)
    (firstOutput := firstOutput) (lastOutput := lastOutput)
    (firstOutput_original := firstOutput_original) (lastOutput_original := lastOutput_original)
    (firstRaw_output := firstRaw_output) (lastRaw_output := lastRaw_output)
    (periodOutput_original := periodOutput_original)
      firstNonzero lastNonzero firstOriginal lastOriginal semantic _semantic_original =
    source_composition
    (parameter := parameter) (source := source)
    (phase := phase) (arc := arc)
    (form := form) (diagonal := diagonal)
    (factor := factor) (pointData := pointData)
    (points_original := points_original) (curveData := curveData)
    (curves_quarter_original := curves_quarter_original) (prefix_original := prefix_original)
    (whole := whole) (originalComparisons := originalComparisons)
    (imagePoints := imagePoints) (images_original := images_original)
    (imageCurves := imageCurves) (curves_original := curves_original)
    (imageWhole := imageWhole) (imageComparisons := imageComparisons)
    (originalTurns := originalTurns) (imageTurns := imageTurns)
    (original_readback := original_readback) (image_readback := image_readback)
    (product := product) (product_original := product_original)
    (partitions := partitions) (matrices := matrices)
    (restricted := restricted) (minimum := minimum)
    (matrices_original := matrices_original) (restricted_original := restricted_original)
    (minimum_original := minimum_original) (physical := physical)
    (projected := projected) (wholePrograms := wholePrograms)
    (programs := programs) (wholeAdmitted := wholeAdmitted)
    (admitted := admitted) (pieceWords := pieceWords)
    (pieceWords_original := pieceWords_original) (occurrences := occurrences)
    (inventory := inventory) (wholeHeads := wholeHeads)
    (wholeHeads_original := wholeHeads_original) (heads := heads)
    (heads_original := heads_original) (sourceFold := sourceFold)
    (cellOutput := cellOutput) (geometric := geometric)
    (source_output := source_output) (cell_output := cell_output)
    (source_geometric := source_geometric) (cell_geometric := cell_geometric)
    (reassembly := reassembly) (reassembly_original := reassembly_original)
    (period := period) (period_original := period_original)
    (initial := initial) (terminal := terminal)
    (firstRaw := firstRaw) (lastRaw := lastRaw)
    (periodFold := periodFold) (firstFold := firstFold)
    (lastFold := lastFold) (firstRaw_original := firstRaw_original)
    (lastRaw_original := lastRaw_original) (periodGeometric_original := periodGeometric_original)
    (firstFold_original := firstFold_original) (lastFold_original := lastFold_original)
    (quarterOutputs := quarterOutputs) (quarters_original := quarters_original)
    (firstOutput := firstOutput) (lastOutput := lastOutput)
    (firstOutput_original := firstOutput_original) (lastOutput_original := lastOutput_original)
    (firstRaw_output := firstRaw_output) (lastRaw_output := lastRaw_output)
    (periodOutput_original := periodOutput_original) := by
  cases _semantic_original
  rfl

/-- Adopt genuine saved endpoint observations in the original product source comparison.

The supplied primitive controller has its exact original factory equation.
Its actual reassembly and every programme, head and whole fold remain
retained inputs. Complete observation identities transport only the same
source and endpoint names; no desired reading or carry is assumed.
-/
def source_composition_ofObservations
    (observed : Endpoint.Observation source periodFold phase)
    (_localPrefix : observed.initial = arc) (localRaw : observed.raw = sourceFold)
    (first : Endpoint.Observation source periodFold factor)
    (firstSaved : first.fold = firstFold)
    (last : Endpoint.Observation source periodFold product)
    (lastSaved : last.fold = lastFold)
    (firstNonzero : (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational parameter) ≠ 0)
    (firstOriginal : factor.value = Direction.normalizedPair ⟨(imagePoints 0).re, (imagePoints 0).im⟩)
    (lastOriginal : product.value = Direction.normalizedPair ⟨(imagePoints 4).re, (imagePoints 4).im⟩)
    (semantic : NamedEquivalent cellOutput.name
      (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant) : Canonical)) periodFold.1)).name)
    (_semantic_original : semantic = Primitive.word_output_equivalent_of_prefixes source period period_original
    imagePoints (start arc.quadrant) finish imageCurves curves_original imageWhole imageComparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted (Endpoint.path arc.quadrant) occurrences inventory geometric cell_geometric
    factor product initial terminal firstNonzero lastNonzero firstOriginal lastOriginal
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original (fun occurrence => (heads.get occurrence.1) occurrence.2)
    (fun occurrence => heads_original occurrence.1 occurrence.2) quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original cellOutput cell_output
    firstRaw_output lastRaw_output periodOutput_original) :
    Endpoint.Reading observed.fold.1 first.fold.1 last.fold.1 periodFold.1
      (Direction.branchCarry factor product) := by
  let retained := source_composition_ofCaches
      (parameter := parameter) (source := source)
      (phase := phase) (arc := arc)
      (form := form) (diagonal := diagonal)
      (factor := factor) (pointData := pointData)
      (points_original := points_original) (curveData := curveData)
      (curves_quarter_original := curves_quarter_original) (prefix_original := prefix_original)
      (whole := whole) (originalComparisons := originalComparisons)
      (imagePoints := imagePoints) (images_original := images_original)
      (imageCurves := imageCurves) (curves_original := curves_original)
      (imageWhole := imageWhole) (imageComparisons := imageComparisons)
      (originalTurns := originalTurns) (imageTurns := imageTurns)
      (original_readback := original_readback) (image_readback := image_readback)
      (product := product) (product_original := product_original)
      (partitions := partitions) (matrices := matrices)
      (restricted := restricted) (minimum := minimum)
      (matrices_original := matrices_original) (restricted_original := restricted_original)
      (minimum_original := minimum_original) (physical := physical)
      (projected := projected) (wholePrograms := wholePrograms)
      (programs := programs) (wholeAdmitted := wholeAdmitted)
      (admitted := admitted) (pieceWords := pieceWords)
      (pieceWords_original := pieceWords_original) (occurrences := occurrences)
      (inventory := inventory) (wholeHeads := wholeHeads)
      (wholeHeads_original := wholeHeads_original) (heads := heads)
      (heads_original := heads_original) (sourceFold := sourceFold)
      (cellOutput := cellOutput) (geometric := geometric)
      (source_output := source_output) (cell_output := cell_output)
      (source_geometric := source_geometric) (cell_geometric := cell_geometric)
      (reassembly := reassembly) (reassembly_original := reassembly_original)
      (period := period) (period_original := period_original)
      (initial := initial) (terminal := terminal)
      (firstRaw := firstRaw) (lastRaw := lastRaw)
      (periodFold := periodFold) (firstFold := firstFold)
      (lastFold := lastFold) (firstRaw_original := firstRaw_original)
      (lastRaw_original := lastRaw_original) (periodGeometric_original := periodGeometric_original)
      (firstFold_original := firstFold_original) (lastFold_original := lastFold_original)
      (quarterOutputs := quarterOutputs) (quarters_original := quarters_original)
      (firstOutput := firstOutput) (lastOutput := lastOutput)
      (firstOutput_original := firstOutput_original) (lastOutput_original := lastOutput_original)
      (firstRaw_output := firstRaw_output) (lastRaw_output := lastRaw_output)
      (periodOutput_original := periodOutput_original)
        firstNonzero lastNonzero firstOriginal lastOriginal semantic _semantic_original
  have raw : observed.fold = sourceFold :=
    (observed.fold_eq.trans
      (Endpoint.ofFolds_prefix source phase observed.initial observed.raw periodFold)).trans localRaw
  let before := Eq.ndrec
    (motive := fun name => NamedEquivalent name
      (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor product : Canonical)) periodFold.1)).name)
    retained (congrArg (fun value : CoherentNamed × GeometricApproximation => value.1.name) raw.symm)
  exact Eq.ndrec
    (motive := fun name => NamedEquivalent observed.fold.1.name name) before
    (congrArg₂ (fun first last : CoherentNamed × GeometricApproximation =>
      (CoherentNamed.add (Coherent.Additive.subtractName last.1 first.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor product : Canonical)) periodFold.1)).name) firstSaved.symm lastSaved.symm)

/-- The saved-observation constructor is the same complete original comparison branch under exact name transport.

This all-input equality retains the completed primitive and reassembly
controllers. Only scalar endpoint-name transports wrap the original data;
no source, head, geometric view or comparison factory is repeated.
-/
theorem source_composition_ofObservations_original
    (observed : Endpoint.Observation source periodFold phase)
    (_localPrefix : observed.initial = arc) (localRaw : observed.raw = sourceFold)
    (first : Endpoint.Observation source periodFold factor)
    (firstSaved : first.fold = firstFold)
    (last : Endpoint.Observation source periodFold product)
    (lastSaved : last.fold = lastFold)
    (firstNonzero : (⟨(imagePoints 0).re, (imagePoints 0).im⟩ : Pair Rational parameter) ≠ 0)
    (lastNonzero : (⟨(imagePoints 4).re, (imagePoints 4).im⟩ : Pair Rational parameter) ≠ 0)
    (firstOriginal : factor.value = Direction.normalizedPair ⟨(imagePoints 0).re, (imagePoints 0).im⟩)
    (lastOriginal : product.value = Direction.normalizedPair ⟨(imagePoints 4).re, (imagePoints 4).im⟩)
    (semantic : NamedEquivalent cellOutput.name
      (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings imageComparisons (Endpoint.word arc.quadrant) : Canonical)) periodFold.1)).name)
    (_semantic_original : semantic = Primitive.word_output_equivalent_of_prefixes source period period_original
    imagePoints (start arc.quadrant) finish imageCurves curves_original imageWhole imageComparisons
    partitions matrices restricted minimum matrices_original restricted_original minimum_original
    physical projected programs admitted (Endpoint.path arc.quadrant) occurrences inventory geometric cell_geometric
    factor product initial terminal firstNonzero lastNonzero firstOriginal lastOriginal
    firstRaw lastRaw periodFold firstFold lastFold firstRaw_original lastRaw_original periodGeometric_original
    firstFold_original lastFold_original (fun occurrence => (heads.get occurrence.1) occurrence.2)
    (fun occurrence => heads_original occurrence.1 occurrence.2) quarterOutputs quarters_original
    firstOutput lastOutput firstOutput_original lastOutput_original cellOutput cell_output
    firstRaw_output lastRaw_output periodOutput_original) :
    source_composition_ofObservations
      (parameter := parameter) (source := source)
      (phase := phase) (arc := arc)
      (form := form) (diagonal := diagonal)
      (factor := factor) (pointData := pointData)
      (points_original := points_original) (curveData := curveData)
      (curves_quarter_original := curves_quarter_original) (prefix_original := prefix_original)
      (whole := whole) (originalComparisons := originalComparisons)
      (imagePoints := imagePoints) (images_original := images_original)
      (imageCurves := imageCurves) (curves_original := curves_original)
      (imageWhole := imageWhole) (imageComparisons := imageComparisons)
      (originalTurns := originalTurns) (imageTurns := imageTurns)
      (original_readback := original_readback) (image_readback := image_readback)
      (product := product) (product_original := product_original)
      (partitions := partitions) (matrices := matrices)
      (restricted := restricted) (minimum := minimum)
      (matrices_original := matrices_original) (restricted_original := restricted_original)
      (minimum_original := minimum_original) (physical := physical)
      (projected := projected) (wholePrograms := wholePrograms)
      (programs := programs) (wholeAdmitted := wholeAdmitted)
      (admitted := admitted) (pieceWords := pieceWords)
      (pieceWords_original := pieceWords_original) (occurrences := occurrences)
      (inventory := inventory) (wholeHeads := wholeHeads)
      (wholeHeads_original := wholeHeads_original) (heads := heads)
      (heads_original := heads_original) (sourceFold := sourceFold)
      (cellOutput := cellOutput) (geometric := geometric)
      (source_output := source_output) (cell_output := cell_output)
      (source_geometric := source_geometric) (cell_geometric := cell_geometric)
      (reassembly := reassembly) (reassembly_original := reassembly_original)
      (period := period) (period_original := period_original)
      (initial := initial) (terminal := terminal)
      (firstRaw := firstRaw) (lastRaw := lastRaw)
      (periodFold := periodFold) (firstFold := firstFold)
      (lastFold := lastFold) (firstRaw_original := firstRaw_original)
      (lastRaw_original := lastRaw_original) (periodGeometric_original := periodGeometric_original)
      (firstFold_original := firstFold_original) (lastFold_original := lastFold_original)
      (quarterOutputs := quarterOutputs) (quarters_original := quarters_original)
      (firstOutput := firstOutput) (lastOutput := lastOutput)
      (firstOutput_original := firstOutput_original) (lastOutput_original := lastOutput_original)
      (firstRaw_output := firstRaw_output) (lastRaw_output := lastRaw_output)
      (periodOutput_original := periodOutput_original)
        observed _localPrefix localRaw first firstSaved last lastSaved
        firstNonzero lastNonzero firstOriginal lastOriginal semantic _semantic_original = (by
  let retained := source_composition_ofCaches
      (parameter := parameter) (source := source)
      (phase := phase) (arc := arc)
      (form := form) (diagonal := diagonal)
      (factor := factor) (pointData := pointData)
      (points_original := points_original) (curveData := curveData)
      (curves_quarter_original := curves_quarter_original) (prefix_original := prefix_original)
      (whole := whole) (originalComparisons := originalComparisons)
      (imagePoints := imagePoints) (images_original := images_original)
      (imageCurves := imageCurves) (curves_original := curves_original)
      (imageWhole := imageWhole) (imageComparisons := imageComparisons)
      (originalTurns := originalTurns) (imageTurns := imageTurns)
      (original_readback := original_readback) (image_readback := image_readback)
      (product := product) (product_original := product_original)
      (partitions := partitions) (matrices := matrices)
      (restricted := restricted) (minimum := minimum)
      (matrices_original := matrices_original) (restricted_original := restricted_original)
      (minimum_original := minimum_original) (physical := physical)
      (projected := projected) (wholePrograms := wholePrograms)
      (programs := programs) (wholeAdmitted := wholeAdmitted)
      (admitted := admitted) (pieceWords := pieceWords)
      (pieceWords_original := pieceWords_original) (occurrences := occurrences)
      (inventory := inventory) (wholeHeads := wholeHeads)
      (wholeHeads_original := wholeHeads_original) (heads := heads)
      (heads_original := heads_original) (sourceFold := sourceFold)
      (cellOutput := cellOutput) (geometric := geometric)
      (source_output := source_output) (cell_output := cell_output)
      (source_geometric := source_geometric) (cell_geometric := cell_geometric)
      (reassembly := reassembly) (reassembly_original := reassembly_original)
      (period := period) (period_original := period_original)
      (initial := initial) (terminal := terminal)
      (firstRaw := firstRaw) (lastRaw := lastRaw)
      (periodFold := periodFold) (firstFold := firstFold)
      (lastFold := lastFold) (firstRaw_original := firstRaw_original)
      (lastRaw_original := lastRaw_original) (periodGeometric_original := periodGeometric_original)
      (firstFold_original := firstFold_original) (lastFold_original := lastFold_original)
      (quarterOutputs := quarterOutputs) (quarters_original := quarters_original)
      (firstOutput := firstOutput) (lastOutput := lastOutput)
      (firstOutput_original := firstOutput_original) (lastOutput_original := lastOutput_original)
      (firstRaw_output := firstRaw_output) (lastRaw_output := lastRaw_output)
      (periodOutput_original := periodOutput_original)
        firstNonzero lastNonzero firstOriginal lastOriginal semantic _semantic_original
  have raw : observed.fold = sourceFold :=
    (observed.fold_eq.trans
      (Endpoint.ofFolds_prefix source phase observed.initial observed.raw periodFold)).trans localRaw
  let before := Eq.ndrec
    (motive := fun name => NamedEquivalent name
      (CoherentNamed.add (Coherent.Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor product : Canonical)) periodFold.1)).name)
    retained (congrArg (fun value : CoherentNamed × GeometricApproximation => value.1.name) raw.symm)
  exact Eq.ndrec
    (motive := fun name => NamedEquivalent observed.fold.1.name name) before
    (congrArg₂ (fun first last : CoherentNamed × GeometricApproximation =>
      (CoherentNamed.add (Coherent.Additive.subtractName last.1 first.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor product : Canonical)) periodFold.1)).name) firstSaved.symm lastSaved.symm)
    ) := by
  rfl

end SourceComposition

/-- Construct the missing product-image source comparison from three retained endpoint observations.

Original phase geometry, scans, programmes, quarter heads and period folds
remain supplied. Only the genuine constant-image points, curves, scans,
axis partitions and bounded source-cell caches are materialized. Original
affine product laws derive their admissions; the same saved local and
endpoint observations enter the original primitive/reassembly controller.
-/
def prepareComposition {parameter : Rational}
    (source : Source parameter) (phase factor product : Direction parameter)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation source periodFold phase)
    (first : Endpoint.Observation source periodFold factor)
    (last : Endpoint.Observation source periodFold product)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (productOriginal : product = Direction.multiply source.positive factor phase)
    (pointData : VectorData Canonical 5)
    (pointsOriginal : ∀ vertex, pointData vertex = Endpoint.points source phase observed.initial vertex)
    (curveData : VectorData RationalCurve 5)
    (quartersOriginal : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefixOriginal : curveData 4 =
      segment (pointData (edgeIndex (some observed.initial.quadrant))) (pointData 4))
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (originalComparisons : DependentVector fun edge => Path.Winding.Comparison (whole.get edge).edge parameter)
    (originalTurns : VectorData (Lifted parameter) 5)
    (originalReadback : ∀ edge, originalTurns edge = (originalComparisons.get edge).traversal.turn)
    (originalAdmitted : ∀ edge, (Endpoint.programs source phase observed.initial edge).Admits
      ((whole.get edge).turningCoefficient parameter))
    (quarterOutputs : VectorData CoherentNamed 4)
    (quartersOriginalOutput : ∀ entry, quarterOutputs entry = (source.programs entry).output)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = source.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum source.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum source.word) :
    Endpoint.Reading observed.fold.1 first.fold.1 last.fold.1 periodFold.1
      (Direction.branchCarry factor product) := by
  let arc := observed.initial
  let imagePoints := points form factor pointData
  let imagesOriginal := points_original form factor pointData
  let imageCurves := curves arc.quadrant imagePoints
  let curvesOriginal := curves_endpoints arc.quadrant imagePoints
  let imageWhole := preparations imageCurves
  let imageComparisons := comparisons source phase arc form diagonal factor pointData pointsOriginal
    imagePoints imagesOriginal imageCurves curvesOriginal imageWhole
  let imageTurns := Primitive.turnValues imageComparisons
  let actualPartitions := partitions arc.quadrant imagePoints
  let maps := matrices actualPartitions
  let restricted := restrictedMatrices actualPartitions maps
  let minimum := floors actualPartitions
  let physical := physicalPreparations actualPartitions imageCurves imageWhole
  let sourcePhysical := physicalPreparations actualPartitions curveData whole
  let projected := projectedPreparations actualPartitions imageCurves maps
  let cells := Cells.prepare actualPartitions source phase arc
  let wholePrograms := Endpoint.programs source phase arc
  have admitted (edge : Fin 5) (cell : Fin (actualPartitions.get edge).count) :
      ((cells.programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient parameter) :=
    cells.image_admitted form diagonal factor pointData pointsOriginal curveData quartersOriginal prefixOriginal
      imagesOriginal imageCurves curvesOriginal edge cell
      ((sourcePhysical.get edge).get cell) ((physical.get edge).get cell)
  have wholeAdmitted (edge : Fin 5) : (wholePrograms edge).Admits
      ((imageWhole.get edge).turningCoefficient parameter) :=
    Product.admitted source phase arc form diagonal factor pointData pointsOriginal curveData quartersOriginal
      prefixOriginal imagePoints imagesOriginal imageCurves curvesOriginal edge (whole.get edge)
      (imageWhole.get edge) (wholePrograms edge) (originalAdmitted edge)
  let wholeHeads := vectorOfFn fun edge : Fin 5 =>
    match Endpoint.edgeOccurrence edge with
    | some entry => quarterOutputs entry
    | none => observed.head
  have wholeHeadsOriginal (edge : Fin 5) : wholeHeads edge = (wholePrograms edge).output := by
    have head := vectorOfFn_apply (fun edge : Fin 5 =>
      match Endpoint.edgeOccurrence edge with
      | some entry => quarterOutputs entry
      | none => observed.head) edge
    have saved := Endpoint.programs_original source phase arc edge
    cases occurrence : Endpoint.edgeOccurrence edge with
    | some entry =>
        rewrite [occurrence] at head saved
        exact head.trans ((quartersOriginalOutput entry).trans (congrArg RefinementProgram.output saved).symm)
    | none =>
        rewrite [occurrence] at head saved
        exact head.trans (observed.head_eq.trans (congrArg RefinementProgram.output saved).symm)
  have sourceOutput : observed.raw.1 =
      RefinementProgram.outputSum ((Endpoint.word arc.quadrant).map wholePrograms) :=
    observed.raw_output.trans (congrArg RefinementProgram.outputSum (Endpoint.word_programs source phase arc).symm)
  have sourceGeometric : observed.raw.2 =
      RefinementProgram.geometricSum ((Endpoint.word arc.quadrant).map wholePrograms) :=
    observed.raw_geometric.trans
      (congrArg RefinementProgram.geometricSum (Endpoint.word_programs source phase arc).symm)
  let reassembly := Prepared.partition_word_compare imageCurves
    (fun edge => cuts (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    actualPartitions (fun edge cell => cellAt (actualPartitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms cells.programs parameter wholeAdmitted admitted
    cells.pieceWords cells.pieceWords_original (Endpoint.word arc.quadrant) cells.occurrences
    (cells.occurrences_original.trans (Primitive.wordCells_eq actualPartitions (Endpoint.word arc.quadrant)))
    wholeHeads wholeHeadsOriginal cells.heads cells.heads_original observed.raw.1 cells.output
    observed.raw.2 cells.geometric sourceOutput cells.output_original sourceGeometric cells.geometric_original
  let endpoints := endpoint_pairs source phase arc form diagonal factor pointData pointsOriginal
    imagePoints imagesOriginal product productOriginal
  let semantic := Primitive.word_output_equivalent_of_prefixes source period periodOriginal
    imagePoints (start arc.quadrant) finish imageCurves curvesOriginal imageWhole imageComparisons
    actualPartitions maps restricted minimum (matrices_get actualPartitions)
    (restrictedMatrices_get actualPartitions maps) (floors_get actualPartitions) physical projected
    cells.programs admitted (Endpoint.path arc.quadrant) cells.occurrences cells.occurrences_original
    cells.geometric cells.geometric_original factor product first.initial last.initial
    endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2
    first.raw last.raw periodFold first.fold last.fold first.raw_geometric last.raw_geometric periodGeometric
    first.fold_eq last.fold_eq (fun occurrence => (cells.heads.get occurrence.1) occurrence.2)
    (fun occurrence => cells.heads_original occurrence.1 occurrence.2) quarterOutputs quartersOriginalOutput
    first.head last.head first.head_eq last.head_eq cells.output cells.output_original
    first.raw_output last.raw_output periodOutput
  exact source_composition_ofObservations
    (source := source) (phase := phase) (arc := arc) (form := form) (diagonal := diagonal)
    (factor := factor) (pointData := pointData) (points_original := pointsOriginal)
    (curveData := curveData) (curves_quarter_original := quartersOriginal) (prefix_original := prefixOriginal)
    (whole := whole) (originalComparisons := originalComparisons) (imagePoints := imagePoints)
    (images_original := imagesOriginal) (imageCurves := imageCurves) (curves_original := curvesOriginal)
    (imageWhole := imageWhole) (imageComparisons := imageComparisons)
    (originalTurns := originalTurns) (imageTurns := imageTurns) (original_readback := originalReadback)
    (image_readback := Primitive.turnValues_get imageComparisons) (product := product)
    (product_original := productOriginal) (partitions := actualPartitions) (matrices := maps)
    (restricted := restricted) (minimum := minimum) (matrices_original := matrices_get actualPartitions)
    (restricted_original := restrictedMatrices_get actualPartitions maps)
    (minimum_original := floors_get actualPartitions) (physical := physical) (projected := projected)
    (wholePrograms := wholePrograms) (programs := cells.programs) (wholeAdmitted := wholeAdmitted)
    (admitted := admitted) (pieceWords := cells.pieceWords) (pieceWords_original := cells.pieceWords_original)
    (occurrences := cells.occurrences) (inventory := cells.occurrences_original)
    (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeadsOriginal)
    (heads := cells.heads) (heads_original := cells.heads_original) (sourceFold := observed.raw)
    (cellOutput := cells.output) (geometric := cells.geometric) (source_output := sourceOutput)
    (cell_output := cells.output_original) (source_geometric := sourceGeometric)
    (cell_geometric := cells.geometric_original) (reassembly := reassembly) (reassembly_original := rfl)
    (period := period) (period_original := periodOriginal) (initial := first.initial) (terminal := last.initial)
    (firstRaw := first.raw) (lastRaw := last.raw) (periodFold := periodFold)
    (firstFold := first.fold) (lastFold := last.fold) (firstRaw_original := first.raw_geometric)
    (lastRaw_original := last.raw_geometric) (periodGeometric_original := periodGeometric)
    (firstFold_original := first.fold_eq) (lastFold_original := last.fold_eq)
    (quarterOutputs := quarterOutputs) (quarters_original := quartersOriginalOutput)
    (firstOutput := first.head) (lastOutput := last.head) (firstOutput_original := first.head_eq)
    (lastOutput_original := last.head_eq) (firstRaw_output := first.raw_output)
    (lastRaw_output := last.raw_output) (periodOutput_original := periodOutput)
    observed rfl rfl first rfl last rfl endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2 semantic rfl

/-- The product producer returns its original admission-derived composition under one exact source-name transport.

The complete missing image and source-cell branch is unchanged. The
retained normalized local fold differs only by its original prefix
readback; the operational controller is the original raw composition.
-/
theorem prepareComposition_original {parameter : Rational}
    (source : Source parameter) (phase factor product : Direction parameter)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation source periodFold phase)
    (first : Endpoint.Observation source periodFold factor)
    (last : Endpoint.Observation source periodFold product)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (productOriginal : product = Direction.multiply source.positive factor phase)
    (pointData : VectorData Canonical 5)
    (pointsOriginal : ∀ vertex, pointData vertex = Endpoint.points source phase observed.initial vertex)
    (curveData : VectorData RationalCurve 5)
    (quartersOriginal : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
    (prefixOriginal : curveData 4 =
      segment (pointData (edgeIndex (some observed.initial.quadrant))) (pointData 4))
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (originalComparisons : DependentVector fun edge => Path.Winding.Comparison (whole.get edge).edge parameter)
    (originalTurns : VectorData (Lifted parameter) 5)
    (originalReadback : ∀ edge, originalTurns edge = (originalComparisons.get edge).traversal.turn)
    (originalAdmitted : ∀ edge, (Endpoint.programs source phase observed.initial edge).Admits
      ((whole.get edge).turningCoefficient parameter))
    (quarterOutputs : VectorData CoherentNamed 4)
    (quartersOriginalOutput : ∀ entry, quarterOutputs entry = (source.programs entry).output)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = source.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum source.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum source.word) :
    prepareComposition source phase factor product periodFold observed first last form diagonal productOriginal
      pointData pointsOriginal curveData quartersOriginal prefixOriginal whole originalComparisons originalTurns
      originalReadback originalAdmitted quarterOutputs quartersOriginalOutput period periodOriginal
      periodOutput periodGeometric = (by
  let arc := observed.initial
  let imagePoints := points form factor pointData
  let imagesOriginal := points_original form factor pointData
  let imageCurves := curves arc.quadrant imagePoints
  let curvesOriginal := curves_endpoints arc.quadrant imagePoints
  let imageWhole := preparations imageCurves
  let imageComparisons := comparisons source phase arc form diagonal factor pointData pointsOriginal
    imagePoints imagesOriginal imageCurves curvesOriginal imageWhole
  let imageTurns := Primitive.turnValues imageComparisons
  let actualPartitions := partitions arc.quadrant imagePoints
  let maps := matrices actualPartitions
  let restricted := restrictedMatrices actualPartitions maps
  let minimum := floors actualPartitions
  let physical := physicalPreparations actualPartitions imageCurves imageWhole
  let sourcePhysical := physicalPreparations actualPartitions curveData whole
  let projected := projectedPreparations actualPartitions imageCurves maps
  let cells := Cells.prepare actualPartitions source phase arc
  let wholePrograms := Endpoint.programs source phase arc
  have admitted (edge : Fin 5) (cell : Fin (actualPartitions.get edge).count) :
      ((cells.programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient parameter) :=
    cells.image_admitted form diagonal factor pointData pointsOriginal curveData quartersOriginal prefixOriginal
      imagesOriginal imageCurves curvesOriginal edge cell
      ((sourcePhysical.get edge).get cell) ((physical.get edge).get cell)
  have wholeAdmitted (edge : Fin 5) : (wholePrograms edge).Admits
      ((imageWhole.get edge).turningCoefficient parameter) :=
    Product.admitted source phase arc form diagonal factor pointData pointsOriginal curveData quartersOriginal
      prefixOriginal imagePoints imagesOriginal imageCurves curvesOriginal edge (whole.get edge)
      (imageWhole.get edge) (wholePrograms edge) (originalAdmitted edge)
  let wholeHeads := vectorOfFn fun edge : Fin 5 =>
    match Endpoint.edgeOccurrence edge with
    | some entry => quarterOutputs entry
    | none => observed.head
  have wholeHeadsOriginal (edge : Fin 5) : wholeHeads edge = (wholePrograms edge).output := by
    have head := vectorOfFn_apply (fun edge : Fin 5 =>
      match Endpoint.edgeOccurrence edge with
      | some entry => quarterOutputs entry
      | none => observed.head) edge
    have saved := Endpoint.programs_original source phase arc edge
    cases occurrence : Endpoint.edgeOccurrence edge with
    | some entry =>
        rewrite [occurrence] at head saved
        exact head.trans ((quartersOriginalOutput entry).trans (congrArg RefinementProgram.output saved).symm)
    | none =>
        rewrite [occurrence] at head saved
        exact head.trans (observed.head_eq.trans (congrArg RefinementProgram.output saved).symm)
  have sourceOutput : observed.raw.1 =
      RefinementProgram.outputSum ((Endpoint.word arc.quadrant).map wholePrograms) :=
    observed.raw_output.trans (congrArg RefinementProgram.outputSum (Endpoint.word_programs source phase arc).symm)
  have sourceGeometric : observed.raw.2 =
      RefinementProgram.geometricSum ((Endpoint.word arc.quadrant).map wholePrograms) :=
    observed.raw_geometric.trans
      (congrArg RefinementProgram.geometricSum (Endpoint.word_programs source phase arc).symm)
  let reassembly := Prepared.partition_word_compare imageCurves
    (fun edge => cuts (imagePoints (start arc.quadrant edge)) (imagePoints (finish edge)))
    actualPartitions (fun edge cell => cellAt (actualPartitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms cells.programs parameter wholeAdmitted admitted
    cells.pieceWords cells.pieceWords_original (Endpoint.word arc.quadrant) cells.occurrences
    (cells.occurrences_original.trans (Primitive.wordCells_eq actualPartitions (Endpoint.word arc.quadrant)))
    wholeHeads wholeHeadsOriginal cells.heads cells.heads_original observed.raw.1 cells.output
    observed.raw.2 cells.geometric sourceOutput cells.output_original sourceGeometric cells.geometric_original
  let raw := source_composition
    (source := source) (phase := phase) (arc := arc) (form := form) (diagonal := diagonal)
    (factor := factor) (pointData := pointData) (points_original := pointsOriginal)
    (curveData := curveData) (curves_quarter_original := quartersOriginal) (prefix_original := prefixOriginal)
    (whole := whole) (originalComparisons := originalComparisons) (imagePoints := imagePoints)
    (images_original := imagesOriginal) (imageCurves := imageCurves) (curves_original := curvesOriginal)
    (imageWhole := imageWhole) (imageComparisons := imageComparisons)
    (originalTurns := originalTurns) (imageTurns := imageTurns) (original_readback := originalReadback)
    (image_readback := Primitive.turnValues_get imageComparisons) (product := product)
    (product_original := productOriginal) (partitions := actualPartitions) (matrices := maps)
    (restricted := restricted) (minimum := minimum) (matrices_original := matrices_get actualPartitions)
    (restricted_original := restrictedMatrices_get actualPartitions maps)
    (minimum_original := floors_get actualPartitions) (physical := physical) (projected := projected)
    (wholePrograms := wholePrograms) (programs := cells.programs) (wholeAdmitted := wholeAdmitted)
    (admitted := admitted) (pieceWords := cells.pieceWords) (pieceWords_original := cells.pieceWords_original)
    (occurrences := cells.occurrences) (inventory := cells.occurrences_original)
    (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeadsOriginal)
    (heads := cells.heads) (heads_original := cells.heads_original) (sourceFold := observed.raw)
    (cellOutput := cells.output) (geometric := cells.geometric) (source_output := sourceOutput)
    (cell_output := cells.output_original) (source_geometric := sourceGeometric)
    (cell_geometric := cells.geometric_original) (reassembly := reassembly) (reassembly_original := rfl)
    (period := period) (period_original := periodOriginal) (initial := first.initial) (terminal := last.initial)
    (firstRaw := first.raw) (lastRaw := last.raw) (periodFold := periodFold)
    (firstFold := first.fold) (lastFold := last.fold) (firstRaw_original := first.raw_geometric)
    (lastRaw_original := last.raw_geometric) (periodGeometric_original := periodGeometric)
    (firstFold_original := first.fold_eq) (lastFold_original := last.fold_eq)
    (quarterOutputs := quarterOutputs) (quarters_original := quartersOriginalOutput)
    (firstOutput := first.head) (lastOutput := last.head) (firstOutput_original := first.head_eq)
    (lastOutput_original := last.head_eq) (firstRaw_output := first.raw_output)
    (lastRaw_output := last.raw_output) (periodOutput_original := periodOutput)
  have same : observed.fold = observed.raw :=
    observed.fold_eq.trans (Endpoint.ofFolds_prefix source phase arc observed.raw periodFold)
  exact Eq.ndrec
    (motive := fun name => NamedEquivalent name
      (CoherentNamed.add (Coherent.Additive.subtractName last.fold.1 first.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry factor product : Canonical)) periodFold.1)).name)
    raw (congrArg (fun value : CoherentNamed × GeometricApproximation => value.1.name) same.symm)
    ) := by
  dsimp only [prepareComposition]
  rewrite [source_composition_ofObservations_original]
  dsimp only []
  rewrite [source_composition_ofCaches_eq]
  rfl

/-- Prepare a product reading from shared original quarter scans and three retained endpoint observations.

The four original source preparations and comparisons remain supplied.
Only the actual unit-prefix preparation/comparison and product-image cell
branch are missing; the original quarter and endpoint programmes, heads
and both period folds are adopted without another observation.
-/
def prepareCompositionFromQuarters {parameter : Rational}
    (source : Source parameter) (phase factor product : Direction parameter)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation source periodFold phase)
    (first : Endpoint.Observation source periodFold factor)
    (last : Endpoint.Observation source periodFold product)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (productOriginal : product = Direction.multiply source.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (quarterOutputs : VectorData CoherentNamed 4)
    (quartersOriginalOutput : ∀ entry, quarterOutputs entry = (source.programs entry).output)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = source.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum source.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum source.word) :
    Endpoint.Reading observed.fold.1 first.fold.1 last.fold.1 periodFold.1
      (Direction.branchCarry factor product) := by
  let arc := observed.initial
  let pointData := Endpoint.points source phase arc
  let curveData := Endpoint.curves source phase arc pointData (fun _ => rfl)
  have quarters := Endpoint.curves_quarter source phase arc pointData (fun _ => rfl)
  have prefixOriginal := Endpoint.curves_prefix source phase arc pointData (fun _ => rfl)
  have endpoints := Endpoint.curves_endpoints source phase arc pointData (fun _ => rfl)
    curveData quarters prefixOriginal
  let prefixWhole := Prepared.ofCurve (curveData 4) 0 1
  let whole := Endpoint.preparations source curveData quarters prefixWhole
  let prefixComparison := comparison source phase arc form diagonal Direction.one pointData (fun _ => rfl)
    pointData (fun vertex => (metricPoint_one form diagonal (pointData vertex)).symm) curveData endpoints
    4 (whole.get 4)
  let originalComparisons := Endpoint.Winding.ofQuarters source curveData whole quarterComparisons
    (Endpoint.preparations_quarter_edge source curveData quarters prefixWhole) prefixComparison
  let turns := Primitive.turnValues originalComparisons
  exact prepareComposition source phase factor product periodFold observed first last form diagonal productOriginal
    pointData (fun _ => rfl) curveData quarters prefixOriginal whole originalComparisons turns
    (Primitive.turnValues_get originalComparisons)
    (Endpoint.admitted source phase arc pointData (fun _ => rfl) curveData quarters prefixOriginal prefixWhole)
    quarterOutputs quartersOriginalOutput period periodOriginal periodOutput periodGeometric

/-- Quarter preparation returns the same exact missing-prefix branch and its shared product composition.

The four original quarter preparations and scans are reused. This whole
value equation leaves the producer opaque and identifies every supplied
endpoint, programme, period and quarter head in the original branch.
-/
theorem prepareCompositionFromQuarters_original {parameter : Rational}
    (source : Source parameter) (phase factor product : Direction parameter)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation source periodFold phase)
    (first : Endpoint.Observation source periodFold factor)
    (last : Endpoint.Observation source periodFold product)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (productOriginal : product = Direction.multiply source.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (quarterOutputs : VectorData CoherentNamed 4)
    (quartersOriginalOutput : ∀ entry, quarterOutputs entry = (source.programs entry).output)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = source.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum source.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum source.word) :
    prepareCompositionFromQuarters source phase factor product periodFold observed first last form diagonal
      productOriginal
      quarterComparisons quarterOutputs quartersOriginalOutput period periodOriginal periodOutput periodGeometric = (by
  let arc := observed.initial
  let pointData := Endpoint.points source phase arc
  let curveData := Endpoint.curves source phase arc pointData (fun _ => rfl)
  have quarters := Endpoint.curves_quarter source phase arc pointData (fun _ => rfl)
  have prefixOriginal := Endpoint.curves_prefix source phase arc pointData (fun _ => rfl)
  have endpoints := Endpoint.curves_endpoints source phase arc pointData (fun _ => rfl)
    curveData quarters prefixOriginal
  let prefixWhole := Prepared.ofCurve (curveData 4) 0 1
  let whole := Endpoint.preparations source curveData quarters prefixWhole
  let prefixComparison := comparison source phase arc form diagonal Direction.one pointData (fun _ => rfl)
    pointData (fun vertex => (metricPoint_one form diagonal (pointData vertex)).symm) curveData endpoints
    4 (whole.get 4)
  let originalComparisons := Endpoint.Winding.ofQuarters source curveData whole quarterComparisons
    (Endpoint.preparations_quarter_edge source curveData quarters prefixWhole) prefixComparison
  let turns := Primitive.turnValues originalComparisons
  exact prepareComposition source phase factor product periodFold observed first last form diagonal productOriginal
    pointData (fun _ => rfl) curveData quarters prefixOriginal whole originalComparisons turns
    (Primitive.turnValues_get originalComparisons)
    (Endpoint.admitted source phase arc pointData (fun _ => rfl) curveData quarters prefixOriginal prefixWhole)
    quarterOutputs quartersOriginalOutput period periodOriginal periodOutput periodGeometric
    ) := by
  rfl

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product
