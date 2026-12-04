module
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Basic

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Output
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Algebra.Ring.IntCast
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Integration.CertifiedProgram
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Program
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Metric
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic

/-!
# Composition of the same original signed source observations

Actual source composition is normalized through the three supplied paid
quotients. The original signed winding fields then combine with the same
independently derived branch carry. All individual observations and their
source, head, whole-fold and denominator owners remain retained inputs.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Exact
open Purelib.Approximation.Gaussian.Name.Apart.Exact (exactApart)
open Purelib.Algebra.Ring
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Finite operational addition cancels the same original phase while retaining both signed correction channels. -/
private def add_residual (first second last left right correction : CoherentNamed)
    (residual : NamedEquivalent second.name
      (CoherentNamed.add (Coherent.Additive.subtractName last first) correction).name) :
    NamedEquivalent
      (CoherentNamed.add (CoherentNamed.add first left) (CoherentNamed.add second right)).name
      (CoherentNamed.add last (CoherentNamed.add (CoherentNamed.add left right) correction)).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let negative := CoherentNamed.neg first
  let difference := Coherent.Additive.subtractName last first
  let windings := CoherentNamed.add left right
  have cancellation : NamedEquivalent (CoherentNamed.add first difference).name last.name :=
    (Coherent.Additive.coherentAdd_swap_assoc first last negative).trans
      ((Add.coherentAdd_assoc last first negative).trans
        ((coherentAdd_respects last last (CoherentNamed.add first negative) zero
          (NamedEquivalent.refl last.name) (Neg.coherentAdd_neg_right first)).trans
          (Add.coherentAdd_zero_right last)))
  have phases : NamedEquivalent (CoherentNamed.add first second).name
      (CoherentNamed.add last correction).name :=
    (coherentAdd_respects first first second (CoherentNamed.add difference correction)
      (NamedEquivalent.refl first.name) residual).trans
      ((Add.coherentAdd_assoc first difference correction).symm.trans
        (coherentAdd_respects (CoherentNamed.add first difference) last correction correction
          cancellation (NamedEquivalent.refl correction.name)))
  exact (Coherent.Additive.coherentAdd_interchange first left second right).trans
    ((coherentAdd_respects (CoherentNamed.add first second) (CoherentNamed.add last correction)
      windings windings phases (NamedEquivalent.refl windings.name)).trans
      ((Add.coherentAdd_assoc last correction windings).trans
        (coherentAdd_respects last last (CoherentNamed.add correction windings)
          (CoherentNamed.add windings correction) (NamedEquivalent.refl last.name)
          (Add.coherentAdd_comm correction windings))))

variable {parameter : Rational} {source : Source parameter}
  {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord source.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first} {firstTurn secondTurn : Lifted parameter}

/-- Genuine canonical source composition normalizes through the same three actual cached paid quotients. -/
private def quotient_composition
    (first : TurnObservation source firstTurn comparison outputs period denominator)
    (second : TurnObservation source secondTurn comparison outputs period denominator)
    (product : TurnObservation source (Lifted.compose firstTurn secondTurn) comparison outputs period denominator)
    (semantic : NamedEquivalent second.raw.1.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.endpoint.1 first.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction : Canonical))
          period.1)).name) :
    NamedEquivalent second.quotient.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output)
        (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction
            (Lifted.compose firstTurn secondTurn).direction : Canonical))).name :=
  let carry : Canonical :=
    (Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction : Canonical)
  let scalar := CoherentNamed.Coherence.exact carry
  let difference := Coherent.Additive.subtractName product.endpoint.1 first.endpoint.1
  let actualPeriod := Eq.ndrec (motive := fun name => NamedEquivalent name comparison.first.name)
    comparison.equivalent.symm (congrArg CoherentNamed.name first.period_output_eq.symm)
  let correction := Congruence.coherentMul_respects scalar scalar period.1 comparison.first
    (NamedEquivalent.refl scalar.name) actualPeriod
  let sourceNames := Eq.ndrec (motive := fun name => NamedEquivalent name
      (CoherentNamed.add difference (CoherentNamed.mul scalar period.1)).name) semantic
    (congrArg (fun actual : CoherentNamed × GeometricApproximation => actual.1.name) second.endpoint_eq_raw.symm)
  let numerators := sourceNames.trans
    (coherentAdd_respects difference difference (CoherentNamed.mul scalar period.1)
      (CoherentNamed.mul scalar comparison.first) (NamedEquivalent.refl difference.name) correction)
  Division.Prepared.Quotient.affine second.quotient first.quotient product.quotient carry numerators
    (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output) scalar) rfl

/-- Original signed winding fields combine with the actual quotient residual and its computed carry. -/
private def reading_composition
    (first : TurnObservation source firstTurn comparison outputs period denominator)
    (second : TurnObservation source secondTurn comparison outputs period denominator)
    (product : TurnObservation source (Lifted.compose firstTurn secondTurn) comparison outputs period denominator)
    (residual : NamedEquivalent second.quotient.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output)
        (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction
            (Lifted.compose firstTurn secondTurn).direction : Canonical))).name) :
    NamedEquivalent (CoherentNamed.add first.reading second.reading).name product.reading.name := by
  let carry := Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction
  let left := CoherentNamed.Coherence.exact (firstTurn.winding : Canonical)
  let right := CoherentNamed.Coherence.exact (secondTurn.winding : Canonical)
  let correction := CoherentNamed.Coherence.exact (carry : Canonical)
  let combined := CoherentNamed.add (CoherentNamed.add left right) correction
  let exact := CoherentNamed.Coherence.exact ((Lifted.compose firstTurn secondTurn).winding : Canonical)
  have winding : (Lifted.compose firstTurn secondTurn).winding = firstTurn.winding + secondTurn.winding + carry :=
    (Lifted.compose_winding firstTurn secondTurn).trans
      (congrArg (fun count : Int => firstTurn.winding + secondTurn.winding + count)
        (Direction.carry_of_product firstTurn.positive firstTurn.direction secondTurn.direction
          (Lifted.compose firstTurn secondTurn).direction (Lifted.compose_direction firstTurn secondTurn)))
  have scalar : (firstTurn.winding : Canonical) + (secondTurn.winding : Canonical) + (carry : Canonical) =
      ((Lifted.compose firstTurn secondTurn).winding : Canonical) :=
    ((IntCast.add (firstTurn.winding + secondTurn.winding) carry).trans
      (congrArg (fun value : Canonical => value + (carry : Canonical))
        (IntCast.add firstTurn.winding secondTurn.winding))).symm.trans
      (congrArg (fun count : Int => (count : Canonical)) winding.symm)
  have exactSum : NamedEquivalent combined.name exact.name :=
    (coherentAdd_respects (CoherentNamed.add left right)
      (CoherentNamed.Coherence.exact ((firstTurn.winding : Canonical) + (secondTurn.winding : Canonical)))
      correction correction (Arithmetic.exact_add _ _) (NamedEquivalent.refl correction.name)).trans
      ((Arithmetic.exact_add _ _).trans (Eq.ndrec (motive := fun name => NamedEquivalent
        (CoherentNamed.Coherence.exact
          ((firstTurn.winding : Canonical) + (secondTurn.winding : Canonical) + (carry : Canonical))).name name)
        (NamedEquivalent.refl _)
        (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name) scalar)))
  have algebra := add_residual first.quotient.output second.quotient.output product.quotient.output
    left right correction residual
  have result := algebra.trans
    (coherentAdd_respects product.quotient.output product.quotient.output combined exact
      (NamedEquivalent.refl product.quotient.output.name) exactSum)
  have initial := congrArg₂ (fun one two : CoherentNamed => (CoherentNamed.add one two).name)
    first.reading_eq second.reading_eq
  let before := Eq.ndrec (motive := fun name => NamedEquivalent name
    (CoherentNamed.add product.quotient.output exact).name) result initial.symm
  exact Eq.ndrec (motive := fun name => NamedEquivalent (CoherentNamed.add first.reading second.reading).name name)
    before (congrArg CoherentNamed.name product.reading_eq.symm)

/-- The supplied bounded whole-program bank retains the actual original right-prefix occurrence inventory. -/
private theorem raw_word_inventory {turn : Lifted parameter}
    (actual : TurnObservation source turn comparison outputs period denominator)
    (programs : VectorData RefinementProgram 5)
    (original : ∀ edge, programs edge = Endpoint.programs source turn.direction actual.arc edge) :
    (Endpoint.word actual.arc.quadrant).map programs =
      (Endpoint.occurrences actual.arc.quadrant).map (Endpoint.program source actual.arc.program) := by
  have same : (Endpoint.word actual.arc.quadrant).map programs =
      (Endpoint.word actual.arc.quadrant).map (Endpoint.programs source turn.direction actual.arc) := by
    apply Map.map_congr_left
    intro edge _
    exact original edge
  exact same.trans (Endpoint.word_programs source turn.direction actual.arc)

/-- The same actual raw output fold reads the supplied original whole-program word without observing it again. -/
theorem raw_word_output_eq {turn : Lifted parameter}
    (actual : TurnObservation source turn comparison outputs period denominator)
    (programs : VectorData RefinementProgram 5)
    (original : ∀ edge, programs edge = Endpoint.programs source turn.direction actual.arc edge) :
    actual.raw.1 = RefinementProgram.outputSum ((Endpoint.word actual.arc.quadrant).map programs) :=
  actual.raw_output_eq.trans
    (congrArg RefinementProgram.outputSum (raw_word_inventory actual programs original).symm)

/-- The same actual raw geometric fold reads that exhaustive original whole-program word and its original models. -/
theorem raw_word_geometric_eq {turn : Lifted parameter}
    (actual : TurnObservation source turn comparison outputs period denominator)
    (programs : VectorData RefinementProgram 5)
    (original : ∀ edge, programs edge = Endpoint.programs source turn.direction actual.arc edge) :
    actual.raw.2 = RefinementProgram.geometricSum ((Endpoint.word actual.arc.quadrant).map programs) :=
  actual.raw_geometric_eq.trans
    (congrArg RefinementProgram.geometricSum (raw_word_inventory actual programs original).symm)

/-- Normalize the genuine original source composition and then add the retained signed winding fields. -/
private def normalize_composition
    (first : TurnObservation source firstTurn comparison outputs period denominator)
    (second : TurnObservation source secondTurn comparison outputs period denominator)
    (product : TurnObservation source (Lifted.compose firstTurn secondTurn) comparison outputs period denominator)
    (semantic : NamedEquivalent second.raw.1.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.endpoint.1 first.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction : Canonical))
          period.1)).name) :
    NamedEquivalent second.quotient.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output)
        (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction
            (Lifted.compose firstTurn secondTurn).direction : Canonical))).name ×
    NamedEquivalent (CoherentNamed.add first.reading second.reading).name product.reading.name :=
  let normalized := quotient_composition first second product semantic
  ⟨normalized, reading_composition first second product normalized⟩

section ProductGeometry

variable
  (first : TurnObservation source firstTurn comparison outputs period denominator)
  (second : TurnObservation source secondTurn comparison outputs period denominator)
  (product : TurnObservation source (Lifted.compose firstTurn secondTurn) comparison outputs period denominator)
  (form : Gram Rational)
  (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
  (pointData : VectorData Canonical 5)
  (points_original : ∀ vertex, pointData vertex = Endpoint.points source secondTurn.direction second.arc vertex)
  (curveData : VectorData RationalCurve 5)
  (curves_quarter_original : ∀ entry, curveData (Endpoint.edgeIndex (some entry)) = source.curves entry)
  (prefix_original : curveData 4 = segment (pointData (Endpoint.edgeIndex (some second.arc.quadrant))) (pointData 4))
  (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
  (originalComparisons : DependentVector fun edge => Path.Winding.Comparison (whole.get edge).edge parameter)
  (imagePoints : VectorData Canonical 5)
  (images_original : ∀ vertex, imagePoints vertex =
    metricPoint form ⟨firstTurn.direction.value.re, -firstTurn.direction.value.im⟩ (pointData vertex))
  (imageCurves : VectorData RationalCurve 5)
  (curves_original : ∀ edge, imageCurves edge =
    segment (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
  (imageWhole : DependentVector fun edge => Prepared (imageCurves edge) 0 1)
  (imageComparisons : DependentVector fun edge => Path.Winding.Comparison (imageWhole.get edge).edge parameter)
  (originalTurns imageTurns : VectorData (Lifted parameter) 5)
  (original_readback : ∀ edge, originalTurns edge = (originalComparisons.get edge).traversal.turn)
  (image_readback : ∀ edge, imageTurns edge = (imageComparisons.get edge).traversal.turn)
  (partitions : DependentVector fun edge : Fin 5 =>
    AxisPartition 0 1 (cuts
      (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge))))
  (matrices restricted : DependentVector fun edge : Fin 5 => VectorData (Matrix2 Rational) (partitions.get edge).count)
  (minimum : DependentVector fun edge : Fin 5 => VectorData Rational (partitions.get edge).count)
  (matrices_original : ∀ edge cell, (matrices.get edge) cell = parameterMatrix
    (quadrant (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge))
      (cellAt (partitions.get edge) cell))
    (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
  (restricted_original : ∀ edge cell, (restricted.get edge) cell = Parameter.restrict ((matrices.get edge) cell)
    (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
  (minimum_original : ∀ edge cell, (minimum.get edge) cell = Radial.floor
    (quadrant (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge))
      (cellAt (partitions.get edge) cell))
    (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge))
        (cellAt (partitions.get edge) cell))
  (physical : DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (partitions.get edge).count =>
    Prepared (imageCurves edge) (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
  (projected : DependentVector fun edge : Fin 5 => DependentVector fun cell : Fin (partitions.get edge).count =>
    Prepared (project (imageCurves edge) ((matrices.get edge) cell))
      (cellAt (partitions.get edge) cell).lower (cellAt (partitions.get edge) cell).upper)
  (wholePrograms : VectorData RefinementProgram 5)
  (wholePrograms_original : ∀ edge,
    wholePrograms edge = Endpoint.programs source secondTurn.direction second.arc edge)
  (programs : DependentVector fun edge : Fin 5 => VectorData RefinementProgram (partitions.get edge).count)
  (wholeAdmitted : ∀ edge, (wholePrograms edge).Admits ((imageWhole.get edge).turningCoefficient parameter))
  (admitted : ∀ edge cell, ((programs.get edge) cell).Admits
    (((physical.get edge).get cell).turningCoefficient parameter))
  (pieceWords : VectorData (List RefinementProgram) 5)
  (pieceWords_original : ∀ edge, pieceWords edge = List.ofFn (fun cell => (programs.get edge) cell))
  (occurrences : List (Primitive.CellOccurrence partitions))
  (inventory : occurrences = Primitive.wordCells partitions (Endpoint.word second.arc.quadrant))
  (wholeHeads : VectorData CoherentNamed 5)
  (wholeHeads_original : ∀ edge, wholeHeads edge = (wholePrograms edge).output)
  (heads : DependentVector fun edge : Fin 5 => VectorData CoherentNamed (partitions.get edge).count)
  (heads_original : ∀ edge cell, (heads.get edge) cell = ((programs.get edge) cell).output)
  (cellOutput : CoherentNamed)
  (geometric : GeometricApproximation)
  (cell_output : cellOutput = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
  (cell_geometric : geometric = RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
  (reassembly : RefinementProgram.OutputSumComparison ((Endpoint.word second.arc.quadrant).map wholePrograms)
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2))
  (reassembly_original : reassembly = Prepared.partition_word_compare imageCurves
    (fun edge => cuts (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
    partitions (fun edge cell => cellAt (partitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms programs parameter wholeAdmitted admitted pieceWords pieceWords_original
    (Endpoint.word second.arc.quadrant) occurrences
    (inventory.trans (Primitive.wordCells_eq partitions (Endpoint.word second.arc.quadrant)))
    wholeHeads wholeHeads_original heads heads_original second.raw.1 cellOutput second.raw.2 geometric
    (second.raw_word_output_eq wholePrograms wholePrograms_original) cell_output
    (second.raw_word_geometric_eq wholePrograms wholePrograms_original) cell_geometric)
  (periodProgram : CertifiedProgram.Program periodOperations)
  (period_original : periodProgram = source.periodProgram)

/-- Genuine product geometry normalizes the three retained signed observations and derives their reading addition.

Actual whole and cell admissions, independent scans and original
constructor-provenance caches derive the source relation. The same paid
quotients and signed winding fields then give the normalized comparison.
No source, quotient or reading balance is an input, and no individual
observation or quotient is reconstructed.
-/
def compose :
    NamedEquivalent second.quotient.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output)
        (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction
            (Lifted.compose firstTurn secondTurn).direction : Canonical))).name ×
    NamedEquivalent (CoherentNamed.add first.reading second.reading).name product.reading.name :=
  let semantic := Endpoint.Product.source_composition
    (parameter := parameter)
    (source := source)
    (phase := secondTurn.direction)
    (arc := second.arc)
    (form := form)
    (diagonal := diagonal)
    (factor := firstTurn.direction)
    (pointData := pointData)
    (points_original := points_original)
    (curveData := curveData)
    (curves_quarter_original := curves_quarter_original)
    (prefix_original := prefix_original)
    (whole := whole)
    (originalComparisons := originalComparisons)
    (imagePoints := imagePoints)
    (images_original := images_original)
    (imageCurves := imageCurves)
    (curves_original := curves_original)
    (imageWhole := imageWhole)
    (imageComparisons := imageComparisons)
    (originalTurns := originalTurns)
    (imageTurns := imageTurns)
    (original_readback := original_readback)
    (image_readback := image_readback)
    (product := (Lifted.compose firstTurn secondTurn).direction)
    (product_original := Lifted.compose_direction firstTurn secondTurn)
    (partitions := partitions)
    (matrices := matrices)
    (restricted := restricted)
    (minimum := minimum)
    (matrices_original := matrices_original)
    (restricted_original := restricted_original)
    (minimum_original := minimum_original)
    (physical := physical)
    (projected := projected)
    (wholePrograms := wholePrograms)
    (programs := programs)
    (wholeAdmitted := wholeAdmitted)
    (admitted := admitted)
    (pieceWords := pieceWords)
    (pieceWords_original := pieceWords_original)
    (occurrences := occurrences)
    (inventory := inventory)
    (wholeHeads := wholeHeads)
    (wholeHeads_original := wholeHeads_original)
    (heads := heads)
    (heads_original := heads_original)
    (sourceFold := second.raw)
    (cellOutput := cellOutput)
    (geometric := geometric)
    (source_output := second.raw_word_output_eq wholePrograms wholePrograms_original)
    (cell_output := cell_output)
    (source_geometric := second.raw_word_geometric_eq wholePrograms wholePrograms_original)
    (cell_geometric := cell_geometric)
    (reassembly := reassembly)
    (reassembly_original := reassembly_original)
    (period := periodProgram)
    (period_original := period_original)
    (initial := first.arc)
    (terminal := product.arc)
    (firstRaw := first.raw)
    (lastRaw := product.raw)
    (periodFold := period)
    (firstFold := first.endpoint)
    (lastFold := product.endpoint)
    (firstRaw_original := first.raw_geometric_eq)
    (lastRaw_original := product.raw_geometric_eq)
    (periodGeometric_original := first.period_geometric_eq)
    (firstFold_original := first.endpoint_eq)
    (lastFold_original := product.endpoint_eq)
    (quarterOutputs := outputs)
    (quarters_original := first.outputs_eq)
    (firstOutput := first.prefixOutput)
    (lastOutput := product.prefixOutput)
    (firstOutput_original := first.prefixOutput_eq)
    (lastOutput_original := product.prefixOutput_eq)
    (firstRaw_output := first.raw_output_eq)
    (lastRaw_output := product.raw_output_eq)
    (periodOutput_original := first.period_output_eq.trans comparison.target_eq)
  normalize_composition first second product semantic

/-- Adopt an already materialized genuine product-source comparison and normalize the same original observations.

The comparison is constrained to the original geometric source constructor
on these same retained banks and admissions. Its complete cached value
enters normalization directly; neither that source comparison nor any
individual observation, quotient or paid denominator is reconstructed.
-/
def composeOfSourceCaches
    (semantic : NamedEquivalent second.raw.1.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.endpoint.1 first.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction : Canonical))
          period.1)).name)
    (_original : semantic = Endpoint.Product.source_composition
    (parameter := parameter)
    (source := source)
    (phase := secondTurn.direction)
    (arc := second.arc)
    (form := form)
    (diagonal := diagonal)
    (factor := firstTurn.direction)
    (pointData := pointData)
    (points_original := points_original)
    (curveData := curveData)
    (curves_quarter_original := curves_quarter_original)
    (prefix_original := prefix_original)
    (whole := whole)
    (originalComparisons := originalComparisons)
    (imagePoints := imagePoints)
    (images_original := images_original)
    (imageCurves := imageCurves)
    (curves_original := curves_original)
    (imageWhole := imageWhole)
    (imageComparisons := imageComparisons)
    (originalTurns := originalTurns)
    (imageTurns := imageTurns)
    (original_readback := original_readback)
    (image_readback := image_readback)
    (product := (Lifted.compose firstTurn secondTurn).direction)
    (product_original := Lifted.compose_direction firstTurn secondTurn)
    (partitions := partitions)
    (matrices := matrices)
    (restricted := restricted)
    (minimum := minimum)
    (matrices_original := matrices_original)
    (restricted_original := restricted_original)
    (minimum_original := minimum_original)
    (physical := physical)
    (projected := projected)
    (wholePrograms := wholePrograms)
    (programs := programs)
    (wholeAdmitted := wholeAdmitted)
    (admitted := admitted)
    (pieceWords := pieceWords)
    (pieceWords_original := pieceWords_original)
    (occurrences := occurrences)
    (inventory := inventory)
    (wholeHeads := wholeHeads)
    (wholeHeads_original := wholeHeads_original)
    (heads := heads)
    (heads_original := heads_original)
    (sourceFold := second.raw)
    (cellOutput := cellOutput)
    (geometric := geometric)
    (source_output := second.raw_word_output_eq wholePrograms wholePrograms_original)
    (cell_output := cell_output)
    (source_geometric := second.raw_word_geometric_eq wholePrograms wholePrograms_original)
    (cell_geometric := cell_geometric)
    (reassembly := reassembly)
    (reassembly_original := reassembly_original)
    (period := periodProgram)
    (period_original := period_original)
    (initial := first.arc)
    (terminal := product.arc)
    (firstRaw := first.raw)
    (lastRaw := product.raw)
    (periodFold := period)
    (firstFold := first.endpoint)
    (lastFold := product.endpoint)
    (firstRaw_original := first.raw_geometric_eq)
    (lastRaw_original := product.raw_geometric_eq)
    (periodGeometric_original := first.period_geometric_eq)
    (firstFold_original := first.endpoint_eq)
    (lastFold_original := product.endpoint_eq)
    (quarterOutputs := outputs)
    (quarters_original := first.outputs_eq)
    (firstOutput := first.prefixOutput)
    (lastOutput := product.prefixOutput)
    (firstOutput_original := first.prefixOutput_eq)
    (lastOutput_original := product.prefixOutput_eq)
    (firstRaw_output := first.raw_output_eq)
    (lastRaw_output := product.raw_output_eq)
    (periodOutput_original := first.period_output_eq.trans comparison.target_eq)) :
    NamedEquivalent second.quotient.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output)
        (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction
            (Lifted.compose firstTurn secondTurn).direction : Canonical))).name ×
    NamedEquivalent (CoherentNamed.add first.reading second.reading).name product.reading.name :=
  normalize_composition first second product semantic

end ProductGeometry

section QuarterProduction

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Adopt the original arc, head and both source folds as the same endpoint observation. -/
def endpointObservation {turn : Lifted parameter}
    (actual : TurnObservation source turn comparison outputs period denominator) :
    Endpoint.Observation source period turn.direction :=
  Endpoint.Observation.ofCaches actual.arc actual.prefixOutput actual.prefixOutput_eq actual.raw
    actual.raw_output_eq actual.raw_geometric_eq actual.endpoint actual.endpoint_eq

/-- All four endpoint readers return the same original signed-observation caches. -/
theorem endpointObservation_readback {turn : Lifted parameter}
    (actual : TurnObservation source turn comparison outputs period denominator) :
    (endpointObservation actual).initial = actual.arc ∧
    (endpointObservation actual).head = actual.prefixOutput ∧
    (endpointObservation actual).raw = actual.raw ∧
    (endpointObservation actual).fold = actual.endpoint :=
  Endpoint.Observation.ofCaches_readback actual.arc actual.prefixOutput actual.prefixOutput_eq actual.raw
    actual.raw_output_eq actual.raw_geometric_eq actual.endpoint actual.endpoint_eq

/-- Construct genuine geometric composition from four retained original quarter scans and three completed observations.

Only the missing physical prefix and product-image scans are constructed.
Every original quarter preparation, source head, whole fold, paid quotient
and signed reading remains supplied. Exhaustive actual axis cells produce
true admissions and reassembly before the original composition operation
derives its source relation, independent carry and normalized addition.
-/
def composeFromQuarters
    (first : TurnObservation source firstTurn comparison outputs period denominator)
    (second : TurnObservation source secondTurn comparison outputs period denominator)
    (product : TurnObservation source (Lifted.compose firstTurn secondTurn) comparison outputs period denominator)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (period_original : periodProgram = source.periodProgram) :
    NamedEquivalent second.quotient.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.quotient.output first.quotient.output)
        (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction
            (Lifted.compose firstTurn secondTurn).direction : Canonical))).name ×
    NamedEquivalent (CoherentNamed.add first.reading second.reading).name product.reading.name := by
  let observed := endpointObservation second
  let initial := endpointObservation first
  let terminal := endpointObservation product
  let semantic := Endpoint.Product.prepareCompositionFromQuarters source secondTurn.direction firstTurn.direction
    (Lifted.compose firstTurn secondTurn).direction period observed initial terminal form diagonal
    (Lifted.compose_direction firstTurn secondTurn) quarterComparisons outputs first.outputs_eq
    periodProgram period_original (first.period_output_eq.trans comparison.target_eq) first.period_geometric_eq
  have sourceOriginal : observed.fold = second.raw :=
    (endpointObservation_readback second).2.2.2.trans second.endpoint_eq_raw
  let before := Eq.ndrec
    (motive := fun name => NamedEquivalent name
      (CoherentNamed.add (Coherent.Additive.subtractName terminal.fold.1 initial.fold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction : Canonical))
          period.1)).name) semantic
    (congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1.name) sourceOriginal)
  let retained := Eq.ndrec
    (motive := fun name => NamedEquivalent second.raw.1.name name) before
    (congrArg₂ (fun first last : CoherentNamed × GeometricApproximation =>
      (CoherentNamed.add (Coherent.Additive.subtractName last.1 first.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Direction.branchCarry firstTurn.direction (Lifted.compose firstTurn secondTurn).direction : Canonical))
          period.1)).name)
      (endpointObservation_readback first).2.2.2 (endpointObservation_readback product).2.2.2)
  exact normalize_composition first second product retained

/-- Shared raw preparation preserves the complete former quarter-composition value for every original input.

The actual quarter scans, head bank and all three paid quotients are the
same objects. Both returned operational controllers agree with the old
full image/cell branch, including its ordered normalization and winding
reading; no desired source or output relation is assumed.
-/
theorem composeFromQuarters_previous
    (first : TurnObservation source firstTurn comparison outputs period denominator)
    (second : TurnObservation source secondTurn comparison outputs period denominator)
    (product : TurnObservation source (Lifted.compose firstTurn secondTurn) comparison outputs period denominator)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (period_original : periodProgram = source.periodProgram) :
    composeFromQuarters first second product form diagonal quarterComparisons periodProgram period_original = (by
  let pointData := Endpoint.points source secondTurn.direction second.arc
  let curveData := Endpoint.curves source secondTurn.direction second.arc pointData (fun _ => rfl)
  have quarters := Endpoint.curves_quarter source secondTurn.direction second.arc pointData (fun _ => rfl)
  have prefix_eq := Endpoint.curves_prefix source secondTurn.direction second.arc pointData (fun _ => rfl)
  have endpoints := Endpoint.curves_endpoints source secondTurn.direction second.arc pointData (fun _ => rfl)
    curveData quarters prefix_eq
  let prefixWhole := Prepared.ofCurve (curveData 4) 0 1
  let whole := Endpoint.preparations source curveData quarters prefixWhole
  let prefixComparison := Endpoint.Product.comparison source secondTurn.direction second.arc form diagonal
    Direction.one pointData (fun _ => rfl) pointData
    (fun vertex => (metricPoint_one form diagonal (pointData vertex)).symm)
    curveData endpoints 4 (whole.get 4)
  let originalComparisons := Endpoint.Winding.ofQuarters source curveData whole quarterComparisons
    (Endpoint.preparations_quarter_edge source curveData quarters prefixWhole) prefixComparison
  let imagePoints := Endpoint.Product.points form firstTurn.direction pointData
  have images := Endpoint.Product.points_original form firstTurn.direction pointData
  let imageCurves := Endpoint.Product.curves second.arc.quadrant imagePoints
  have imageEndpoints := Endpoint.Product.curves_endpoints second.arc.quadrant imagePoints
  let imageWhole := Endpoint.Product.preparations imageCurves
  let imageComparisons := Endpoint.Product.comparisons source secondTurn.direction second.arc form diagonal
    firstTurn.direction pointData (fun _ => rfl) imagePoints images imageCurves imageEndpoints imageWhole
  let originalTurns := Primitive.turnValues originalComparisons
  let imageTurns := Primitive.turnValues imageComparisons
  let partitions := Endpoint.Product.partitions second.arc.quadrant imagePoints
  let matrices := Endpoint.Product.matrices partitions
  let restricted := Endpoint.Product.restrictedMatrices partitions matrices
  let minimum := Endpoint.Product.floors partitions
  let physical := Endpoint.Product.physicalPreparations partitions imageCurves imageWhole
  let sourcePhysical := Endpoint.Product.physicalPreparations partitions curveData whole
  let projected := Endpoint.Product.projectedPreparations partitions imageCurves matrices
  let originalPreparations := Endpoint.Product.sourcePreparations partitions source secondTurn.direction second.arc
  let expressions := Endpoint.Product.sourceExpressions partitions source secondTurn.direction second.arc
  have expressions_original := Endpoint.Product.sourceExpressions_get partitions source secondTurn.direction second.arc
  let programs := Endpoint.Product.sourcePrograms partitions source secondTurn.direction second.arc
    originalPreparations expressions expressions_original
  have admitted (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
      ((programs.get edge) cell).Admits (((physical.get edge).get cell).turningCoefficient parameter) :=
    Endpoint.Product.imageCell_admitted partitions source secondTurn.direction second.arc form diagonal
      firstTurn.direction pointData (fun _ => rfl) curveData quarters prefix_eq imagePoints images imageCurves
      imageEndpoints edge cell ((originalPreparations.get edge).get cell) ((sourcePhysical.get edge).get cell)
      ((physical.get edge).get cell) ((programs.get edge) cell)
      (Endpoint.Product.sourcePrograms_admitted partitions source secondTurn.direction second.arc
        originalPreparations expressions expressions_original edge cell)
  let wholePrograms := Endpoint.programs source secondTurn.direction second.arc
  have wholeAdmitted (edge : Fin 5) :
      (wholePrograms edge).Admits ((imageWhole.get edge).turningCoefficient parameter) :=
    Endpoint.Product.admitted source secondTurn.direction second.arc form diagonal firstTurn.direction
      pointData (fun _ => rfl) curveData quarters prefix_eq imagePoints images imageCurves imageEndpoints edge
      (whole.get edge) (imageWhole.get edge) (wholePrograms edge)
      (Endpoint.admitted source secondTurn.direction second.arc pointData (fun _ => rfl) curveData quarters
        prefix_eq prefixWhole edge)
  let wholeHeads := vectorOfFn fun edge : Fin 5 =>
    match Endpoint.edgeOccurrence edge with
    | some entry => outputs entry
    | none => second.prefixOutput
  have wholeHeads_original (edge : Fin 5) : wholeHeads edge = (wholePrograms edge).output := by
    have head := vectorOfFn_apply (fun edge : Fin 5 =>
      match Endpoint.edgeOccurrence edge with
      | some entry => outputs entry
      | none => second.prefixOutput) edge
    have original := Endpoint.programs_original source secondTurn.direction second.arc edge
    cases occurrence : Endpoint.edgeOccurrence edge with
    | some entry =>
        rewrite [occurrence] at head original
        exact head.trans ((second.outputs_eq entry).trans (congrArg RefinementProgram.output original).symm)
    | none =>
        rewrite [occurrence] at head original
        exact head.trans (second.prefixOutput_eq.trans (congrArg RefinementProgram.output original).symm)
  let heads := DependentVector.ofFn fun edge : Fin 5 =>
    vectorOfFn fun cell : Fin (partitions.get edge).count => ((programs.get edge) cell).output
  have heads_original (edge : Fin 5) (cell : Fin (partitions.get edge).count) :
      (heads.get edge) cell = ((programs.get edge) cell).output := by
    dsimp only [heads]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    rfl
  let pieceWords := vectorOfFn fun edge : Fin 5 =>
    List.ofFn fun cell : Fin (partitions.get edge).count => (programs.get edge) cell
  have pieceWords_original (edge : Fin 5) :
      pieceWords edge = List.ofFn (fun cell : Fin (partitions.get edge).count => (programs.get edge) cell) :=
    vectorOfFn_apply _ edge
  let occurrences := Primitive.wordCells partitions (Endpoint.word second.arc.quadrant)
  let geometric := RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)
  let cellOutput := Coherent.Additive.Sum.sumList
    (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2)
  have cell_output : cellOutput = RefinementProgram.outputSum
      (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2) := by
    rewrite [RefinementProgram.outputSum_eq_sumList]
    change Coherent.Additive.Sum.sumList
      (occurrences.map fun occurrence => (heads.get occurrence.1) occurrence.2) =
        Coherent.Additive.Sum.sumList
          ((occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2).map RefinementProgram.output)
    rewrite [Map.map_map]
    apply congrArg Coherent.Additive.Sum.sumList
    apply Map.map_congr_left
    intro occurrence _
    exact heads_original occurrence.1 occurrence.2
  let reassembly := Prepared.partition_word_compare imageCurves
    (fun edge => cuts (imagePoints (Endpoint.start second.arc.quadrant edge)) (imagePoints (Endpoint.finish edge)))
    partitions (fun edge cell => cellAt (partitions.get edge) cell) (fun _ _ => rfl)
    imageWhole physical wholePrograms programs parameter wholeAdmitted admitted pieceWords pieceWords_original
    (Endpoint.word second.arc.quadrant) occurrences
    (Primitive.wordCells_eq partitions (Endpoint.word second.arc.quadrant))
    wholeHeads wholeHeads_original heads heads_original second.raw.1 cellOutput second.raw.2 geometric
    (second.raw_word_output_eq wholePrograms (fun _ => rfl)) cell_output
    (second.raw_word_geometric_eq wholePrograms (fun _ => rfl)) rfl
  exact compose
    (first := first) (second := second) (product := product) (form := form) (diagonal := diagonal)
    (pointData := pointData) (points_original := fun _ => rfl)
    (curveData := curveData) (curves_quarter_original := quarters) (prefix_original := prefix_eq)
    (whole := whole) (originalComparisons := originalComparisons)
    (imagePoints := imagePoints) (images_original := images)
    (imageCurves := imageCurves) (curves_original := imageEndpoints)
    (imageWhole := imageWhole) (imageComparisons := imageComparisons)
    (originalTurns := originalTurns) (imageTurns := imageTurns)
    (original_readback := Primitive.turnValues_get originalComparisons)
    (image_readback := Primitive.turnValues_get imageComparisons)
    (partitions := partitions) (matrices := matrices) (restricted := restricted) (minimum := minimum)
    (matrices_original := Endpoint.Product.matrices_get partitions)
    (restricted_original := Endpoint.Product.restrictedMatrices_get partitions matrices)
    (minimum_original := Endpoint.Product.floors_get partitions)
    (physical := physical) (projected := projected)
    (wholePrograms := wholePrograms) (wholePrograms_original := fun _ => rfl)
    (programs := programs) (wholeAdmitted := wholeAdmitted) (admitted := admitted)
    (pieceWords := pieceWords) (pieceWords_original := pieceWords_original)
    (occurrences := occurrences) (inventory := rfl)
    (wholeHeads := wholeHeads) (wholeHeads_original := wholeHeads_original)
    (heads := heads) (heads_original := heads_original)
    (cellOutput := cellOutput) (geometric := geometric) (cell_output := cell_output) (cell_geometric := rfl)
    (reassembly := reassembly) (reassembly_original := rfl)
    (periodProgram := periodProgram) (period_original := period_original)
    ) := by
  let firstCache : Endpoint.Observation source period firstTurn.direction :=
    ⟨first.arc, ⟨first.prefixOutput, first.prefixOutput_eq⟩,
      ⟨first.raw, first.raw_output_eq, first.raw_geometric_eq⟩, ⟨first.endpoint, first.endpoint_eq⟩⟩
  let secondCache : Endpoint.Observation source period secondTurn.direction :=
    ⟨second.arc, ⟨second.prefixOutput, second.prefixOutput_eq⟩,
      ⟨second.raw, second.raw_output_eq, second.raw_geometric_eq⟩, ⟨second.endpoint, second.endpoint_eq⟩⟩
  let productCache : Endpoint.Observation source period (Lifted.compose firstTurn secondTurn).direction :=
    ⟨product.arc, ⟨product.prefixOutput, product.prefixOutput_eq⟩,
      ⟨product.raw, product.raw_output_eq, product.raw_geometric_eq⟩, ⟨product.endpoint, product.endpoint_eq⟩⟩
  have firstSame : endpointObservation first = firstCache :=
    Endpoint.Observation.ofCaches_original first.arc first.prefixOutput first.prefixOutput_eq first.raw
      first.raw_output_eq first.raw_geometric_eq first.endpoint first.endpoint_eq
  have secondSame : endpointObservation second = secondCache :=
    Endpoint.Observation.ofCaches_original second.arc second.prefixOutput second.prefixOutput_eq second.raw
      second.raw_output_eq second.raw_geometric_eq second.endpoint second.endpoint_eq
  have productSame : endpointObservation product = productCache :=
    Endpoint.Observation.ofCaches_original product.arc product.prefixOutput product.prefixOutput_eq product.raw
      product.raw_output_eq product.raw_geometric_eq product.endpoint product.endpoint_eq
  have dependent {α : Type 1} {β : α → Type} (operation : ∀ value, β value) {first last : α}
      (same : first = last) : HEq (operation first) (operation last) := by
    cases same
    rfl
  have same : HEq
      (Endpoint.Product.prepareCompositionFromQuarters source secondTurn.direction firstTurn.direction
        (Lifted.compose firstTurn secondTurn).direction period (endpointObservation second)
        (endpointObservation first) (endpointObservation product) form diagonal
        (Lifted.compose_direction firstTurn secondTurn) quarterComparisons outputs first.outputs_eq
        periodProgram period_original (first.period_output_eq.trans comparison.target_eq) first.period_geometric_eq)
      (Endpoint.Product.prepareCompositionFromQuarters source secondTurn.direction firstTurn.direction
        (Lifted.compose firstTurn secondTurn).direction period secondCache firstCache productCache form diagonal
        (Lifted.compose_direction firstTurn secondTurn) quarterComparisons outputs first.outputs_eq
        periodProgram period_original (first.period_output_eq.trans comparison.target_eq)
        first.period_geometric_eq) := by
    apply HEq.trans (dependent (fun observed => Endpoint.Product.prepareCompositionFromQuarters
      source secondTurn.direction firstTurn.direction (Lifted.compose firstTurn secondTurn).direction
      period observed (endpointObservation first) (endpointObservation product) form diagonal
      (Lifted.compose_direction firstTurn secondTurn) quarterComparisons outputs first.outputs_eq
      periodProgram period_original (first.period_output_eq.trans comparison.target_eq)
      first.period_geometric_eq) secondSame)
    apply HEq.trans (dependent (fun initial => Endpoint.Product.prepareCompositionFromQuarters
      source secondTurn.direction firstTurn.direction (Lifted.compose firstTurn secondTurn).direction
      period secondCache initial (endpointObservation product) form diagonal
      (Lifted.compose_direction firstTurn secondTurn) quarterComparisons outputs first.outputs_eq
      periodProgram period_original (first.period_output_eq.trans comparison.target_eq)
      first.period_geometric_eq) firstSame)
    exact dependent (fun terminal => Endpoint.Product.prepareCompositionFromQuarters
      source secondTurn.direction firstTurn.direction (Lifted.compose firstTurn secondTurn).direction
      period secondCache firstCache terminal form diagonal
      (Lifted.compose_direction firstTurn secondTurn) quarterComparisons outputs first.outputs_eq
      periodProgram period_original (first.period_output_eq.trans comparison.target_eq)
      first.period_geometric_eq) productSame
  dsimp only [composeFromQuarters, compose]
  apply congrArg (normalize_composition first second product)
  have left {first last target : Named} (same : first = last) (value : NamedEquivalent first target) :
      HEq (Eq.ndrec (motive := fun name => NamedEquivalent name target) value same) value := by
    cases same
    rfl
  have right {source first last : Named} (same : first = last) (value : NamedEquivalent source first) :
      HEq (Eq.ndrec (motive := fun name => NamedEquivalent source name) value same) value := by
    cases same
    rfl
  apply eq_of_heq
  apply HEq.trans (right _ _)
  apply HEq.trans (left _ _)
  apply HEq.trans same
  rewrite [Endpoint.Product.prepareCompositionFromQuarters_original]
  dsimp only []
  rewrite [Endpoint.Product.prepareComposition_original]
  dsimp only []
  apply HEq.trans (left _ _)
  rewrite [Endpoint.Product.Cells.prepare_original]
  dsimp only [Endpoint.Product.Cells.ofCaches, Endpoint.Product.Cells.programs, Endpoint.Product.Cells.heads,
    Endpoint.Product.Cells.pieceWords, Endpoint.Product.Cells.occurrences, Endpoint.Product.Cells.geometric,
    Endpoint.Product.Cells.output, firstCache, secondCache, productCache, Endpoint.Observation.initial,
    Endpoint.Observation.head, Endpoint.Observation.raw, Endpoint.Observation.fold]
  rfl

end QuarterProduction

section SignedProduction

variable (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
  (quarters : DependentVector fun entry : Quadrant =>
    Path.Winding.Comparison (source.preparations.get entry).edge parameter)
  (periodProgram : CertifiedProgram.Program periodOperations)
  (period_original : periodProgram = source.periodProgram)

/-- Genuine zero-turn source composition makes its same completed reading operationally zero.

The actual zero observation is reused in all three product positions.
Independent geometric source composition derives idempotence; finite
additive cancellation removes the same reading. No zero source/output
comparison is assumed and no quotient or observation is reconstructed.
-/
def zero_reading (actual : TurnObservation source (Lifted.zero source.positive)
    comparison outputs period denominator) :
    NamedEquivalent actual.reading.name (CoherentNamed.Coherence.exact 0).name := by
  let same := Lifted.zero_compose source.positive (Lifted.zero source.positive)
  let total := actual.cast same.symm
  have addition := (composeFromQuarters actual actual total form diagonal quarters periodProgram period_original).2
  have idempotent : NamedEquivalent (CoherentNamed.add actual.reading actual.reading).name actual.reading.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed => NamedEquivalent
      (CoherentNamed.add actual.reading actual.reading).name reading.name) addition (actual.cast_reading same.symm)
  let negative := CoherentNamed.neg actual.reading
  let zero := CoherentNamed.Coherence.exact 0
  have remove : NamedEquivalent (CoherentNamed.add (CoherentNamed.add actual.reading actual.reading) negative).name
      actual.reading.name :=
    (Add.coherentAdd_assoc actual.reading actual.reading negative).trans
      ((coherentAdd_respects actual.reading actual.reading (CoherentNamed.add actual.reading negative) zero
        (NamedEquivalent.refl actual.reading.name) (Neg.coherentAdd_neg_right actual.reading)).trans
        (Add.coherentAdd_zero_right actual.reading))
  have transported := coherentAdd_respects (CoherentNamed.add actual.reading actual.reading) actual.reading
    negative negative idempotent (NamedEquivalent.refl negative.name)
  exact remove.symm.trans (transported.trans (Neg.coherentAdd_neg_right actual.reading))

/-- Two completed observations of the same signed turn have equivalent genuine source readings.

The actual zero observation and its previously derived geometric meaning
are retained inputs. Composing the first turn with that same zero and
adopting the second observation as the product derives the comparison;
no source, prefix, quotient or observation is reconstructed.
-/
def equivalent {turn : Lifted parameter}
    (first second : TurnObservation source turn comparison outputs period denominator)
    (zero : TurnObservation source (Lifted.zero source.positive) comparison outputs period denominator)
    (zeroMeaning : NamedEquivalent zero.reading.name (CoherentNamed.Coherence.exact 0).name)
    (_zero_original : zeroMeaning = zero_reading form diagonal quarters periodProgram period_original zero) :
    NamedEquivalent first.reading.name second.reading.name := by
  let same := Lifted.compose_zero source.positive turn
  let total := second.cast same.symm
  have addition := (composeFromQuarters first zero total form diagonal quarters periodProgram period_original).2
  have product : NamedEquivalent (CoherentNamed.add first.reading zero.reading).name second.reading.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed => NamedEquivalent
      (CoherentNamed.add first.reading zero.reading).name reading.name) addition (second.cast_reading same.symm)
  let replace := coherentAdd_respects first.reading first.reading zero.reading (CoherentNamed.Coherence.exact 0)
    (NamedEquivalent.refl first.reading.name) zeroMeaning
  exact (Add.coherentAdd_zero_right first.reading).symm.trans (replace.symm.trans product)

/-- Genuine inverse-turn composition identifies two completed original readings as operational negatives.

The supplied zero reading is proved zero by actual source composition.
All three original observations and their same paid denominator remain
retained; their independently computed signed windings determine the
inverse index rather than an assumed source cancellation.
-/
def inverse_reading {turn : Lifted parameter}
    (actual : TurnObservation source turn comparison outputs period denominator)
    (negative : TurnObservation source turn.inverse comparison outputs period denominator)
    (zero : TurnObservation source (Lifted.zero source.positive) comparison outputs period denominator) :
    NamedEquivalent negative.reading.name (CoherentNamed.neg actual.reading).name := by
  let same := Lifted.compose_inverse turn
  let total := zero.cast same.symm
  have addition := (composeFromQuarters actual negative total form diagonal quarters periodProgram period_original).2
  have sum : NamedEquivalent (CoherentNamed.add actual.reading negative.reading).name zero.reading.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed => NamedEquivalent
      (CoherentNamed.add actual.reading negative.reading).name reading.name) addition (zero.cast_reading same.symm)
  exact Coherent.Additive.equivalent_neg_of_add_zero actual.reading negative.reading
    (sum.trans (zero_reading form diagonal quarters periodProgram period_original zero))

/-- A completed signed integer turn reads its original exact integer while retaining its phase quotient.

The original integer-turn direction is the included positive ray. A
zero-phase view adopts the same prefix, source folds, paid quotient and
period caches, changing only its explicit zero-winding arithmetic reading.
The independently derived zero-source law then removes the actual phase.
-/
def integer_reading (count : Int)
    (actual : TurnObservation source (Lifted.integerTurns source.positive count)
      comparison outputs period denominator) :
    NamedEquivalent actual.reading.name (CoherentNamed.Coherence.exact (count : Canonical)).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let zeroReading := CoherentNamed.add actual.quotient.output zero
  let phase : TurnObservation source (Lifted.zero source.positive) comparison outputs period denominator :=
    ofCaches actual.arc actual.prefixOutput actual.raw actual.endpoint actual.quotient zeroReading
      actual.outputs_eq actual.prefixOutput_eq actual.raw_eq actual.endpoint_eq actual.preparation_eq rfl
      actual.period_output_eq actual.period_geometric_eq
  have phaseZero := zero_reading form diagonal quarters periodProgram period_original phase
  have quotientZero : NamedEquivalent actual.quotient.output.name zero.name :=
    (Add.coherentAdd_zero_right actual.quotient.output).symm.trans phaseZero
  let scalar := CoherentNamed.Coherence.exact (count : Canonical)
  have normalized := (coherentAdd_respects actual.quotient.output zero scalar scalar quotientZero
    (NamedEquivalent.refl scalar.name)).trans (Add.coherentAdd_zero_left scalar)
  exact Eq.ndrec (motive := fun reading : CoherentNamed => NamedEquivalent reading.name scalar.name)
    normalized actual.reading_eq.symm

/-- The actual half-turn source reads one half through genuine doubling and exact nonzero cancellation.

Both completed original half/full observations retain their paid quotient
and source caches. Their true signed composition derives the doubled
reading, while the original full-turn source reads one. The exact scalar
two has a genuine whole-ball apartness certificate; no desired half source
or numerical reading is supplied.
-/
def half_reading
    (actual : TurnObservation source (Lifted.halfTurn source.positive) comparison outputs period denominator)
    (full : TurnObservation source (Lifted.integerTurns source.positive 1) comparison outputs period denominator) :
    NamedEquivalent actual.reading.name (CoherentNamed.Coherence.exact (1 / 2)).name := by
  let same := Lifted.halfTurn_compose source.positive
  let total := full.cast same.symm
  have addition := (composeFromQuarters actual actual total form diagonal quarters periodProgram period_original).2
  have doubled : NamedEquivalent (CoherentNamed.add actual.reading actual.reading).name full.reading.name :=
    Eq.ndrec (motive := fun reading : CoherentNamed => NamedEquivalent
      (CoherentNamed.add actual.reading actual.reading).name reading.name) addition (full.cast_reading same.symm)
  let two := CoherentNamed.Coherence.exact (2 : Canonical)
  let half := CoherentNamed.Coherence.exact (1 / 2 : Canonical)
  have left : NamedEquivalent (CoherentNamed.mul two actual.reading).name (CoherentNamed.Coherence.exact 1).name :=
    (Mul.coherentMul_two_left actual.reading).trans
      (doubled.trans (integer_reading form diagonal quarters periodProgram period_original 1 full))
  have right : NamedEquivalent (CoherentNamed.mul two half).name (CoherentNamed.Coherence.exact 1).name :=
    Eq.ndrec (motive := fun scalar : Canonical => NamedEquivalent
      (CoherentNamed.mul two half).name (CoherentNamed.Coherence.exact scalar).name)
      (Arithmetic.exact_mul 2 (1 / 2)) (show (2 : Canonical) * (1 / 2) = 1 by decide)
  exact Division.Cancellation.coherentMul_cancel_left two actual.reading half
    (exactApart 2 (by decide)) (left.trans right.symm)

end SignedProduction

/-- A genuine open physical reading normalizes to the same independently scanned canonical turn.

The original programme Observation, its paid quotient, both canonical
endpoint quotients and the motion observation remain operands. Actual
quarter composition supplies the phase relation; the original scanner's
cut identity supplies its signed integer. No normalized source or output
comparison is an input.
-/
def normalized_reading {edge : PolynomialEdge}
    (scan : Path.Winding.Comparison edge parameter)
    (first : TurnObservation source (Lifted.positiveTurn source.positive scan.traversal.initial.direction)
      comparison outputs period denominator)
    (motion : TurnObservation source scan.traversal.turn comparison outputs period denominator)
    (product : TurnObservation source
      (Lifted.compose (Lifted.positiveTurn source.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs period denominator)
    (program : RefinementProgram) (observation : program.Observation)
    (quotient : Division.Prepared.Quotient observation.output comparison.first)
    (reading : Endpoint.Reading observation.output first.endpoint.1 product.endpoint.1 period.1
      scan.traversal.crossings)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = source.periodProgram) :
    NamedEquivalent quotient.output.name motion.reading.name := by
  let difference := Coherent.Additive.subtractName product.quotient.output first.quotient.output
  let carry := Direction.branchCarry scan.traversal.initial.direction
    (Lifted.compose (Lifted.positiveTurn source.positive scan.traversal.initial.direction)
      scan.traversal.turn).direction
  let count := CoherentNamed.Coherence.exact (scan.traversal.crossings : Canonical)
  have endpoint : (Lifted.compose (Lifted.positiveTurn source.positive scan.traversal.initial.direction)
      scan.traversal.turn).direction = scan.traversal.terminal.direction := by
    have actual := congrArg Lifted.direction scan.traversal.initial_compose_turn
    change (Lifted.compose (Lifted.positiveTurn source.positive scan.traversal.initial.direction)
      scan.traversal.turn).direction =
        Direction.multiply scan.traversal.positive scan.traversal.terminal.direction Direction.one at actual
    exact actual.trans (Direction.multiply_one scan.traversal.positive _)
  have countOriginal : scan.traversal.crossings = scan.traversal.turn.winding + carry :=
    scan.crossings_eq_winding_add_cut.trans
      (congrArg (fun value : Int => scan.traversal.turn.winding + value)
        (congrArg (Direction.branchCarry scan.traversal.initial.direction) endpoint.symm))
  let actualPeriod := Eq.ndrec (motive := fun name => NamedEquivalent name comparison.first.name)
    comparison.equivalent.symm (congrArg CoherentNamed.name first.period_output_eq.symm)
  have numerators : NamedEquivalent observation.output.name
      (CoherentNamed.add (Coherent.Additive.subtractName product.endpoint.1 first.endpoint.1)
        (CoherentNamed.mul count comparison.first)).name :=
    reading.trans (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
      (Congruence.coherentMul_respects count count period.1 comparison.first (NamedEquivalent.refl _) actualPeriod))
  have physical := Division.Prepared.Quotient.affine quotient first.quotient product.quotient
    (scan.traversal.crossings : Canonical) numerators (CoherentNamed.add difference count) rfl
  have phase := (composeFromQuarters first motion product form diagonal quarters periodProgram periodOriginal).1
  let correction := CoherentNamed.Coherence.exact (carry : Canonical)
  let winding := CoherentNamed.Coherence.exact (scan.traversal.turn.winding : Canonical)
  have scalar : (carry : Canonical) + (scan.traversal.turn.winding : Canonical) =
      (scan.traversal.crossings : Canonical) := by
    calc
      _ = (scan.traversal.turn.winding : Canonical) + (carry : Canonical) := by ring1
      _ = ((scan.traversal.turn.winding + carry : Int) : Canonical) :=
        (IntCast.add scan.traversal.turn.winding carry).symm
      _ = _ := congrArg (fun value : Int => (value : Canonical)) countOriginal.symm
  have exactCount : NamedEquivalent (CoherentNamed.add correction winding).name count.name :=
    (Arithmetic.exact_add _ _).trans (Eq.ndrec (motive := fun value : Canonical =>
      NamedEquivalent (CoherentNamed.Coherence.exact
        ((carry : Canonical) + (scan.traversal.turn.winding : Canonical))).name
        (CoherentNamed.Coherence.exact value).name) (NamedEquivalent.refl _) scalar)
  have motionReading : NamedEquivalent motion.reading.name (CoherentNamed.add difference count).name := by
    let adopted := Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent head.name (CoherentNamed.add (CoherentNamed.add difference correction) winding).name)
      (coherentAdd_respects motion.quotient.output (CoherentNamed.add difference correction)
        winding winding phase (NamedEquivalent.refl _)) motion.reading_eq.symm
    exact adopted.trans ((Add.coherentAdd_assoc difference correction winding).trans
      (coherentAdd_respects difference difference (CoherentNamed.add correction winding) count
        (NamedEquivalent.refl _) exactCount))
  exact physical.trans motionReading.symm

/-- The same paid normalized reading reconstructs the original physical output in its retained period units. -/
def physical_reading {edge : PolynomialEdge}
    (scan : Path.Winding.Comparison edge parameter)
    (first : TurnObservation source (Lifted.positiveTurn source.positive scan.traversal.initial.direction)
      comparison outputs period denominator)
    (motion : TurnObservation source scan.traversal.turn comparison outputs period denominator)
    (product : TurnObservation source
      (Lifted.compose (Lifted.positiveTurn source.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs period denominator)
    (program : RefinementProgram) (observation : program.Observation)
    (quotient : Division.Prepared.Quotient observation.output comparison.first)
    (reading : Endpoint.Reading observation.output first.endpoint.1 product.endpoint.1 period.1
      scan.traversal.crossings)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = source.periodProgram) :
    NamedEquivalent observation.output.name (CoherentNamed.mul period.1 motion.reading).name := by
  have normalized := normalized_reading scan first motion product program observation quotient reading
    form diagonal quarters periodProgram periodOriginal
  let actualPeriod := Eq.ndrec (motive := fun name => NamedEquivalent name comparison.first.name)
    comparison.equivalent.symm (congrArg CoherentNamed.name first.period_output_eq.symm)
  have denominatorPeriod : NamedEquivalent quotient.prepared.denominator.name period.1.name :=
    quotient.prepared.equivalent.symm.trans actualPeriod.symm
  exact quotient.mul_denominator.symm.trans
    ((Congruence.coherentMul_respects quotient.output motion.reading quotient.prepared.denominator period.1
      normalized denominatorPeriod).trans (Laws.coherentMul_comm motion.reading period.1))

section WordReadings

open Purelib.Approximation.Gaussian.Coherent

/-- Complete original observations of every computed suffix turn in one retained finite word.

The original motion family and word remain indices. Each cache uses the
same canonical source, quarter heads, period and paid denominator; its
signed turn is the actual sum of that suffix, including the empty suffix.
-/
abbrev Tails (source : Source parameter)
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    {Item : Type} (turns : Item → Lifted parameter) (word : List Item) :=
  DependentVector (fun index : Fin (word.length + 1) =>
    TurnObservation source (Lifted.sum source.positive turns (word.drop index.val))
      comparison outputs period denominator)

/-- Form only missing proper-tail arithmetic while consuming the supplied original observation lookups.

Recursion restricts the lookup to the same retained suffix indices, without
allocating observations. Its readback preserves the original ordered sum.
-/
private def sumFoldFromQuarters {Item : Type} (turns : Item → Lifted parameter)
    (observations : ∀ item, TurnObservation source (turns item) comparison outputs period denominator)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = source.periodProgram) :
    (word : List Item) →
    (tails : (index : Fin (word.length + 1)) →
      TurnObservation source (Lifted.sum source.positive turns (word.drop index.val))
        comparison outputs period denominator) →
    (whole : CoherentNamed) ×
      {_compared : NamedEquivalent whole.name (tails 0).reading.name //
        whole = Additive.Sum.sumList (word.map (fun item => (observations item).reading))}
  | [], tails =>
    ⟨CoherentNamed.Coherence.exact 0,
      ⟨(zero_reading form diagonal quarters periodProgram periodOriginal (tails 0)).symm, rfl⟩⟩
  | item :: word, tails =>
    let current := observations item
    let later := fun index : Fin (word.length + 1) => tails index.succ
    let retained := sumFoldFromQuarters turns observations form diagonal quarters periodProgram periodOriginal
      word later
    let whole := CoherentNamed.add current.reading retained.1
    let paid := (coherentAdd_respects current.reading current.reading
      retained.1 (later 0).reading (NamedEquivalent.refl _) retained.2.val).trans
        (composeFromQuarters current (later 0) (tails 0)
          form diagonal quarters periodProgram periodOriginal).2
    ⟨whole, ⟨paid, congrArg (CoherentNamed.add current.reading) retained.2.property⟩⟩

/-- Genuine quarter composition pays an original finite whole from its retained motion and suffix observations.

The ordered word may repeat occurrences. Both every motion observation
and every suffix observation are supplied completed caches. The original
whole head is adopted by its literal fold equation; only missing proper-tail
arithmetic and comparison controllers are constructed. No programme,
observation, quotient or geometric path is rebuilt.
-/
def sumFromQuarters {Item : Type} (turns : Item → Lifted parameter)
    (observations : ∀ item, TurnObservation source (turns item) comparison outputs period denominator)
    (word : List Item) (tails : Tails source comparison outputs period denominator turns word)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = source.periodProgram)
    (whole : CoherentNamed)
    (wholeOriginal : whole = Additive.Sum.sumList (word.map (fun item => (observations item).reading))) :
    NamedEquivalent whole.name (tails.get 0).reading.name := by
  cases word with
  | nil =>
    cases wholeOriginal
    exact (zero_reading form diagonal quarters periodProgram periodOriginal (tails.get 0)).symm
  | cons item word =>
    let current := observations item
    let later := fun index : Fin (word.length + 1) => tails.get index.succ
    let retained := sumFoldFromQuarters turns observations form diagonal quarters periodProgram periodOriginal
      word later
    have original : whole = CoherentNamed.add current.reading retained.1 :=
      wholeOriginal.trans (congrArg (CoherentNamed.add current.reading) retained.2.property).symm
    have paid := (coherentAdd_respects current.reading current.reading
      retained.1 (later 0).reading (NamedEquivalent.refl _) retained.2.val).trans
        (composeFromQuarters current (later 0) (tails.get 0)
          form diagonal quarters periodProgram periodOriginal).2
    exact Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent head.name (tails.get 0).reading.name) paid original.symm

/-- An independently proved integer lifted charge determines the same original whole's normalized source reading.

The charge concerns the original finite motion word, retaining its signed
winding rather than only its direction. Genuine finite source composition
and the retained whole observation supply the integer reading; no desired
source, period or normalized output comparison is an input.
-/
def sum_integer_reading {Item : Type} (turns : Item → Lifted parameter)
    (observations : ∀ item, TurnObservation source (turns item) comparison outputs period denominator)
    (word : List Item) (tails : Tails source comparison outputs period denominator turns word)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = source.periodProgram)
    (whole : CoherentNamed)
    (wholeOriginal : whole = Additive.Sum.sumList (word.map (fun item => (observations item).reading)))
    (count : Int) (charge : Lifted.sum source.positive turns word = Lifted.integerTurns source.positive count) :
    NamedEquivalent whole.name (CoherentNamed.Coherence.exact (count : Canonical)).name := by
  let actual := (tails.get 0).cast charge
  have counted := integer_reading form diagonal quarters periodProgram periodOriginal count actual
  have retained : NamedEquivalent (tails.get 0).reading.name
      (CoherentNamed.Coherence.exact (count : Canonical)).name :=
    Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent head.name (CoherentNamed.Coherence.exact (count : Canonical)).name)
      counted ((tails.get 0).cast_reading charge)
  exact (sumFromQuarters turns observations word tails form diagonal quarters periodProgram periodOriginal
    whole wholeOriginal).trans retained

end WordReadings

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation
