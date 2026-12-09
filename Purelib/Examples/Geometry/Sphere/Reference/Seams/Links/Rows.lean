module

import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Topology.Surface.Triangulation.Preparation

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.LinearAlgebra.Coordinates2.Matrix

import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

public import Purelib.Examples.Geometry.Sphere.Reference

/-!
# Retained reference-link rows and weighted source meanings

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning
open Realization.Refinement renaming Sources → SignedSources
open Realization renaming Sources → OriginalSources
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- One signed occurrence retains its complete original leaf and bounded source row.

Its selected segment and source are the existing supplied caches. The
programme and head are those of the actual observed orientation, while
the complete affine source and original lifted turn remain explicit.
-/
@[expose] public def OriginalRow (program : RefinementProgram) (head : CoherentNamed) : Prop :=
  ∃ negative : Bool, ∃ Item : Type, ∃ turns : Item → Lifted 1,
    ∃ base : Direction 1, ∃ entries : List Item,
    ∃ original : Realization common.positive turns base entries,
    ∃ actual : SignedSources.Original negative original, ∃ index : actual.Index,
      program = actual.program index ∧ head = actual.head index ∧
      (OriginalSources.segment original actual.sources index.1).curve =
        OriginalSources.curve original actual.sources index.1 ∧
      (OriginalSources.segment original actual.sources index.1).curve =
        Line.segment (Turning.point (Realization.segment original index.1).1)
          (Turning.point (Realization.segment original index.1).2.product) ∧
      (OriginalSources.segment original actual.sources index.1).comparison.traversal.turn =
        turns (entries[index.1.val]'index.1.isLt)

/-- A retained leaf supplies that exact original row, with its own full curve and independently checked lift. -/
private theorem original_row {Item : Type} {turns : Item → Lifted 1} {base : Direction 1}
    {entries : List Item} {original : Realization common.positive turns base entries} {negative : Bool}
    (actual : SignedSources.Original negative original) (index : actual.Index) :
    OriginalRow (actual.program index) (actual.head index) := by
  refine ⟨negative, Item, turns, base, entries, original, actual, index, rfl, rfl,
    OriginalSources.segment_curve original actual.sources index.1, ?_, ?_⟩
  · exact Segment.Sources.curve_original (OriginalSources.segment original actual.sources index.1)
  · exact (Segment.Sources.readings (OriginalSources.segment original actual.sources index.1)).2.1.trans
      (Realization.segment original index.1).2.turn_eq

/-- Every original signed tree occurrence projects its own retained complete affine source row.

Induction follows the supplied path and its actual sum occurrence index.
Backward and reversed leaves keep their original orientation and their
already completed backward observations; no word or programme is replayed.
-/
private theorem row_source : {negative : Bool} →
    {first last : Direction 1} → {vertices : List Canonical} →
    (path : Realization.Refinement common.positive first last vertices) →
    {firstAnchor : Diamond.Source.Endpoint.Observation Realized.Canonical.canonical
      Realized.Canonical.canonicalFolds first} →
    {lastAnchor : Diamond.Source.Endpoint.Observation Realized.Canonical.canonical
      Realized.Canonical.canonicalFolds last} →
    (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds negative
      path firstAnchor lastAnchor) → (index : SignedSources.Index path actual) →
      OriginalRow (SignedSources.program path actual index) (SignedSources.head path actual index)
  | _, _, _, _, .empty _, _, _, actual, index => original_row actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => original_row actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => original_row actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl selected => row_source (negative := negative) left ⟨actual.data.2.1⟩ selected
      | .inr selected => row_source (negative := negative) right ⟨actual.data.2.2⟩ selected
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      row_source (negative := !negative) original ⟨actual.data⟩ index

/-- Each canonical-link occurrence retains its based segment and complete oriented source row. -/
private theorem canonical_row (vertex : Fin 6)
    (index : SignedSources.Index (interior vertex).1.val.2.1.2 (interior vertex).2.leftSources) :
    OriginalRow (SignedSources.program (interior vertex).1.val.2.1.2 (interior vertex).2.leftSources index)
      (SignedSources.head (interior vertex).1.val.2.1.2 (interior vertex).2.leftSources index) :=
  row_source _ (interior vertex).2.leftSources index

/-- Each filled-link occurrence retains its separate actual segment and complete source row. -/
private theorem filled_row (vertex : Fin 6)
    (index : SignedSources.Index (interior vertex).1.val.1.2 (interior vertex).2.rightSources) :
    OriginalRow (SignedSources.program (interior vertex).1.val.1.2 (interior vertex).2.rightSources index)
      (SignedSources.head (interior vertex).1.val.1.2 (interior vertex).2.rightSources index) :=
  row_source _ (interior vertex).2.rightSources index

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Polygon.Turning (Realization Segment)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings

/-- Curve-index adoption preserves the same actual angular coefficient and formal differential. -/
private theorem curve_adoption_coefficient {curve target : RationalCurve}
    (prepared : Prepared curve 0 1) (same : curve = target) (time : Rational) :
    (prepared.cast same).turningCoefficient 1 time = prepared.turningCoefficient 1 time := by
  cases same
  rfl

/-- Curve-index adoption preserves the same actual position pair. -/
private theorem curve_adoption_position {curve target : RationalCurve}
    (prepared : Prepared curve 0 1) (same : curve = target) (time : Rational) :
    (prepared.cast same).position 1 time = prepared.position 1 time := by
  cases same
  rfl

/-- The same retained east canonical curve has its original complete affine endpoint presentation. -/
public theorem east_curve : Realized.Canonical.canonical.curves 0 =
    Line.segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ := by
  rewrite [Realized.Canonical.canonical.curves_eq]
  rfl

/-- A quarter rotation preserves the original normalized pair without a new normalization cache. -/
private theorem imaginary_product_value (base : Direction 1) :
    (Direction.multiply common.positive base Direction.imaginary).value =
      base.value * (⟨0, 1⟩ : Pair Rational 1) := by
  have product : base.value * (⟨0, 1⟩ : Pair Rational 1) =
      -(⟨base.value.im, base.value.re⟩ : Pair Rational 1).conjugate := by
    apply Pair.ext
    · change base.value.re * 0 - 1 * base.value.im * 1 = -base.value.im
      ring1
    · change base.value.re * 1 + base.value.im * 0 = -(-base.value.re)
      ring1
  have length : (base.value * (⟨0, 1⟩ : Pair Rational 1)).l1Norm = 1 := by
    rewrite [product, Pair.l1Norm_neg, Pair.l1Norm_conjugate]
    change Fraction.abs base.value.im + Fraction.abs base.value.re = 1
    exact (show Fraction.abs base.value.im + Fraction.abs base.value.re =
      Fraction.abs base.value.re + Fraction.abs base.value.im by ring1).trans base.normalized
  change Pair.scale (base.value * (⟨0, 1⟩ : Pair Rational 1)).l1Norm⁻¹
    (base.value * (⟨0, 1⟩ : Pair Rational 1)) = _
  rewrite [length, (by decide : (1 : Rational)⁻¹ = 1), Pair.scale_one]
  rfl

/-- A true radial reference corner retains its original imaginary corner phase. -/
private theorem right_angle_phase (corner : Corner Octahedron.owner) (right : corner.position = 0) :
    (common.corner corner).direction = Direction.imaginary := by
  rewrite [Integers.corner_turn corner]
  change Integers.cornerPhase corner.position = Direction.imaginary
  rewrite [right]
  rfl

/-- The actual based right-angle source reads the same old canonical quarter coefficient.

Both preparations are the supplied complete original caches. The true
corner phase and retained product endpoint give the fixed pair action;
the source and target formal differential banks derive its coefficient.
-/
private theorem right_angle_coefficient (corner : Corner Octahedron.owner) (right : corner.position = 0)
    {base : Direction 1} (segment : Segment base (common.corner corner))
    (actual : Segment.Sources segment) (time : Rational) :
    actual.prepared.turningCoefficient 1 time =
      (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1 time := by
  let source := (Realized.Canonical.canonical.preparations.get 0).cast east_curve
  let target := actual.prepared.cast actual.curve_original
  have first : (⟨(Turning.point base).re, (Turning.point base).im⟩ : Pair Rational 1) =
      base.value * ⟨1, 0⟩ := by
    apply Pair.ext
    · change base.value.re = base.value.re * 1 - 1 * base.value.im * 0
      ring1
    · change base.value.im = base.value.re * 0 + base.value.im * 1
      ring1
  have product := congrArg Direction.value (segment.product_eq.trans
    (congrArg (Direction.multiply common.positive base) (right_angle_phase corner right)))
  have last : (⟨(Turning.point segment.product).re, (Turning.point segment.product).im⟩ : Pair Rational 1) =
      base.value * ⟨0, 1⟩ := product.trans (imaginary_product_value base)
  have nonzero : source.position 1 ((0 : Rational) + (1 - 0) * time) ≠ 0 := by
    have unit : (0 : Rational) + (1 - 0) * time = time := by ring1
    rewrite [unit]
    exact (curve_adoption_position _ east_curve time).symm ▸
      ReferenceHalves.Coefficients.canonical_nonzero 0 time
  have actualCoefficient := Line.segment_product_coefficient
    (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ (Turning.point base) (Turning.point segment.product) source target
    base.value first last common.positive base.nonzero time nonzero
  exact (curve_adoption_coefficient actual.prepared actual.curve_original time).symm.trans
    (actualCoefficient.trans (curve_adoption_coefficient _ east_curve time))

/-- The same retained canonical programme admits each actual based right-angle preparation. -/
private theorem right_angle_admitted (corner : Corner Octahedron.owner) (right : corner.position = 0)
    {base : Direction 1} (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment) :
    (Realized.Canonical.canonical.programs 0).Admits (actual.prepared.turningCoefficient 1) :=
  (Realized.Canonical.canonical.admitted 0).congr
    (fun time _ _ => (right_angle_coefficient corner right segment actual time).symm)

/-- Every retained original radial-corner row consumes its same supplied complete segment source. -/
private theorem retained_right_angle {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (index : Fin entries.length)
    (right : (entries[index.val]'index.isLt).position = 0) :
    (Realized.Canonical.canonical.programs 0).Admits
      ((OriginalSources.segment original sources index).prepared.turningCoefficient 1) :=
  right_angle_admitted (entries[index.val]'index.isLt) right (Realization.segment original index).2
    (OriginalSources.segment original sources index)

open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The actual right or half-right reference angle selects its true east-quarter endpoint. -/
public abbrev endpoint (side : Fin 3) : Rational := if side.val = 0 then 1 else 1 / 2

/-- The original corner phase retains its same pair as a Gaussian coordinate. -/
public abbrev phasePoint (side : Fin 3) : Canonical :=
  ⟨(Integers.cornerPhase side).value.re, (Integers.cornerPhase side).value.im⟩

/-- The true based terminal normalization reads its original pair's single positive reciprocal norm. -/
public abbrev terminalWeight (base : Direction 1) (side : Fin 3) : Rational :=
  (base.value * (Integers.cornerPhase side).value).l1Norm⁻¹

/-- Each actual corner has the genuine positive endpoint normalization weight. -/
public theorem terminalWeight_positive (base : Direction 1) (side : Fin 3) :
    0 < terminalWeight base side :=
  Order.Field.inv_pos_direct ((base.value * (Integers.cornerPhase side).value).l1Norm_pos
    (Pair.mul_ne_zero_of_pos_parameter common.positive _ _ base.nonzero (Integers.cornerPhase side).nonzero))

/-- The original canonical quarter reads the same actual local corner phase at its selected endpoint. -/
private theorem phase_endpoint (side : Fin 3) :
    (Line.segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point (endpoint side) = phasePoint side := by
  rewrite [Line.segment_point]
  exact (by decide : ∀ side : Fin 3,
    (⟨1 + endpoint side * (0 - 1), 0 + endpoint side * (1 - 0)⟩ : Canonical) = phasePoint side) side

/-- The genuinely missing unrotated line uses the actual based endpoint weight. -/
public abbrev referenceLine (base : Direction 1) (side : Fin 3) : RationalCurve :=
  Line.segment (⟨1, 0⟩ : Canonical)
    ⟨terminalWeight base side * (phasePoint side).re, terminalWeight base side * (phasePoint side).im⟩

/-- Both original phase components supply a strictly positive reference imaginary endpoint. -/
private theorem reference_imaginary_positive (base : Direction 1) (side : Fin 3) :
    0 < terminalWeight base side * (phasePoint side).im :=
  Order.Arithmetic.mul_pos_direct (terminalWeight_positive base side)
    ((by decide : ∀ side : Fin 3, (0 : Rational) < (phasePoint side).im) side)

/-- The actual unrotated weighted reference line excludes zero at every rational parameter. -/
private theorem reference_nonzero (base : Direction 1) (side : Fin 3)
    (prepared : Prepared (referenceLine base side) 0 1) (time : Rational) : prepared.position 1 time ≠ 0 := by
  intro zero
  have vertical := congrArg (fun pair : Pair Rational 1 => pair.im) zero
  change ((referenceLine base side).point time).im = 0 at vertical
  dsimp only [referenceLine] at vertical
  rewrite [Line.segment_point] at vertical
  have product : time * (terminalWeight base side * (phasePoint side).im) = 0 := by
    exact (show time * (terminalWeight base side * (phasePoint side).im) =
      0 + time * (terminalWeight base side * (phasePoint side).im - 0) by ring1).trans vertical
  have stopped : time = 0 := Field.mul_right_cancel_of_ne
    (reference_imaginary_positive base side).ne'
    (product.trans (show (0 : Rational) = 0 *
      (terminalWeight base side * (phasePoint side).im) by ring1))
  have horizontal := congrArg (fun pair : Pair Rational 1 => pair.re) zero
  change ((referenceLine base side).point time).re = 0 at horizontal
  dsimp only [referenceLine] at horizontal
  rewrite [Line.segment_point, stopped] at horizontal
  exact (by decide : (1 : Rational) ≠ 0)
    ((show (1 : Rational) = 1 + 0 * (terminalWeight base side * (phasePoint side).re - 1) by ring1).trans
      horizontal)

/-- The same original corner product is the actual fixed factor times its weighted reference endpoint. -/
public theorem product_endpoint (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) :
    (⟨(Turning.point segment.product).re, (Turning.point segment.product).im⟩ : Pair Rational 1) =
      base.value * ⟨terminalWeight base corner.position * (phasePoint corner.position).re,
        terminalWeight base corner.position * (phasePoint corner.position).im⟩ := by
  have phase : (common.corner corner).direction = Integers.cornerPhase corner.position :=
    congrArg Lifted.direction (Integers.corner_turn corner)
  have product := congrArg Direction.value (segment.product_eq.trans
    (congrArg (Direction.multiply common.positive base) phase))
  change segment.product.value = _
  apply product.trans
  change Pair.scale (terminalWeight base corner.position)
    (base.value * (Integers.cornerPhase corner.position).value) = _
  apply Pair.ext
  · change _ * (_ * _ - 1 * _ * _) = _ * (_ * _) - 1 * _ * (_ * _)
    ring1
  · change _ * (_ * _ + _ * _) = _ * (_ * _) + _ * (_ * _)
    ring1

/-- The actual based reference source has its genuine weighted canonical-half coefficient.

The supplied unrotated preparation is a missing formal view, while the
physical preparation and differential remain the original retained source.
The true terminal norm, fixed base action and positive corner phase derive
the endpoint equations. The existing weighted-subsegment law supplies the
rational parameter chain; no source, integral, count or desired comparison
is a premise.
-/
private theorem based_coefficient (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (matrix : Matrix2 Rational) (matrixOriginal : matrix = Parameter.endpointWeights 1
      (terminalWeight base corner.position)) (time : Rational)
    (defined : Parameter.denominator matrix time ≠ 0) :
    actual.prepared.turningCoefficient 1 time =
      (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
        ((0 : Rational) + (endpoint corner.position - 0) * Parameter.value matrix time) *
        (⟨(endpoint corner.position - 0) * Parameter.derivative matrix time, 0⟩ : Canonical) := by
  let target := actual.prepared.cast actual.curve_original
  let source := (Realized.Canonical.canonical.preparations.get 0).cast east_curve
  have first : (⟨(Turning.point base).re, (Turning.point base).im⟩ : Pair Rational 1) =
      base.value * ⟨1, 0⟩ := by
    apply Pair.ext
    · change base.value.re = base.value.re * 1 - 1 * base.value.im * 0
      ring1
    · change base.value.im = base.value.re * 0 + base.value.im * 1
      ring1
  have unit (x : Rational) : (0 : Rational) + (1 - 0) * x = x := by ring1
  have referenceNonzero : reference.position 1 ((0 : Rational) + (1 - 0) * time) ≠ 0 := by
    rewrite [unit]
    exact reference_nonzero base corner.position reference time
  have factor := Line.segment_product_coefficient
    (⟨1, 0⟩ : Canonical)
    ⟨terminalWeight base corner.position * (phasePoint corner.position).re,
      terminalWeight base corner.position * (phasePoint corner.position).im⟩
    (Turning.point base) (Turning.point segment.product) reference target
    base.value first (product_endpoint corner segment) common.positive base.nonzero time referenceNonzero
  have initial : (⟨1, 0⟩ : Canonical) =
      ⟨1 * ((Line.segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point 0).re,
        1 * ((Line.segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point 0).im⟩ := by decide
  have terminal : (⟨terminalWeight base corner.position * (phasePoint corner.position).re,
      terminalWeight base corner.position * (phasePoint corner.position).im⟩ : Canonical) =
      ⟨terminalWeight base corner.position *
        ((Line.segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point (endpoint corner.position)).re,
        terminalWeight base corner.position *
        ((Line.segment (⟨1, 0⟩ : Canonical) ⟨0, 1⟩).point (endpoint corner.position)).im⟩ := by
    rewrite [phase_endpoint]
    rfl
  have sourceNonzero : source.position 1
      (0 + (endpoint corner.position - 0) * Parameter.value matrix time) ≠ 0 := by
    exact (curve_adoption_position _ east_curve _).symm ▸ ReferenceHalves.Coefficients.canonical_nonzero 0 _
  have weighted := Line.weighted_subsegment_coefficient
    (⟨1, 0⟩ : Canonical) ⟨0, 1⟩ (⟨1, 0⟩ : Canonical)
    ⟨terminalWeight base corner.position * (phasePoint corner.position).re,
      terminalWeight base corner.position * (phasePoint corner.position).im⟩
    0 (endpoint corner.position) 1 (terminalWeight base corner.position) source reference
    initial terminal matrix matrixOriginal common.positive time defined sourceNonzero
  exact (curve_adoption_coefficient actual.prepared actual.curve_original time).symm.trans
    (factor.trans (weighted.trans (congrArg
      (fun coefficient : Canonical => coefficient *
        (⟨(endpoint corner.position - 0) * Parameter.derivative matrix time, 0⟩ : Canonical))
      (curve_adoption_coefficient _ east_curve _))))

/-- A retained physical interval keeps its true affine parameter tangent in the based-source map. -/
public theorem based_interval_coefficient (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (matrix : Matrix2 Rational) (matrixOriginal : matrix = Parameter.endpointWeights 1
      (terminalWeight base corner.position)) {first last : Rational}
    (piece : Prepared actual.curve first last) (time : Rational)
    (defined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0) :
    piece.turningCoefficient 1 time =
      (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
        ((0 : Rational) + (endpoint corner.position - 0) *
          Parameter.value matrix (first + (last - first) * time)) *
        (⟨((endpoint corner.position - 0) * Parameter.derivative matrix (first + (last - first) * time)) *
          (last - first), 0⟩ : Canonical) := by
  have unit (x : Rational) : (0 : Rational) + (1 - 0) * x = x := by ring1
  have adopted := piece.turningCoefficient_congr
    (actual.prepared.restrict (0 + (1 - 0) * first) (0 + (1 - 0) * last))
    rfl (unit first).symm (unit last).symm 1 time
  have chain := actual.prepared.turningCoefficient_restrict first last 1 time
  have based := based_coefficient corner segment actual reference matrix matrixOriginal
    (first + (last - first) * time) defined
  have combine (coefficient : Canonical) (a b : Rational) :
      (coefficient * (⟨a, 0⟩ : Canonical)) * ⟨b, 0⟩ = coefficient * ⟨a * b, 0⟩ := by
    apply Canonical.ext
    all_goals
      simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]
      ring1
  exact (adopted.trans chain).trans
    ((congrArg (fun coefficient : Canonical => coefficient * (⟨last - first, 0⟩ : Canonical)) based).trans
      (combine _ _ _))

/-- The same original radial cell bounds keep its actual affine parameter inside the physical unit side. -/
private theorem physical_cell_inside {base : Direction 1} {turn : Lifted 1} {segment : Segment base turn}
    (actual : Segment.Sources segment) (entry : Fin actual.partition.count)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let cell := Line.Radial.cellAt actual.partition entry
    0 ≤ cell.lower + (cell.upper - cell.lower) * time ∧
      cell.lower + (cell.upper - cell.lower) * time ≤ 1 := by
  let cell := Line.Radial.cellAt actual.partition entry
  have bounds := actual.partition.interval_bounds (Line.Radial.cellAt_mem actual.partition entry)
  have first : 0 ≤ cell.lower ∧ cell.lower ≤ 1 := ⟨bounds.1, cell.ordered.le.trans bounds.2⟩
  have last : 0 ≤ cell.upper ∧ cell.upper ≤ 1 := ⟨bounds.1.trans cell.ordered.le, bounds.2⟩
  have bounded := Purelib.Geometry.Rational.Box.coordinate_between first last ⟨lower, upper⟩
  have same : cell.lower + (cell.upper - cell.lower) * time =
      cell.lower + time * (cell.upper - cell.lower) := by ring1
  exact ⟨same.symm ▸ bounded.1, same.symm ▸ bounded.2⟩

/-- Each original stored radial programme admits its true weighted canonical-half pullback coefficient.

The actual cell programme, formal preparation and partition are those of
the retained based source. Its original admission and interval bounds,
the genuine positive terminal normalization and both whole differentials
derive this source-level map without a count or output premise.
-/
private theorem based_cell_admitted (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (matrix : Matrix2 Rational) (matrixOriginal : matrix = Parameter.endpointWeights 1
      (terminalWeight base corner.position)) (entry : Fin actual.partition.count) :
    (Line.Radial.CellPrograms.program actual.cells entry).Admits (fun time =>
      let cell := Line.Radial.cellAt actual.partition entry
      let parameter := cell.lower + (cell.upper - cell.lower) * time
      (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
        ((0 : Rational) + (endpoint corner.position - 0) * Parameter.value matrix parameter) *
        (⟨((endpoint corner.position - 0) * Parameter.derivative matrix parameter) *
          (cell.upper - cell.lower), 0⟩ : Canonical)) := by
  apply (actual.admitted entry).congr
  intro time lower upper
  let cell := Line.Radial.cellAt actual.partition entry
  let parameter := cell.lower + (cell.upper - cell.lower) * time
  have positive := Parameter.endpointWeights_positive 1 (terminalWeight base corner.position)
    parameter (by decide) (terminalWeight_positive base corner.position)
    (physical_cell_inside actual entry time lower upper)
  have same := congrArg (fun value : Matrix2 Rational => Parameter.denominator value parameter) matrixOriginal
  have defined : Parameter.denominator matrix parameter ≠ 0 := (positive.trans_eq same.symm).ne'
  exact based_interval_coefficient corner segment actual reference matrix matrixOriginal
    (Line.Radial.CellPrograms.physical actual.cells entry) time defined

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows.Weights

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning (Realization Segment)
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Sources → OriginalSources
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings
open ReferenceHalves.Sources renaming programs → halfPrograms
open ReferenceHalves.Incidence

/-- Select the same completed whole-quarter or first-half programme for the original positive corner size. -/
private def sourceProgram (side : Fin 3) : RefinementProgram :=
  if side.val = 0 then Realized.Canonical.canonical.programs 0 else halfPrograms 0 (halfIndex 0)

/-- Select the corresponding already completed head without evaluating an output factory. -/
@[expose] public def sourceHead (side : Fin 3) : CoherentNamed :=
  if side.val = 0 then Realized.Canonical.canonicalHeads 0 else ReferenceHalves.Sources.heads 0 (halfIndex 0)

/-- The selected original head retains the complete programme output equation. -/
private theorem sourceHead_original (side : Fin 3) : (sourceHead side) = (sourceProgram side).output := by
  dsimp only [sourceHead, sourceProgram]
  split
  · exact vectorOfFn_apply _ 0
  · exact ReferenceHalves.Sources.heads_original 0 (halfIndex 0)

/-- The retained whole or half programme admits the actual normalized original canonical coefficient. -/
private theorem source_admitted (side : Fin 3) : (sourceProgram side).Admits (fun time =>
    (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
      ((0 : Rational) + (endpoint side - 0) * time) * (⟨endpoint side - 0, 0⟩ : Canonical)) := by
  by_cases right : side.val = 0
  · rewrite [sourceProgram, ite_eq_left right]
    apply (Realized.Canonical.canonical.admitted 0).congr
    intro time _ _
    have endpoint_eq : endpoint side = 1 := ite_eq_left right
    rewrite [endpoint_eq]
    have position : (0 : Rational) + (1 - 0) * time = time := by ring1
    rewrite [position]
    apply Basic.ext
    · change _ = _ * (1 - 0) - 0 * 0
      ring1
    · change 0 = _ * 0 + 0 * (1 - 0)
      ring1
  · rewrite [sourceProgram, ite_eq_right right]
    apply (ReferenceHalves.Sources.admitted 0 (halfIndex 0)).congr
    intro time _ _
    rewrite [ReferenceHalves.Sources.pieces_original]
    have lower := (half_bounds 0).1
    have upper := (half_bounds 0).2
    change (ReferenceHalves.Sources.cell (halfIndex 0)).lower = 0 at lower
    change (ReferenceHalves.Sources.cell (halfIndex 0)).upper = 1 / 2 at upper
    rewrite [lower, upper]
    have zero : (0 : Rational) + (1 - 0) * 0 = 0 := by ring1
    have half : (0 : Rational) + (1 - 0) * (1 / 2) = 1 / 2 := by ring1
    have original := (Realized.Canonical.canonical.preparations.get 0).turningCoefficient_restrict
      0 (1 / 2) 1 time
    rewrite [zero, half] at original
    have endpoint_eq : endpoint side = 1 / 2 := ite_eq_right right
    rewrite [endpoint_eq]
    exact original

/-- The actual supplied endpoint-weight matrix has its same genuine positive whole-unit floor. -/
private theorem matrix_floor (base : Direction 1) (side : Fin 3)
    (matrix : Matrix2 Rational) (matrixOriginal : matrix = Parameter.endpointWeights 1 (terminalWeight base side))
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    min 1 (terminalWeight base side) ≤ Parameter.denominator matrix time := by
  rewrite [matrixOriginal]
  exact Parameter.endpointWeights_floor 1 (terminalWeight base side) time inside

/-- The actual bounded partition cell has both original endpoint bounds in the closed unit interval. -/
private theorem cell_bounds {base : Direction 1} {turn : Lifted 1} {segment : Segment base turn}
    (actual : Segment.Sources segment) (index : Fin actual.partition.count) :
    (0 ≤ (Line.Radial.cellAt actual.partition index).lower ∧
      (Line.Radial.cellAt actual.partition index).lower ≤ 1) ∧
    (0 ≤ (Line.Radial.cellAt actual.partition index).upper ∧
      (Line.Radial.cellAt actual.partition index).upper ≤ 1) := by
  let cell := Line.Radial.cellAt actual.partition index
  have bounds := actual.partition.interval_bounds (Line.Radial.cellAt_mem actual.partition index)
  exact ⟨⟨bounds.1, cell.ordered.le.trans bounds.2⟩,
    ⟨bounds.1.trans cell.ordered.le, bounds.2⟩⟩

/-- The same actual restricted matrix retains the original based row's denominator floor at every parameter. -/
private theorem restricted_floor (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Parameter.endpointWeights 1 (terminalWeight base corner.position))
    (restricted : Fin actual.partition.count → Matrix2 Rational)
    (restrictedOriginal : ∀ index, restricted index = Parameter.restrict matrix
      (Line.Radial.cellAt actual.partition index).lower (Line.Radial.cellAt actual.partition index).upper)
    (index : Fin actual.partition.count) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    min 1 (terminalWeight base corner.position) ≤ Parameter.denominator (restricted index) time := by
  rewrite [restrictedOriginal]
  exact Parameter.restrict_floor_le matrix _ _ _ time
    (matrix_floor base corner.position matrix matrixOriginal _ (cell_bounds actual index).1)
    (matrix_floor base corner.position matrix matrixOriginal _ (cell_bounds actual index).2) inside

/-- Each actual saved cell programme admits the same retained restricted homography coefficient. -/
private theorem restricted_admitted (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Parameter.endpointWeights 1 (terminalWeight base corner.position))
    (restricted : Fin actual.partition.count → Matrix2 Rational)
    (restrictedOriginal : ∀ index, restricted index = Parameter.restrict matrix
      (Line.Radial.cellAt actual.partition index).lower (Line.Radial.cellAt actual.partition index).upper)
    (index : Fin actual.partition.count) :
    (CellPrograms.program actual.cells index).Admits (fun time =>
      ((fun x => (Realized.Canonical.canonical.preparations.get 0).turningCoefficient 1
        ((0 : Rational) + (endpoint corner.position - 0) * x) *
        (⟨endpoint corner.position - 0, 0⟩ : Canonical)) (Parameter.value (restricted index) time)) *
      (⟨Parameter.derivative (restricted index) time, 0⟩ : Canonical)) := by
  apply (based_cell_admitted corner segment actual reference matrix matrixOriginal index).congr
  intro time _ _
  rewrite [restrictedOriginal, Parameter.restrict_value, Parameter.restrict_derivative]
  apply Basic.ext
  · change _ * (_ * _) - 0 * 0 = (_ * _ - 0 * 0) * (_ * _) - ( _ * 0 + 0 * _) * 0
    ring1
  · change _ * 0 + 0 * _ = (_ * _ - 0 * 0) * 0 + (_ * 0 + 0 * _) * (_ * _)
    ring1

/-- The original saved radial-cell heads compare with their actual canonical half through the finite chain FTC.

The source head, all physical programmes and heads, both whole folds and
the missing restricted-matrix/bound table are supplied complete caches.
Actual endpoint weights, formal coefficient admissions and partition
incidence derive the comparison; neither a count nor an output relation
is assumed.
-/
private def row_meaning (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (reference : Prepared (referenceLine base corner.position) 0 1)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Parameter.endpointWeights 1 (terminalWeight base corner.position))
    (data : Fin actual.partition.count → Matrix2 Rational × Rational × Rational)
    (restrictedOriginal : ∀ index, (data index).1 = Parameter.restrict matrix
      (Line.Radial.cellAt actual.partition index).lower (Line.Radial.cellAt actual.partition index).upper)
    (tangentOriginal : ∀ index, (data index).2.1 = (data index).1.determinant ^ 2 /
      (min 1 (terminalWeight base corner.position)) ^ 4)
    (remainderOriginal : ∀ index, (data index).2.2 = ((data index).1.determinant * (data index).1.c) ^ 2 /
      (min 1 (terminalWeight base corner.position)) ^ 6)
    (word : List RefinementProgram)
    (wordOriginal : word = List.ofFn (CellPrograms.program actual.cells))
    (heads : Fin actual.partition.count → CoherentNamed)
    (headsOriginal : ∀ index, heads index = (CellPrograms.program actual.cells index).output)
    (output : CoherentNamed) (outputOriginal : output = RefinementProgram.outputSum word)
    (before after : GeometricApproximation)
    (beforeOriginal : before = (sourceProgram corner.position).geometric)
    (afterOriginal : after = RefinementProgram.geometricSum word) :
    NamedEquivalent (sourceHead corner.position).name output.name := by
  have floorPositive : (0 : Rational) < min 1 (terminalWeight base corner.position) :=
    Fraction.Order.Basic.lt_min (by decide) (terminalWeight_positive base corner.position)
  have bounded (index : Fin actual.partition.count) (time : Rational)
      (inside : 0 ≤ time ∧ time ≤ 1) :
      min 1 (terminalWeight base corner.position) ≤ Parameter.denominator (data index).1 time :=
    restricted_floor corner segment actual matrix matrixOriginal (fun index => (data index).1)
      restrictedOriginal index time inside
  have chain : Partition.Interval.Chain 0 1
      ((List.ofFn (fun index : Fin actual.partition.count => index)).map (fun index =>
        (⟨Parameter.value (data index).1 0, Parameter.value (data index).1 1⟩ : Partition.Interval))) := by
    rewrite [map_ofFn]
    apply Line.weighted_partition_chain 1 (terminalWeight base corner.position) matrix matrixOriginal
      (by decide) (terminalWeight_positive base corner.position) actual.partition (Line.Radial.cellAt actual.partition)
      (fun _ => rfl)
    intro index
    change (⟨Parameter.value (data index).1 0, Parameter.value (data index).1 1⟩ : Partition.Interval) = _
    apply congrArg₂ Partition.Interval.mk
    · exact (congrArg (fun value : Matrix2 Rational => Parameter.value value 0) (restrictedOriginal index)).trans
        (Parameter.restrict_endpoints matrix _ _).1
    · exact (congrArg (fun value : Matrix2 Rational => Parameter.value value 1) (restrictedOriginal index)).trans
        (Parameter.restrict_endpoints matrix _ _).2
  have inside (index : Fin actual.partition.count) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value (data index).1 time ∧ Parameter.value (data index).1 time ≤ 1 := by
    rewrite [restrictedOriginal, Parameter.restrict_value, matrixOriginal]
    exact Parameter.endpointWeights_inside 1 (terminalWeight base corner.position) _
      (by decide) (terminalWeight_positive base corner.position) (physical_cell_inside actual index time lower upper)
  have tangentNonnegative (index : Fin actual.partition.count) : (0 : Rational) ≤ (data index).2.1 := by
    rewrite [tangentOriginal]
    exact Order.Field.div_nonneg_direct (Order.Arithmetic.sq_nonneg_direct _)
      (Order.Arithmetic.pow_nonneg_direct floorPositive.le 4)
  have remainderNonnegative (index : Fin actual.partition.count) : (0 : Rational) ≤ (data index).2.2 := by
    rewrite [remainderOriginal]
    exact Order.Field.div_nonneg_direct (Order.Arithmetic.sq_nonneg_direct _)
      (Order.Arithmetic.pow_nonneg_direct floorPositive.le 6)
  have word_eq : word = (List.ofFn (fun index : Fin actual.partition.count => index)).map
      (CellPrograms.program actual.cells) := wordOriginal.trans map_ofFn.symm
  exact RefinementProgram.Admits.chain_reparameterization_output_equivalent_ofObservations
    (source_admitted corner.position) (CellPrograms.program actual.cells)
    (List.ofFn (fun index : Fin actual.partition.count => index))
    (fun index => Parameter.value (data index).1) (fun index => Parameter.derivative (data index).1)
    chain (fun index => (data index).2.1) (fun index => (data index).2.1) (fun index => (data index).2.2)
    (restricted_admitted corner segment actual reference matrix matrixOriginal
      (fun index => (data index).1) restrictedOriginal) inside tangentNonnegative remainderNonnegative
    (by
      intro index time lower upper
      rewrite [tangentOriginal]
      exact Parameter.derivative_square_le _ time _ floorPositive (bounded index time ⟨lower, upper⟩))
    (by
      intro index x y xLower xUpper yLower yUpper
      rewrite [tangentOriginal]
      exact Parameter.displacement_square_le _ x y _ floorPositive
        (bounded index x ⟨xLower, xUpper⟩) (bounded index y ⟨yLower, yUpper⟩))
    (by
      intro index x y xLower xUpper yLower yUpper
      rewrite [remainderOriginal]
      exact Parameter.remainder_square_le _ x y _ floorPositive
        (bounded index x ⟨xLower, xUpper⟩) (bounded index y ⟨yLower, yUpper⟩))
    word word_eq heads headsOriginal (sourceHead corner.position) output (sourceHead_original corner.position)
    outputOriginal before after beforeOriginal afterOriginal

/-- The first-half geometric stream is genuinely missing and is retained once for both half-sized row kinds. -/
private def firstHalfGeometric : GeometricApproximation := (halfPrograms 0 (halfIndex 0)).geometric

/-- Select the retained whole-quarter geometry or the same once-completed half geometry. -/
private def sourceGeometric (side : Fin 3) : GeometricApproximation :=
  if side.val = 0 then canonicalGeometries 0 else firstHalfGeometric

/-- The selected source geometry belongs to the same original programme as its saved head. -/
private theorem sourceGeometric_original (side : Fin 3) :
    sourceGeometric side = (sourceProgram side).geometric := by
  dsimp only [sourceGeometric, sourceProgram]
  split
  · exact vectorOfFn_apply _ 0
  · rfl

/-- The exact missing parameter table retains each restricted matrix and both true finite FTC bounds. -/
@[expose] public def ParameterData (corner : Corner Octahedron.owner) {base : Direction 1}
    {segment : Segment base (common.corner corner)} (actual : Segment.Sources segment)
    (matrix : Matrix2 Rational) :=
  {data : VectorData (Matrix2 Rational × Rational × Rational) actual.partition.count //
    ∀ index, (data index).1 = Parameter.restrict matrix
      (Line.Radial.cellAt actual.partition index).lower (Line.Radial.cellAt actual.partition index).upper ∧
      (data index).2.1 = (data index).1.determinant ^ 2 / (min 1 (terminalWeight base corner.position)) ^ 4 ∧
      (data index).2.2 = ((data index).1.determinant * (data index).1.c) ^ 2 /
        (min 1 (terminalWeight base corner.position)) ^ 6}

set_option genInjectivity false in
/-- The specification equalities retained by `RowCaches`. -/
public structure RowCachesLaws (corner : Corner Octahedron.owner) {base : Direction 1}
    {segment : Segment base (common.corner corner)} (actual : Segment.Sources segment)
    (matrix : Matrix2 Rational) (word : List RefinementProgram)
    (output : CoherentNamed) (geometric : GeometricApproximation) : Prop where
  /-- The retained matrix equals the endpoint-weight parameter matrix. -/
  matrix_eq : matrix = Parameter.endpointWeights 1 (terminalWeight base corner.position)
  /-- The retained program word equals the cell-program list of the actual source. -/
  word_eq : word = List.ofFn (CellPrograms.program actual.cells)
  /-- The retained output equals the output sum of the row program word. -/
  output_eq : output = RefinementProgram.outputSum word
  /-- The retained geometric approximation equals the geometric sum of the row program word. -/
  geometric_eq : geometric = RefinementProgram.geometricSum word

set_option genInjectivity false in
/-- The same original based source retains only its missing weighted preparation, matrices and row folds.

The actual physical cells, programmes and heads remain in their original
source. The output fold is completed from those saved heads once; no new
programme, scan, source observation or endpoint anchor is constructed.
-/
public structure RowCaches (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment) where
  /-- The prepared weighted reference line for this corner segment. -/
  prepared : Prepared (referenceLine base corner.position) 0 1
  /-- The endpoint-weight Möbius matrix for this corner segment. -/
  matrix : Matrix2 Rational
  /-- The restricted cell matrices and finite derivative bounds for each radial cell. -/
  parameterData : ParameterData corner actual matrix
  /-- The ordered list of cell refinement programs for this row. -/
  word : List RefinementProgram
  /-- The coherent output sum of the row program word. -/
  output : CoherentNamed
  /-- The geometric approximation sum of the row program word. -/
  geometric : GeometricApproximation
  /-- The retained specification equalities for the row caches. -/
  laws : RowCachesLaws corner actual matrix word output geometric

namespace RowCaches

/-- The retained matrix equals the endpoint-weight parameter matrix. -/
public theorem matrix_eq {corner : Corner Octahedron.owner} {base : Direction 1}
    {segment : Segment base (common.corner corner)} {actual : Segment.Sources segment}
    (s : RowCaches corner segment actual) :
    s.matrix = Parameter.endpointWeights 1 (terminalWeight base corner.position) :=
  s.laws.matrix_eq

/-- The retained program word equals the cell-program list of the actual source. -/
public theorem word_eq {corner : Corner Octahedron.owner} {base : Direction 1}
    {segment : Segment base (common.corner corner)} {actual : Segment.Sources segment}
    (s : RowCaches corner segment actual) :
    s.word = List.ofFn (CellPrograms.program actual.cells) :=
  s.laws.word_eq

/-- The retained output equals the output sum of the row program word. -/
public theorem output_eq {corner : Corner Octahedron.owner} {base : Direction 1}
    {segment : Segment base (common.corner corner)} {actual : Segment.Sources segment}
    (s : RowCaches corner segment actual) :
    s.output = RefinementProgram.outputSum s.word :=
  s.laws.output_eq

/-- The retained geometric approximation equals the geometric sum of the row program word. -/
public theorem geometric_eq {corner : Corner Octahedron.owner} {base : Direction 1}
    {segment : Segment base (common.corner corner)} {actual : Segment.Sources segment}
    (s : RowCaches corner segment actual) :
    s.geometric = RefinementProgram.geometricSum s.word :=
  s.laws.geometric_eq

end RowCaches

/-- Materialize the missing weighted source data once while preserving every original physical source/cache parent. -/
private def prepareRow (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment) :
    RowCaches corner segment actual := by
  let weight := terminalWeight base corner.position
  let phase := phasePoint corner.position
  let sourceCurve := Line.segment (⟨1, 0⟩ : Canonical) ⟨weight * phase.re, weight * phase.im⟩
  let reference : Prepared (referenceLine base corner.position) 0 1 := Prepared.ofCurve sourceCurve 0 1
  let matrix := Parameter.endpointWeights 1 weight
  let floor := min 1 weight
  let fourth := (floor ^ 4)⁻¹
  let sixth := (floor ^ 6)⁻¹
  let data : VectorData (Matrix2 Rational × Rational × Rational) actual.partition.count := vectorOfFn fun index =>
    let cell := Line.Radial.cellAt actual.partition index
    let restricted := Parameter.restrict matrix cell.lower cell.upper
    let determinant := restricted.determinant
    (restricted, determinant ^ 2 * fourth, (determinant * restricted.c) ^ 2 * sixth)
  have dataOriginal : ∀ index, (data index).1 = Parameter.restrict matrix
      (Line.Radial.cellAt actual.partition index).lower (Line.Radial.cellAt actual.partition index).upper ∧
      (data index).2.1 = (data index).1.determinant ^ 2 / (min 1 (terminalWeight base corner.position)) ^ 4 ∧
      (data index).2.2 = ((data index).1.determinant * (data index).1.c) ^ 2 /
        (min 1 (terminalWeight base corner.position)) ^ 6 := by
    intro index
    dsimp only [data]
    rewrite [vectorOfFn_apply]
    exact ⟨rfl, rfl, rfl⟩
  let word := List.ofFn (CellPrograms.program actual.cells)
  let output := Sum.sumList (List.ofFn (CellPrograms.head actual.cells))
  have outputOriginal : output = RefinementProgram.outputSum word :=
    RefinementProgram.outputSum_ofFn_heads _ _ (CellPrograms.head_original actual.cells)
  let geometric := RefinementProgram.geometricSum word
  exact ⟨reference, matrix, ⟨data, dataOriginal⟩, word, output, geometric,
    ⟨rfl, rfl, outputOriginal, rfl⟩⟩

/-- The completed row adopts all supplied missing caches and derives its same-head wholefold comparison. -/
private def compareRow (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (cached : RowCaches corner segment actual) :
    NamedEquivalent (sourceHead corner.position).name cached.output.name :=
  row_meaning corner segment actual cached.prepared cached.matrix cached.matrix_eq cached.parameterData.val
    (fun index => (cached.parameterData.property index).1)
    (fun index => (cached.parameterData.property index).2.1)
    (fun index => (cached.parameterData.property index).2.2)
    cached.word cached.word_eq
    (CellPrograms.head actual.cells) (CellPrograms.head_original actual.cells)
    cached.output cached.output_eq
    (sourceGeometric corner.position) cached.geometric
    (sourceGeometric_original corner.position) cached.geometric_eq

/-- The two actual retained canonical halves have their own original starting point pairs. -/
@[expose] public def halfFirst (index : Fin 2) : Canonical := if index.val = 0 then ⟨1, 0⟩ else ⟨1 / 2, 1 / 2⟩

/-- The same original halves have their actual terminal point pairs in chronological order. -/
@[expose] public def halfLast (index : Fin 2) : Canonical := if index.val = 0 then ⟨1 / 2, 1 / 2⟩ else ⟨0, 1⟩

/-- The two endpoint pairs are derived from the same old canonical curve and actual retained half-cell bounds. -/
public theorem half_endpoints (index : Fin 2) :
    halfFirst index = (Realized.Canonical.canonical.curves 0).point
      (ReferenceHalves.Sources.cell (halfIndex index)).lower ∧
    halfLast index = (Realized.Canonical.canonical.curves 0).point
      (ReferenceHalves.Sources.cell (halfIndex index)).upper := by
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases choices index with rfl | rfl
  · rewrite [(half_bounds 0).1, (half_bounds 0).2, east_curve, Line.segment_point, Line.segment_point]
    exact ⟨by decide, by decide⟩
  · rewrite [(half_bounds 1).1, (half_bounds 1).2, east_curve, Line.segment_point, Line.segment_point]
    exact ⟨by decide, by decide⟩

/-- Only the two missing normalized endpoint-line preparations are built; the old quarter/half banks stay supplied. -/
@[expose] public def halfPreparations : DependentVector (fun index : Fin 2 =>
    Prepared (Line.segment (halfFirst index) (halfLast index)) 0 1) :=
  .ofFn fun index => Prepared.ofCurve (Line.segment (halfFirst index) (halfLast index)) 0 1

/-- Both old half preparations have their actual endpoint-line coefficient from genuine formal tangent transport. -/
public theorem half_coefficient (index : Fin 2) (time : Rational) :
    (halfPreparations.get index).turningCoefficient 1 time =
      ((ReferenceHalves.Sources.pieces.get 0).get (halfIndex index)).turningCoefficient 1 time :=
  Line.segment_interval_coefficient (Realized.Canonical.canonical.curves 0) (⟨1, 0⟩ : Canonical) ⟨0, 1⟩
    east_curve (ReferenceHalves.Sources.cell (halfIndex index)).lower
    (ReferenceHalves.Sources.cell (halfIndex index)).upper (halfFirst index) (halfLast index)
    (half_endpoints index).1 (half_endpoints index).2
    ((ReferenceHalves.Sources.pieces.get 0).get (halfIndex index)) (halfPreparations.get index) 1 time

/-- The two independently retained original programmes admit their own same normalized endpoint-line coefficients. -/
public theorem half_admitted (index : Fin 2) : (halfPrograms 0 (halfIndex index)).Admits
    ((halfPreparations.get index).turningCoefficient 1) :=
  (ReferenceHalves.Sources.admitted 0 (halfIndex index)).congr
    (fun time _ _ => (half_coefficient index time).symm)

/-- The genuine endpoint-weighted first half is one missing full formal preparation. -/
@[expose] public def weightedHalf : Prepared (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1 :=
  Prepared.ofCurve (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1

/-- The weighted half's actual all-time first coordinate excludes zero without a scanner or endpoint inference. -/
private theorem weightedHalf_nonzero (time : Rational) : weightedHalf.position 1 time ≠ 0 := by
  intro zero
  have horizontal := congrArg (fun value : Pair Rational 1 => value.re) zero
  change ((Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩).point time).re = 0 at horizontal
  rewrite [Line.segment_point] at horizontal
  exact (by decide : (1 : Rational) ≠ 0)
    ((show (1 : Rational) = 1 + time * (1 - 1) by ring1).trans horizontal)

/-- The actual fixed diagonal action maps the weighted first-half curve and both formal tangents to the second half. -/
public theorem half_product_coefficient (time : Rational) :
    (halfPreparations.get 1).turningCoefficient 1 time = weightedHalf.turningCoefficient 1 time := by
  have initial : (⟨1 / 2, 1 / 2⟩ : Pair Rational 1) =
      (⟨1 / 2, 1 / 2⟩ : Pair Rational 1) * ⟨1, 0⟩ := by decide
  have terminal : (⟨0, 1⟩ : Pair Rational 1) =
      (⟨1 / 2, 1 / 2⟩ : Pair Rational 1) * ⟨1, 1⟩ := by decide
  have argument : (0 : Rational) + (1 - 0) * time = time := by ring1
  have actual := Line.segment_product_coefficient
    (⟨1, 0⟩ : Canonical) ⟨1, 1⟩ (⟨1 / 2, 1 / 2⟩ : Canonical) ⟨0, 1⟩
    weightedHalf (halfPreparations.get 1) (⟨1 / 2, 1 / 2⟩ : Pair Rational 1)
    initial terminal common.positive (by decide) time
    (argument.symm ▸ weightedHalf_nonzero time)
  exact actual

/-- The original second-half programme genuinely admits the same weighted first-half coefficient. -/
private theorem weightedHalf_admitted : (halfPrograms 0 (halfIndex 1)).Admits (weightedHalf.turningCoefficient 1) :=
  (half_admitted 1).congr (fun time _ _ => half_product_coefficient time)

/-- Every first-half line position has actual coordinate sum one and therefore excludes zero on the whole parameter. -/
public theorem firstHalf_nonzero (time : Rational) : (halfPreparations.get 0).position 1 time ≠ 0 := by
  intro zero
  have sum := congrArg (fun value : Pair Rational 1 => value.re + value.im) zero
  change ((Line.segment (⟨1, 0⟩ : Canonical) ⟨1 / 2, 1 / 2⟩).point time).re +
    ((Line.segment (⟨1, 0⟩ : Canonical) ⟨1 / 2, 1 / 2⟩).point time).im = 0 + 0 at sum
  rewrite [Line.segment_point] at sum
  have total : (1 + time * ((1 / 2 : Rational) - 1)) + (0 + time * (1 / 2 - 0)) = 1 :=
    (show (1 + time * ((1 / 2 : Rational) - 1)) + (0 + time * (1 / 2 - 0)) =
      1 + time * ((1 / 2 + 1 / 2) - 1) by ring1).trans
      ((congrArg (fun value : Rational => 1 + time * (value - 1))
        (by decide : (1 / 2 : Rational) + 1 / 2 = 1)).trans (by ring1))
  exact (by decide : (1 : Rational) ≠ 0)
    (total.symm.trans (sum.trans (show (0 : Rational) + 0 = 0 by ring1)))

/-- The true positive endpoint-weight matrix is shared by the original two-half comparison. -/
@[expose] public def halfMatrix : Matrix2 Rational := Parameter.endpointWeights 1 2

/-- Complete only the missing second-half geometric stream, retaining its original programme. -/
private def secondHalfGeometric : GeometricApproximation := (halfPrograms 0 (halfIndex 1)).geometric

/-- The actual first and second saved half heads compare through their genuine fixed factor and positive parameter map.

The old programmes, heads and interval derivative banks remain distinct.
Both genuine missing endpoint-line preparations, the weighted preparation,
and the retained (1,2) homography derive all source admissions. The original
weighted FTC supplies the comparison without winding or balance premises.
-/
public def halves_meaning : NamedEquivalent
    (ReferenceHalves.Sources.heads 0 (halfIndex 0)).name
    (ReferenceHalves.Sources.heads 0 (halfIndex 1)).name :=
  Line.weighted_output_equivalent_ofObservations (⟨1, 0⟩ : Canonical) ⟨1 / 2, 1 / 2⟩ 1 2
    (halfPreparations.get 0) weightedHalf halfMatrix rfl common.positive (by decide) (by decide)
    1 4 4 (by decide) (by decide) (by decide)
    (halfPrograms 0 (halfIndex 0)) (halfPrograms 0 (halfIndex 1))
    (half_admitted 0) weightedHalf_admitted (fun time _ _ => firstHalf_nonzero time)
    (ReferenceHalves.Sources.heads 0 (halfIndex 0)) (ReferenceHalves.Sources.heads 0 (halfIndex 1))
    firstHalfGeometric secondHalfGeometric
    (ReferenceHalves.Sources.heads_original 0 (halfIndex 0))
    (ReferenceHalves.Sources.heads_original 0 (halfIndex 1)) rfl rfl

/-- Cache only the missing individual geometric streams, sharing the already completed two east-half streams. -/
public def halfGeometries : VectorData (VectorData GeometricApproximation 2) 4 :=
  vectorOfFn fun quarter => vectorOfFn fun index =>
    if quarter = 0 then if index = 0 then firstHalfGeometric else secondHalfGeometric
    else (halfPrograms quarter (halfIndex index)).geometric

/-- Every cached individual stream retains its same original saved half programme. -/
public theorem halfGeometries_original (quarter : Quadrant) (index : Fin 2) :
    halfGeometries quarter index = (halfPrograms quarter (halfIndex index)).geometric := by
  dsimp only [halfGeometries]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  by_cases zero : quarter = 0
  · subst quarter
    rewrite [ite_eq_left rfl]
    have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
    rcases choices index with rfl | rfl
    · rewrite [ite_eq_left rfl]
      rfl
    · rewrite [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rfl
  · rewrite [ite_eq_right zero]
    rfl

/-- True original cross-quarter formal coefficients compare both same-index saved half programmes. -/
private def compareHalfQuarter (quarter : Quadrant) (index : Fin 2) :
    NamedEquivalent (ReferenceHalves.Sources.heads 0 (halfIndex index)).name
      (ReferenceHalves.Sources.heads quarter (halfIndex index)).name :=
  (ReferenceHalves.Sources.admitted 0 (halfIndex index)).output_equivalent_ofObservations
    ((ReferenceHalves.Sources.admitted quarter (halfIndex index)).congr
      (fun time lower upper => ReferenceHalves.Sources.Phase.coefficient quarter 0 (halfIndex index)
        time lower upper))
    (ReferenceHalves.Sources.heads 0 (halfIndex index))
    (ReferenceHalves.Sources.heads quarter (halfIndex index))
    (ReferenceHalves.Sources.heads_original 0 (halfIndex index))
    (ReferenceHalves.Sources.heads_original quarter (halfIndex index))
    (halfGeometries 0 index) (halfGeometries quarter index)
    (halfGeometries_original 0 index) (halfGeometries_original quarter index)

/-- Complete the genuinely missing per-half controllers once before any actual corner occurrence callback. -/
public def halfQuarterMeanings : DependentVector (fun quarter : Quadrant => DependentVector (fun index : Fin 2 =>
    NamedEquivalent (ReferenceHalves.Sources.heads 0 (halfIndex index)).name
      (ReferenceHalves.Sources.heads quarter (halfIndex index)).name)) :=
  .ofFn fun quarter => .ofFn (compareHalfQuarter quarter)

/-- The old canonical-quarter sources compare through their true unit coefficients and saved observations. -/
public def compareQuarter (quarter : Quadrant) :
    NamedEquivalent (Realized.Canonical.canonicalHeads 0).name (Realized.Canonical.canonicalHeads quarter).name :=
  (Realized.Canonical.canonical.admitted 0).output_equivalent_ofObservations
    ((Realized.Canonical.canonical.admitted quarter).congr (fun time lower upper =>
      (Realized.Canonical.canonical.unit_coefficient quarter time lower upper).trans
        (Realized.Canonical.canonical.unit_coefficient 0 time lower upper).symm))
    (Realized.Canonical.canonicalHeads 0) (Realized.Canonical.canonicalHeads quarter)
    (vectorOfFn_apply _ 0) (vectorOfFn_apply _ quarter)
    (canonicalGeometries 0) (canonicalGeometries quarter)
    (vectorOfFn_apply _ 0) (vectorOfFn_apply _ quarter)

/-- Cache the four missing complete-quarter controllers without new source or observation banks. -/
@[expose] public def quarterMeanings : DependentVector (fun quarter : Quadrant =>
    NamedEquivalent (Realized.Canonical.canonicalHeads 0).name (Realized.Canonical.canonicalHeads quarter).name) :=
  .ofFn compareQuarter

/-- The true nonradial source selects the second half at the first corner and the first half at the second. -/
@[expose] public def referenceHalf (side : Fin 3) : Fin 2 := if side.val = 1 then 1 else 0

/-- The selected bounded half keeps the actual original corner window endpoints. -/
private theorem referenceHalf_bounds (side : Fin 3) (nonradial : side.val ≠ 0) :
    (ReferenceHalves.Sources.cell (halfIndex (referenceHalf side))).lower = ReferenceHalves.initial side ∧
    (ReferenceHalves.Sources.cell (halfIndex (referenceHalf side))).upper = ReferenceHalves.terminal side := by
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices side with rfl | rfl | rfl
  · exact False.elim (nonradial rfl)
  · exact reference_bounds 0
  · exact reference_bounds 1

/-- The actual selected original quarter/half head remains distinct from every based-row head. -/
@[expose] public def referenceHead (quarter : Quadrant) (side : Fin 3) : CoherentNamed :=
  if side.val = 0 then Realized.Canonical.canonicalHeads quarter
  else ReferenceHalves.Sources.heads quarter (halfIndex (referenceHalf side))

/-- The based source compares with its original quarter/half head through true fixed-factor geometry. -/
@[expose] public def source_reference (quarter : Quadrant) (side : Fin 3) :
    NamedEquivalent (sourceHead side).name (referenceHead quarter side).name := by
  by_cases radial : side.val = 0
  · dsimp only [sourceHead, referenceHead]
    rewrite [ite_eq_left radial, ite_eq_left radial]
    exact quarterMeanings.get quarter
  · dsimp only [sourceHead, referenceHead]
    rewrite [ite_eq_right radial, ite_eq_right radial]
    by_cases second : side.val = 1
    · dsimp only [referenceHalf]
      rewrite [ite_eq_left second]
      exact halves_meaning.trans ((halfQuarterMeanings.get quarter).get 1)
    · dsimp only [referenceHalf]
      rewrite [ite_eq_right second]
      exact (halfQuarterMeanings.get quarter).get 0

/-- The same retained based radial-cell whole output compares with the original selected reference corner source.

The actual quadrant and corner position select the original full or
complementary-half head. Both nominal source owners remain supplied; the
fixed diagonal action, positive homography and original formal coefficient
laws derive every comparison before existing signed-word aggregation.
-/
private def row_reference (quarter : Quadrant) (corner : Corner Octahedron.owner) {base : Direction 1}
    (segment : Segment base (common.corner corner)) (actual : Segment.Sources segment)
    (cached : RowCaches corner segment actual) :
    NamedEquivalent cached.output.name (referenceHead quarter corner.position).name :=
  (compareRow corner segment actual cached).symm.trans (source_reference quarter corner.position)

/-- Select the original programme of the same actual complete-quarter or complementary-half reference head. -/
@[expose] public def referenceProgram (quarter : Purelib.Geometry.Plane.Quadrant) (side : Fin 3) : RefinementProgram :=
  if side.val = 0 then Realized.Canonical.canonical.programs quarter
  else halfPrograms quarter (halfIndex (referenceHalf side))

/-- The actual reference head retains its own original programme rather than an equivalent replacement. -/
public theorem referenceHead_original (quarter : Purelib.Geometry.Plane.Quadrant) (side : Fin 3) :
    referenceHead quarter side = (referenceProgram quarter side).output := by
  dsimp only [referenceHead, referenceProgram]
  split
  · exact vectorOfFn_apply _ quarter
  · exact ReferenceHalves.Sources.heads_original quarter (halfIndex (referenceHalf side))

variable {base : Direction 1} {entries : List (Corner Octahedron.owner)}

/-- The same original corner occurrence selects its genuine curved-reference canonical sector. -/
public abbrev selectedQuarter (index : Fin entries.length) :=
  sector (Cells.quadrant (entries[index.val]'index.isLt).face) (entries[index.val]'index.isLt).position

/-- One actual original corner source indexes only its missing weighted row cache tuple. -/
public abbrev OriginalRow (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (index : Fin entries.length) :=
  RowCaches (entries[index.val]'index.isLt) (Realization.segment original index).2
    (OriginalSources.segment original sources index)

/-- Materialize each genuinely missing weighted row once from its same saved original segment/source. -/
private def completeRows (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) : DependentVector (OriginalRow original sources) :=
  .ofFn fun index =>
    let selected := Realization.segment original index
    let source := OriginalSources.segment original sources index
    prepareRow (entries[index.val]'index.isLt) selected.2 source

/-- Each retained original corner has its actual based-cell wholefold to selected curved-reference source comparison. -/
private def compareOriginalRow (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (rows : DependentVector (OriginalRow original sources))
    (index : Fin entries.length) :
    NamedEquivalent (referenceHead (selectedQuarter index) (entries[index.val]'index.isLt).position).name
      (rows.get index).output.name :=
  (row_reference (selectedQuarter index) (entries[index.val]'index.isLt) (Realization.segment original index).2
    (OriginalSources.segment original sources index) (rows.get index)).symm

/-- Cache the complete actual per-row controllers before the whole-word adopter visits occurrences. -/
private def completeComparisons (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (rows : DependentVector (OriginalRow original sources)) :=
  DependentVector.ofFn (compareOriginalRow original sources rows)

/-- The flattened cell index retains its original row, actual old partition and bounded cell. -/
private abbrev OriginalCell (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) :=
  (index : Fin entries.length) × Fin (OriginalSources.partition original sources index).count

/-- Read only the programme pointer in the original stored source row at that same occurrence. -/
private def originalProgram (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (cell : OriginalCell original sources) : RefinementProgram :=
  CellPrograms.program (OriginalSources.cells original sources cell.1) cell.2

/-- Read the corresponding already-completed head of the same original stored source programme. -/
private def originalHead (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (cell : OriginalCell original sources) : CoherentNamed :=
  CellPrograms.head (OriginalSources.cells original sources cell.1) cell.2

/-- Every same-row bounded cell stays in its original chronological order. -/
private def originalCells (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (index : Fin entries.length) : List (OriginalCell original sources) :=
  List.ofFn fun cell : Fin (OriginalSources.partition original sources index).count => ⟨index, cell⟩

/-- The displayed row indices read exactly the same original cached programme word. -/
private theorem originalCells_word (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) (index : Fin entries.length) :
    (originalCells original sources index).map (originalProgram original sources) =
      List.ofFn (fun cell : Fin (OriginalSources.partition original sources index).count =>
        CellPrograms.program (OriginalSources.cells original sources index) cell) := map_ofFn

/-- Ordered flattening reads the original row words without changing their source, multiplicity or order. -/
private theorem original_word (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) : (positions : List (Fin entries.length)) →
    (positions.flatMap (originalCells original sources)).map (originalProgram original sources) =
      positions.flatMap (fun index => List.ofFn
        (fun cell : Fin (OriginalSources.partition original sources index).count =>
          CellPrograms.program (OriginalSources.cells original sources index) cell))
  | [] => rfl
  | index :: remaining =>
      (Map.map_append (originalProgram original sources) (originalCells original sources index)
        (remaining.flatMap (originalCells original sources))).trans
      (congrArg₂ List.append (originalCells_word original sources index) (original_word original sources remaining))

/-- The missing reference whole fold uses only the old selected reference heads in original occurrence order. -/
public def referenceOutput (_original : Realization common.positive common.corner base entries) : CoherentNamed :=
  Sum.sumList (List.ofFn fun index : Fin entries.length =>
    referenceHead (selectedQuarter index) (entries[index.val]'index.isLt).position)

/-- The retained reference head fold belongs to the same exact ordered original reference programmes. -/
public theorem referenceOutput_original (original : Realization common.positive common.corner base entries) :
    referenceOutput original = RefinementProgram.outputSum (original.positions.map fun index =>
      referenceProgram (selectedQuarter index) (entries[index.val]'index.isLt).position) := by
  have mapped : original.positions.map (fun index =>
      referenceProgram (selectedQuarter index) (entries[index.val]'index.isLt).position) =
      List.ofFn (fun index : Fin entries.length =>
        referenceProgram (selectedQuarter index) (entries[index.val]'index.isLt).position) :=
    (congrArg (List.map _) original.positions_eq).trans map_ofFn
  exact (RefinementProgram.outputSum_ofFn_heads _ _
    (fun index => referenceHead_original (selectedQuarter index) (entries[index.val]'index.isLt).position)).trans
      (congrArg RefinementProgram.outputSum mapped.symm)

/-- The same complete fourteen-table observation adopts its genuine geometric row controllers and old whole output.

The source word is the original ordered corner spine. The programme-word
readbacks transport its same stored cell banks through their exact
endpoint indices. The existing flat-map telescope consumes all completed
row heads/controllers and the original supplied whole fold; no programme,
head, preparation, source observation, scan or complete old fold is replayed.
-/
private def original_meaning (original : Realization common.positive common.corner base entries)
    (sources : OriginalSources original) {count : Nat} {countOriginal : count = entries.length}
    (observed : OriginalSources.Observation original sources count countOriginal)
    (rows : DependentVector (OriginalRow original sources))
    (comparisons : DependentVector (fun index : Fin entries.length =>
      NamedEquivalent (referenceHead (selectedQuarter index) (entries[index.val]'index.isLt).position).name
        (rows.get index).output.name))
    (referenceWhole : CoherentNamed)
    (referenceWholeOriginal : referenceWhole = referenceOutput original) :
    NamedEquivalent observed.summary.folds.1.name referenceWhole.name := by
  let source := fun index : Fin entries.length =>
    referenceProgram (selectedQuarter index) (entries[index.val]'index.isLt).position
  let heads := fun index : Fin entries.length =>
    referenceHead (selectedQuarter index) (entries[index.val]'index.isLt).position
  let rowOutputs := fun index : Fin entries.length => (rows.get index).output
  have rowOriginal (index : Fin entries.length) :
      rowOutputs index = RefinementProgram.outputSum
        ((originalCells original sources index).map (originalProgram original sources)) :=
    (rows.get index).output_eq.trans
      ((congrArg RefinementProgram.outputSum (rows.get index).word_eq).trans
        ((congrArg RefinementProgram.outputSum (OriginalSources.segment_word original sources index)).trans
          (congrArg RefinementProgram.outputSum (originalCells_word original sources index).symm)))
  have lastOriginal : observed.summary.folds.1 = RefinementProgram.outputSum
      ((original.positions.flatMap (originalCells original sources)).map (originalProgram original sources)) :=
    observed.summary.folds_output.trans
      ((congrArg RefinementProgram.outputSum observed.word_original).trans
        (congrArg RefinementProgram.outputSum (original_word original sources original.positions).symm))
  let compared := RefinementProgram.outputSum_flatMap_compare_ofObservations source (originalCells original sources)
    (originalProgram original sources) heads (originalHead original sources)
    (fun index => referenceHead_original (selectedQuarter index) (entries[index.val]'index.isLt).position)
    (fun cell => CellPrograms.head_original (OriginalSources.cells original sources cell.1) cell.2)
    rowOutputs rowOriginal (fun index => comparisons.get index) original.positions referenceWhole
    observed.summary.folds.1 (referenceWholeOriginal.trans (referenceOutput_original original)) lastOriginal
  have same := RefinementProgram.outputSum_flatMap_compare_ofObservations_original source
    (originalCells original sources) (originalProgram original sources) heads (originalHead original sources)
    (fun index => referenceHead_original (selectedQuarter index) (entries[index.val]'index.isLt).position)
    (fun cell => CellPrograms.head_original (OriginalSources.cells original sources cell.1) cell.2)
    rowOutputs rowOriginal (fun index => comparisons.get index) original.positions referenceWhole
    observed.summary.folds.1 (referenceWholeOriginal.trans (referenceOutput_original original)) lastOriginal
  exact (compared.onOutputs referenceWhole observed.summary.folds.1 same.1 same.2).symm

/-- Complete only the missing original-corner weighted row data and adopt the same fourteen-table whole output.

All original realizations, sources, cell programmes, heads, whole
observations and endpoint/scanner owners remain supplied. Each new row
preparation/matrix/bound/fold and its controller is completed once; the
whole-word callbacks only project these cached controllers. The original
signed refinement and moving-phase/source-balance inventories remain
separate from this positive original-corner word comparison.
-/
public def originalWithCaches {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (original : Realization common.positive common.corner base entries) (sources : OriginalSources original)
    {count : Nat} {countOriginal : count = entries.length}
    (observed : OriginalSources.Observation original sources count countOriginal) :
    (rows : DependentVector (OriginalRow original sources)) ×
    (DependentVector (fun index : Fin entries.length =>
      NamedEquivalent (referenceHead (selectedQuarter index) (entries[index.val]'index.isLt).position).name
        (rows.get index).output.name)) ×
    (output : {value : CoherentNamed // value = referenceOutput original}) ×
    NamedEquivalent observed.summary.folds.1.name output.val.name :=
  let rows := completeRows original sources
  let controllers := completeComparisons original sources rows
  let output := referenceOutput original
  ⟨rows, controllers, ⟨output, rfl⟩,
    original_meaning original sources observed rows controllers output rfl⟩

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows.Weights
