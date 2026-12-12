module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Inputs

import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane.Quotient
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Approximation.Matrix.Operational.Named

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Admitted original curve words and their endpoint-period readings

Independent original preparations, scanners and source observations retain
all open endpoint corrections. Their genuine phase meetings telescope the
same chronological word; closure leaves its actual computed crossing multiple,
without imposing winding one or an affine reference-parent representation.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Read one scalar from the original materialized dependent column and its retained finite row. -/
private theorem column_get {outer : Nat} {length : Fin outer → Nat} {α : Type}
    (entries : (index : Fin outer) → Fin (length index) → α)
    (index : Fin outer) (slot : Fin (length index)) :
    ((DependentVector.ofFn fun index => vectorOfFn (entries index)).get index) slot = entries index slot :=
  (congrArg (fun row : VectorData α (length index) => row slot) (DependentVector.ofFn_get _ index)).trans
    (vectorOfFn_apply _ slot)

variable {count : Nat} {parameter : Rational}
  {curves : Fin count → RationalCurve} {starts stops : Fin count → Rational}
  (roots : ∀ index, Prepared (curves index) (starts index) (stops index))
  (scans : ∀ index, Comparison (roots index).edge parameter)
  (positive : 0 < parameter)
  (defined : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0)
  (proper : ∀ index, starts index < stops index)

/-- The independent original scan includes the preparation's same initial endpoint. -/
private theorem scan_initial (index : Fin count) : (scans index).interval.Contains (starts index) := by
  have endpoint := (scans index).start_eq.trans (roots index).edge_start
  exact ⟨endpoint.le, endpoint.symm.trans_le (scans index).interval.valid⟩

/-- The independent original scan includes the preparation's same terminal endpoint. -/
private theorem scan_terminal (index : Fin count) : (scans index).interval.Contains (stops index) := by
  have endpoint := (scans index).stop_eq.trans (roots index).edge_stop
  exact ⟨(scans index).interval.valid.trans_eq endpoint, endpoint.ge⟩

/-- The complete new source word remains indexed by the same supplied roots, independent scans and canonical period.

The retained programme, observation and observed-fold columns remain
indexed by the original word. All geometric certificates stay in the
original WordInputs object; no desired source reading is stored.
-/
structure Preparation (canonical : Source parameter) (period : CoherentNamed × GeometricApproximation) where
  /-- The same completed positive-turning programme column. -/
  programs : Fin count → RefinementProgram
  /-- The same complete programme observations. -/
  observations : (index : Fin count) → (programs index).Observation
  /-- The same original chronological whole observed fold. -/
  whole : Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)
  /-- The complete original canonical geometry and endpoint input without rebuilding a column. -/
  input : WordInputs roots scans programs observations canonical canonical.periodProgram period whole

/-- Complete only the missing geometric stream and controller beside the supplied original programme head. -/
private def observeHead (program : RefinementProgram) (head : CoherentNamed) (original : head = program.output) :
    program.Observation :=
  let geometric := program.geometric
  let compared := Program.Comparison.output_equivalent_geometric_ofObservations program head geometric original rfl
  RefinementProgram.Observation.ofCaches program head geometric original rfl compared rfl

/-- The canonical endpoint's actual normalized folds compare through its saved raw and period observations.

The original canonical quarter heads retain their programme equations.
The saved whole-period controller and endpoint observations then supply
the same normalized fold comparison without another observation.
-/
private def endpointCompared (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodCompared : NamedEquivalent period.1.name
      (geometricNamed period.2).name)
    {phase : Direction parameter} (endpoint : Endpoint.Observation canonical period phase) :=
  Endpoint.equivalent endpoint.initial.quadrant endpoint.initial.time endpoint.raw period endpoint.fold endpoint.fold_eq
    (Endpoint.folds_equivalent canonical endpoint.initial.quadrant endpoint.initial.program heads endpoint.head
      headsOriginal endpoint.head_eq endpoint.raw endpoint.raw_output endpoint.raw_geometric) periodCompared

variable (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
  (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
  (period : CoherentNamed × GeometricApproximation)
  (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)

/-- The original materialized source-bank column retains each saved scan cover and its actual scalar/table indices. -/
abbrev Covers (raw : Fin count → RationalPolynomial) (floors uppers numerators : Fin count → Rational) :=
  DependentVector fun index : Fin count => CoverSources (roots index) (scans index).interval
    (scans index).traversal.cover (scans index).traversal.cover.leaves
    (fun leaf => ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval)
    (raw index) (floors index) (uppers index) (numerators index)

/-- The symmetric interval programme retains admission to its exact normalized coefficient. -/
private def commonProgramme (parameter : Rational) (positive : 0 < parameter) (radius : Rational) :
    {program : RefinementProgram // program.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))} := by
  let source := Circle.Source.quadraticInterval parameter positive (-radius) radius
  let program := source.program.scale (⟨1 / 2, 0⟩ : Canonical)
  refine ⟨program, ?_⟩
  have admitted := Circle.Source.quadratic_interval_half_admits positive (-radius) radius
    1 (1 + 2 * parameter * ((-radius) ^ 2 + (radius - -radius) ^ 2))
    (4 * (radius - -radius) ^ 2) source program rfl
  apply admitted.congr
  intro time _ _
  rewrite [show radius - -radius = 2 * radius by ring1]
  rfl

/-- Complete chord, quotient, radial-cell and endpoint caches from the same retained cover-source column.

Each original scan cover supplies its actual bounded leaves. Selected chords
use their source-derived direct covers; the remaining chords use scans. The same
materialized chord and scalar columns feed the source, cell and endpoint
factories before the original WordInputs constructor adopts their folds.
The admitted programme column, complete observations and chronological
whole are supplied original operands and are not reconstructed here.
-/
@[noinline] private def ofCoversSelectingCore (enclose : Bool)
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  let physical := fun index (leaf : Fin (scans index).traversal.cover.leaves.length) =>
    ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval
  let initial := scan_initial roots scans
  let terminal := scan_terminal roots scans
  have leafDefined (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length)
      (time : Rational) (inside : ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).1.Contains time) :
      (curves index).denominatorAt time ≠ 0 := by
    have bounds := (scans index).traversal.cover.leaves_bounds _ (List.getElem_mem leaf.isLt)
    exact defined index time ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
  let chords := DependentVector.ofFn fun index : Fin count =>
    Chords.prepareQuadraticSelecting (banks.get index) (direct index) parameter positive (leafDefined index)
  let chordExpressions := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Line.turningExpression ((chords.get index).first leaf) ((chords.get index).last leaf) parameter 0 1
  have expressionOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordExpressions.get index) leaf = Line.turningExpression ((chords.get index).first leaf)
        ((chords.get index).last leaf) parameter 0 1 :=
    column_get (fun index leaf => Line.turningExpression ((chords.get index).first leaf)
      ((chords.get index).last leaf) parameter 0 1) index leaf
  let ceilings := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    (⟨((chords.get index).first leaf).re, ((chords.get index).first leaf).im⟩ : Algebra.Quadratic.Pair Rational
      parameter).norm +
    (⟨((chords.get index).last leaf).re, ((chords.get index).last leaf).im⟩ : Algebra.Quadratic.Pair Rational
      parameter).norm
  have ceilingOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (ceilings.get index) leaf =
        (⟨((chords.get index).first leaf).re, ((chords.get index).first leaf).im⟩ : Algebra.Quadratic.Pair Rational
          parameter).norm +
        (⟨((chords.get index).last leaf).re, ((chords.get index).last leaf).im⟩ : Algebra.Quadratic.Pair Rational
          parameter).norm :=
    column_get (fun index leaf =>
      (⟨((chords.get index).first leaf).re, ((chords.get index).first leaf).im⟩ : Algebra.Quadratic.Pair Rational
        parameter).norm +
      (⟨((chords.get index).last leaf).re, ((chords.get index).last leaf).im⟩ : Algebra.Quadratic.Pair Rational
        parameter).norm) index leaf
  let chordNumerators := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    ((1 - 0) * (((chords.get index).first leaf).re * ((chords.get index).last leaf).im -
      ((chords.get index).first leaf).im * ((chords.get index).last leaf).re)) ^ 2
  let chordReciprocals := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    ((ceilings.get index) leaf)⁻¹
  let scaledNumerators := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Ascending.Rational.Basic.scale ((chordReciprocals.get index) leaf) ((chordExpressions.get index) leaf).numerator
  let residuals := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Ascending.Rational.Reciprocal.residual ((chordExpressions.get index) leaf).denominator
      ((chordReciprocals.get index) leaf)
  let chordBlocks := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    Data.Rat.Geometric.Contraction.block (min 1 parameter * (chords.get index).minima leaf)
      ((ceilings.get index) leaf)
  have numeratorOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordNumerators.get index) leaf =
        ((1 - 0) * (((chords.get index).first leaf).re * ((chords.get index).last leaf).im -
          ((chords.get index).first leaf).im * ((chords.get index).last leaf).re)) ^ 2 :=
    column_get (fun index leaf =>
      ((1 - 0) * (((chords.get index).first leaf).re * ((chords.get index).last leaf).im -
        ((chords.get index).first leaf).im * ((chords.get index).last leaf).re)) ^ 2) index leaf
  have reciprocalOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordReciprocals.get index) leaf = ((ceilings.get index) leaf)⁻¹ :=
    column_get (fun index leaf => ((ceilings.get index) leaf)⁻¹) index leaf
  have scaledOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (scaledNumerators.get index) leaf = Ascending.Rational.Basic.scale ((chordReciprocals.get index) leaf)
        ((chordExpressions.get index) leaf).numerator :=
    column_get (fun index leaf => Ascending.Rational.Basic.scale ((chordReciprocals.get index) leaf)
      ((chordExpressions.get index) leaf).numerator) index leaf
  have residualOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (residuals.get index) leaf = Ascending.Rational.Reciprocal.residual
        ((chordExpressions.get index) leaf).denominator ((chordReciprocals.get index) leaf) :=
    column_get (fun index leaf => Ascending.Rational.Reciprocal.residual
      ((chordExpressions.get index) leaf).denominator ((chordReciprocals.get index) leaf)) index leaf
  have blockOriginal (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      (chordBlocks.get index) leaf = Data.Rat.Geometric.Contraction.block
        (min 1 parameter * (chords.get index).minima leaf) ((ceilings.get index) leaf) :=
    column_get (fun index leaf => Data.Rat.Geometric.Contraction.block
      (min 1 parameter * (chords.get index).minima leaf) ((ceilings.get index) leaf)) index leaf
  let chordSources := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    (chords.get index).prepareQuadraticSource leaf positive (leafDefined index leaf)
      ((chordExpressions.get index) leaf) (expressionOriginal index leaf)
      ((ceilings.get index) leaf) (ceilingOriginal index leaf) ((chordNumerators.get index) leaf)
      (numeratorOriginal index leaf) ((chordReciprocals.get index) leaf) (reciprocalOriginal index leaf)
      ((scaledNumerators.get index) leaf) ((residuals.get index) leaf)
      (scaledOriginal index leaf) (residualOriginal index leaf) ((chordBlocks.get index) leaf)
      (blockOriginal index leaf)
  have normBounds (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length)
      (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      min 1 parameter * (chords.get index).minima leaf ≤
        (((chords.get index).preparations.get leaf).position parameter time).norm ∧
      (((chords.get index).preparations.get leaf).position parameter time).norm ≤ (ceilings.get index) leaf := by
    have actual := quadratic_halfPlane_segment_norm ((chords.get index).source leaf) ((chords.get index).cell leaf)
      ⟨⟨(chords.get index).first leaf, (chords.get index).last leaf,
          (chords.get index).curves leaf, (chords.get index).preparations.get leaf,
          (chords.get index).pivots leaf, (chords.get index).minima leaf⟩,
        ⟨(chords.get index).first_point leaf, (chords.get index).last_point leaf,
          leafDefined index leaf, (chords.get index).curves_original leaf,
          (chords.get index).pivots_source leaf, (chords.get index).minima_source leaf⟩⟩
      parameter positive time lower upper
    exact ⟨actual.1, actual.2.trans_eq (ceilingOriginal index leaf).symm⟩
  have lowerPositive (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      0 < min 1 parameter * (chords.get index).minima leaf := by
    exact (quadratic_halfPlane_segment_bounds ((chords.get index).source leaf) ((chords.get index).cell leaf)
      ⟨⟨(chords.get index).first leaf, (chords.get index).last leaf,
          (chords.get index).curves leaf, (chords.get index).preparations.get leaf,
          (chords.get index).pivots leaf, (chords.get index).minima leaf⟩,
        ⟨(chords.get index).first_point leaf, (chords.get index).last_point leaf,
          leafDefined index leaf, (chords.get index).curves_original leaf,
          (chords.get index).pivots_source leaf, (chords.get index).minima_source leaf⟩⟩
      parameter positive ((chordExpressions.get index) leaf)
      (expressionOriginal index leaf) ((ceilings.get index) leaf) (ceilingOriginal index leaf)
      ((chordNumerators.get index) leaf) (numeratorOriginal index leaf)).1
  let parts := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    AxisPartition.build 0 1 (by decide) (cuts ((chords.get index).first leaf) ((chords.get index).last leaf))
  let radial := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    CellPrograms.ofBounds ((chords.get index).curves leaf) ((chords.get index).first leaf)
      ((chords.get index).last leaf) ((chords.get index).curves_original leaf) parameter
      ((parts.get index).get leaf) ⟨(chords.get index).curves leaf, rfl⟩
      ((chords.get index).preparations.get leaf) (min 1 parameter * (chords.get index).minima leaf)
      ((ceilings.get index) leaf) ((chordReciprocals.get index) leaf) ((chordBlocks.get index) leaf)
      (lowerPositive index leaf) (normBounds index leaf) (reciprocalOriginal index leaf) (blockOriginal index leaf)
  let tables := DependentVector.ofFn fun index : Fin count =>
    CellPrograms.Tables.prepare (radial.get index) none (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ => none)
  let pairedPartials := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => ((chords.get index).pairedPreparations leaf side).edge.derivatives
  let pivots := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => if ((chords.get index).cell leaf).axis then
      ((chords.get index).pairedPreparations leaf side).edge.imagPart else
        ((chords.get index).pairedPreparations leaf side).edge.realPart
  let transverses := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => if ((chords.get index).cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) ((chords.get index).pairedPreparations leaf side).edge.realPart else
        ((chords.get index).pairedPreparations leaf side).edge.imagPart
  let pivotDerivatives := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => Dense.Derivative.derivative (((pivots.get index) leaf) side)
  let transverseDerivatives := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    vectorOfFn fun side : Fin 2 => Dense.Derivative.derivative (((transverses.get index) leaf) side)
  let values := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    DependentVector.ofFn fun side : Fin 2 => Quotient.Values.ofPolynomials
      (((transverses.get index) leaf) side) (((pivots.get index) leaf) side)
      (((transverseDerivatives.get index) leaf) side) (((pivotDerivatives.get index) leaf) side)
      ((chords.get index).pairedIntervals leaf side)
  let radii := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    (((values.get index).get leaf).get 0).numeratorBounds.value /
      ((chords.get index).cell leaf).pivotCertificate.squaredFloor + 1
  let factors := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    1 / (2 * (radii.get index) leaf)
  let commonFor := fun index leaf => commonProgramme parameter positive ((radii.get index) leaf)
  let common := if enclose then commonFor else
    let saved := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn (commonFor index)
    fun index leaf => (saved.get index).get leaf
  have selectedPivot (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      ((pivots.get index) leaf) 0 = ((chords.get index).cell leaf).pivot := by
    dsimp only [pivots]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    exact ((chords.get index).cell leaf).pivot_axis.symm
  let commonRanges : Option (∀ index leaf, SlopeRange parameter ((chords.get index).pairedIntervals leaf 0)
      (((pivots.get index) leaf) 0) (((transverses.get index) leaf) 0)) :=
    if enclose then
      let rows := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
        let certified := ((chords.get index).cell leaf).pivotCertificate.quotientRadius
          (((transverses.get index) leaf) 0)
        let retained := commonProgramme parameter positive certified.val
        show SlopeRange parameter ((chords.get index).pairedIntervals leaf 0)
            (((pivots.get index) leaf) 0) (((transverses.get index) leaf) 0) from
          ⟨certified.val, certified.property.1, by
            rw [selectedPivot index leaf]
            exact certified.property.2, 1 / (2 * certified.val), rfl, retained.val, retained.property⟩
      some (fun index leaf => (rows.get index).get leaf)
    else none
  let leafObservations := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    observeHead ((banks.get index).sources.get leaf).program ((banks.get index).heads leaf)
      ((banks.get index).heads_original leaf)
  let chordObservations := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    RefinementProgram.Observation.prepare ((chordSources.get index).get leaf).program
  let positions := fun index : Fin count => (chords.get index).positions
  let leafFolds := DependentVector.ofFn fun index : Fin count => Sum.observedFold
    (fun leaf => ((leafObservations.get index).get leaf).output)
    (fun leaf => ((leafObservations.get index).get leaf).geometric)
    (fun leaf => ((leafObservations.get index).get leaf).comparison) (positions index)
  let chordFolds := DependentVector.ofFn fun index : Fin count => Sum.observedFold
    (fun leaf => ((chordObservations.get index).get leaf).output)
    (fun leaf => ((chordObservations.get index).get leaf).geometric)
    (fun leaf => ((chordObservations.get index).get leaf).comparison) (positions index)
  let intervalReciprocals := vectorOfFn fun index : Fin count => (stops index - starts index)⁻¹
  let normalized := DependentVector.ofFn fun index : Fin count => List.ofFn fun leaf =>
    Partition.Affine.normalize ⟨starts index, stops index⟩ (intervalReciprocals index)
      (vectorOfFn_apply _ index) (physical index leaf)
  have normalizedLength (index : Fin count) :
      (normalized.get index).length = (scans index).traversal.cover.leaves.length :=
    (congrArg List.length (DependentVector.ofFn_get _ index)).trans OfFn.Basic.length_ofFn
  let leafWords := vectorOfFn fun index : Fin count => (positions index).map
    (fun leaf => ((banks.get index).sources.get leaf).program)
  let cellPrograms := fun index : Fin count => CellPrograms.Tables.programs (radial.get index) (tables.get index)
  let cellObservations := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    DependentVector.ofFn fun cell => observeHead ((cellPrograms index).get leaf cell)
      (CellPrograms.head ((radial.get index).get leaf) cell)
      ((CellPrograms.head_original ((radial.get index).get leaf) cell).trans
        (congrArg RefinementProgram.output
          (((congrArg (fun row => row cell)
            (CellPrograms.Tables.programs_original (radial.get index) (tables.get index) leaf)).trans
            (CellPrograms.programs_get ((radial.get index).get leaf) cell)).symm)))
  let rowWords := DependentVector.ofFn fun index : Fin count => vectorOfFn fun leaf =>
    List.ofFn ((cellPrograms index).get leaf)
  let rowFolds := DependentVector.ofFn fun index : Fin count => DependentVector.ofFn fun leaf =>
    Sum.observedFold (fun cell => (((cellObservations.get index).get leaf).get cell).output)
      (fun cell => (((cellObservations.get index).get leaf).get cell).geometric)
      (fun cell => (((cellObservations.get index).get leaf).get cell).comparison)
      (List.ofFn fun cell => cell)
  let cells := DependentVector.ofFn fun index : Fin count => Primitive.wordCells
    (point := fun point : Canonical => point) (starts := (chords.get index).first)
    (finishes := (chords.get index).last) (parts.get index) (positions index)
  let cellFolds := DependentVector.ofFn fun index : Fin count => Sum.observedFold
    (fun cell => (((cellObservations.get index).get cell.1).get cell.2).output)
    (fun cell => (((cellObservations.get index).get cell.1).get cell.2).geometric)
    (fun cell => (((cellObservations.get index).get cell.1).get cell.2).comparison) (cells.get index)
  let initials := DependentVector.ofFn fun index : Fin count =>
    Endpoint.Observation.prepare canonical period heads headsOriginal (scans index).traversal.initial.direction
  let terminals := DependentVector.ofFn fun index : Fin count =>
    Endpoint.Observation.prepare canonical period heads headsOriginal (scans index).traversal.terminal.direction
  let periodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun entry => canonical.programs entry) heads headsOriginal [0, 1, 2, 3]
    period.1 period.2 periodOriginal periodGeometric
  have chordAdmitted (index : Fin count) (leaf : Fin (scans index).traversal.cover.leaves.length) :
      ((chordSources.get index).get leaf).program.Admits
        (((chords.get index).preparations.get leaf).turningCoefficient parameter) :=
    (chords.get index).quadraticSource_admitted leaf positive (leafDefined index leaf)
      ((chordExpressions.get index) leaf) (expressionOriginal index leaf)
      ((ceilings.get index) leaf) (ceilingOriginal index leaf)
      ((chordNumerators.get index) leaf) (numeratorOriginal index leaf) ((chordSources.get index).get leaf)
  let periodInput : PeriodInput canonical canonical.periodProgram period :=
    { original := rfl
      output := periodOriginal
      geometric := periodGeometric
      compared := periodCompared }
  let segments : ∀ index : Fin count, SegmentInput (roots index) (scans index) (programs index) canonical period :=
    fun index =>
      let cover : CoverBank (roots index) (scans index) :=
        { domain :=
            { defined := defined index
              proper := proper index
              interval := (scans index).interval
              cover := (scans index).traversal.cover
              leaves := (scans index).traversal.cover.leaves
              physical := physical index }
          bounds :=
            { rawExpression := raw index
              floor := floors index
              upper := uppers index
              numeratorFactor := numerators index }
          bank := banks.get index
          chords := chords.get index }
      let readback : CoverReadback cover (programs index) :=
        { coverScan := scans index
          coverInterval := rfl
          coverOriginal := rfl
          rootPartials := partials index
          rootPartialsOriginal := partialsOriginal index
          rawOriginal := rawOriginal index
          admitted := admitted index }
      let leafInputs : ∀ leaf : Fin cover.leaves.length, LeafInput cover leaf := fun leaf =>
        { observation := (leafObservations.get index).get leaf
          chordProgram := ((chordSources.get index).get leaf).program
          chordObservation := (chordObservations.get index).get leaf
          sides := fun side =>
            { data :=
                { partials := ((pairedPartials.get index) leaf) side
                  pivot := ((pivots.get index) leaf) side
                  transverse := ((transverses.get index) leaf) side
                  pivotDerivative := ((pivotDerivatives.get index) leaf) side
                  transverseDerivative := ((transverseDerivatives.get index) leaf) side
                  values := ((values.get index).get leaf).get side }
              laws :=
                { partials_eq := by
                    dsimp only [pairedPartials]
                    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
                    exact vectorOfFn_apply _ side
                  pivot_eq := by
                    dsimp only [pivots]
                    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
                    exact vectorOfFn_apply _ side
                  transverse_eq := by
                    dsimp only [transverses]
                    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
                    exact vectorOfFn_apply _ side
                  pivotDerivative_eq := by
                    dsimp only [pivotDerivatives]
                    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
                    exact vectorOfFn_apply _ side
                  transverseDerivative_eq := by
                    dsimp only [transverseDerivatives]
                    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
                    exact vectorOfFn_apply _ side } }
          radius := (radii.get index) leaf
          factor := (factors.get index) leaf
          common := (common index leaf).val
          laws :=
            { chordAdmitted := chordAdmitted index leaf
              radius_eq := column_get (fun slot entry =>
                (((values.get slot).get entry).get 0).numeratorBounds.value /
                  ((chords.get slot).cell entry).pivotCertificate.squaredFloor + 1) index leaf
              factor_eq := column_get (fun slot entry => 1 / (2 * (radii.get slot) entry)) index leaf
              commonAdmitted := (common index leaf).property } }
      let normalization : NormalizationInput cover leafInputs :=
        { data :=
            { positions := positions index
              leafFold := leafFolds.get index
              chordFold := chordFolds.get index
              reciprocal := intervalReciprocals index
              normalized := normalized.get index
              occurrences := fun leaf => Fin.cast (normalizedLength index) leaf
              leafWord := leafWords index }
          laws :=
            { positions_eq := rfl
              reciprocal_eq := vectorOfFn_apply _ index
              inventory := ((chords.get index).positions_original).trans
                (OfFn.Basic.ofFn_cast (normalizedLength index) (fun leaf => leaf)).symm
              normalized_eq := fun leaf => by
                have original := DependentVector.ofFn_get
                  (fun slot : Fin count => List.ofFn fun entry =>
                    Partition.Affine.normalize ⟨starts slot, stops slot⟩ (intervalReciprocals slot)
                      (vectorOfFn_apply _ slot) (physical slot entry)) index
                have bound : leaf.val < (List.ofFn fun slot =>
                    Partition.Affine.normalize ⟨starts index, stops index⟩ (intervalReciprocals index)
                      (vectorOfFn_apply _ index) (physical index slot)).length :=
                  Eq.mp (congrArg (fun entries => leaf.val < entries.length) original) leaf.isLt
                exact (getElem_congr original rfl leaf.isLt).trans
                  (OfFn.Basic.getElem_ofFn _ (Fin.cast (normalizedLength index) leaf) bound)
              leafWord_eq := vectorOfFn_apply _ index } }
      let radialCells : RadialCellsInput cover :=
        { tableData :=
            { parts := parts.get index
              radial := radial.get index
              tables := tables.get index
              cellPrograms := cellPrograms index }
          cellObservations := fun cell => ((cellObservations.get index).get cell.1).get cell.2
          rowWords := fun leaf => (rowWords.get index) leaf
          rowFolds := fun leaf => (rowFolds.get index).get leaf
          cells := cells.get index
          cellFolds := cellFolds.get index
          laws :=
            { cellPrograms_eq := fun _ => rfl
              rowWords_eq := fun leaf => column_get
                (fun slot entry => List.ofFn ((cellPrograms slot).get entry)) index leaf
              cells_eq := DependentVector.ofFn_get _ index } }
      let endpoints : EndpointsInput (roots index) (scans index) canonical period :=
        { initial := initials.get index
          terminal := terminals.get index
          initialCompared := endpointCompared canonical heads headsOriginal period periodCompared
            (initials.get index)
          terminalCompared := endpointCompared canonical heads headsOriginal period periodCompared
            (terminals.get index) }
      { cover := cover
        readback := readback
        leaves := leafInputs
        normalization := normalization
        radial := radialCells
        endpoints := endpoints
        commonRanges := commonRanges.map (fun ranges => ranges index) }
  ofCaches (roots := roots) (scans := scans) (programs := programs) (observations := observations)
    (canonical := canonical) (periodProgram := canonical.periodProgram) (periodView := period) (whole := whole)
    positive periodInput segments

/-- Complete chord, quotient, radial-cell and endpoint caches from the same retained cover-source column.

Each original scan cover supplies its actual bounded leaves. Selected chords
use their source-derived direct covers; the remaining chords use scans. The same
materialized chord and scalar columns feed the source, cell and endpoint
factories before the original WordInputs constructor adopts their folds.
The admitted programme column, complete observations and chronological
whole are supplied original operands and are not reconstructed here.
-/
@[noinline] def ofCoversSelecting
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  ofCoversSelectingCore (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    false direct banks partials partialsOriginal rawOriginal programs admitted observations whole

/-- Share every original covered-word cache and use certified local slope ranges for its common programmes.

The selection callback still chooses the original leaf's chord
construction. The actual pivot and transverse tables on each same
physical leaf determine the retained common interval.
-/
@[noinline] def ofCoversSelectingEnclosed
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  ofCoversSelectingCore (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    true direct banks partials partialsOriginal rawOriginal programs admitted observations whole

/-- Construct the original covered word with independently scanned endpoint chords. -/
def ofCovers
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index)) :
    WordInputs roots scans programs observations canonical canonical.periodProgram period whole :=
  ofCoversSelecting (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    (fun _ _ => false) banks partials partialsOriginal rawOriginal programs admitted observations whole

/-- Each constructed word retains the supplied cover bank at its original occurrence. -/
theorem ofCovers_bank
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index))
    (index : Fin count) :
    HEq (((ofCovers (roots := roots) (scans := scans) (positive := positive) (defined := defined)
      (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
      (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
      banks partials partialsOriginal rawOriginal programs admitted observations whole).segments index).cover.bank)
      (banks.get index) := by
  rfl

/-- Each constructed word retains the supplied cover bank at its original occurrence. -/
theorem ofCoversSelecting_bank
    (direct : ∀ index : Fin count, Fin (scans index).traversal.cover.leaves.length → Bool)
    {raw : Fin count → RationalPolynomial} {floors uppers numerators : Fin count → Rational}
    (banks : Covers roots scans raw floors uppers numerators)
    (partials : Fin count → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ index, partials index = (roots index).edge.derivatives)
    (rawOriginal : ∀ index, raw index = (roots index).turningExpression (partials index) parameter)
    (programs : Fin count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits ((roots index).turningCoefficient parameter))
    (observations : ∀ index, (programs index).Observation)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin count => index))
    (index : Fin count) :
    HEq (((ofCoversSelecting (roots := roots) (scans := scans) (positive := positive) (defined := defined)
      (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
      (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
      direct banks partials partialsOriginal rawOriginal programs admitted observations
      whole).segments index).cover.bank)
      (banks.get index) := by
  rfl

/-- Construct the missing canonical source and endpoint family from the supplied original scans.

Every new column is materialized once outside downstream getters. The
original curves, preparations, source covers and independent comparisons
remain the parent objects of all quotient, chord and radial-cell caches.
The retained canonical quarter heads and period are adopted verbatim.
-/
@[noinline] def ofScans : Preparation roots scans canonical period :=
  let partials := vectorOfFn (fun index => (roots index).edge.derivatives)
  let real := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds (roots index).edge.realPart
    (scans index).interval)
  let imaginary := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds (roots index).edge.imagPart
    (scans index).interval)
  let realDerivative := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds ((partials index).get 0)
    (scans index).interval)
  let imaginaryDerivative := vectorOfFn (fun index => Lipschitz.denseHornerSqBounds ((partials index).get 1)
    (scans index).interval)
  let floors := vectorOfFn (fun index => (scans index).traversal.cover.leaves.map
    (fun leaf => leaf.2.pivotCertificate.squaredFloor))
  let minimum := vectorOfFn (fun index => Data.Rat.List.Minimum.positiveMinimum (floors index))
  let raw := vectorOfFn (fun index => (roots index).turningExpression (partials index) parameter)
  let reciprocals := vectorOfFn (fun index => ((real index).value + parameter * (imaginary index).value)⁻¹)
  let blocks := vectorOfFn (fun index => Data.Rat.Geometric.Contraction.block (min 1 parameter * minimum index)
    ((real index).value + parameter * (imaginary index).value))
  let physical := fun index (leaf : Fin (scans index).traversal.cover.leaves.length) =>
    ((scans index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval
  let initial := scan_initial roots scans
  let terminal := scan_terminal roots scans
  let banks := DependentVector.ofFn fun index : Fin count =>
    CoverSources.prepareQuadratic (roots index) (scans index).interval (scans index).traversal.cover
      (scans index).traversal.cover.leaves rfl (physical index) (fun _ => rfl) (partials index)
      (real index) (imaginary index) (realDerivative index) (imaginaryDerivative index)
      (vectorOfFn_apply _ index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
      (vectorOfFn_apply _ index) (initial index) (terminal index) (floors index) (vectorOfFn_apply _ index)
      (minimum index) (vectorOfFn_apply _ index) parameter positive (raw index) (vectorOfFn_apply _ index)
      (reciprocals index) (vectorOfFn_apply _ index) (blocks index) (vectorOfFn_apply _ index)
  let programs := fun index : Fin count => (banks.get index).whole.program
  let observations := DependentVector.ofFn fun index : Fin count =>
    observeHead (programs index) (banks.get index).output (banks.get index).output_original
  let whole := Sum.observedFold (fun index => (observations.get index).output)
    (fun index => (observations.get index).geometric) (fun index => (observations.get index).comparison)
    (List.ofFn fun index : Fin count => index)
  have rootDomain (index : Fin count) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (curves index).denominatorAt (starts index + (stops index - starts index) * time) ≠ 0 := by
    have width := Arithmetic.sub_nonneg_direct (proper index).le
    have first := Arithmetic.add_le_add_direct (Basic.le_refl (starts index))
      (Arithmetic.mul_nonneg_direct width lower)
    have last := Arithmetic.add_le_add_direct (Basic.le_refl (starts index))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper width)
    have lowerAt : starts index ≤ starts index + (stops index - starts index) * time :=
      (show starts index = starts index + 0 by ring1).trans_le first
    have upperAt : starts index + (stops index - starts index) * time ≤ stops index :=
      last.trans_eq (by ring1)
    exact defined index _ ⟨(initial index).1.trans lowerAt, upperAt.trans (terminal index).2⟩
  have admitted (index : Fin count) : (programs index).Admits ((roots index).turningCoefficient parameter) :=
    (banks.get index).whole_admitted (partials index) (vectorOfFn_apply _ index) (vectorOfFn_apply _ index)
      (rootDomain index) positive
  let input := ofCovers (roots := roots) (scans := scans) (positive := positive) (defined := defined)
    (proper := proper) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
    (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    banks partials (vectorOfFn_apply _) (vectorOfFn_apply _) programs admitted
    (fun index => observations.get index) whole
  ⟨programs, (fun index => observations.get index), whole, input⟩

/-- Adopt a completed family before constructing only a genuinely missing original-scan family. -/
@[noinline] def prepare (cached : Option (Preparation roots scans canonical period)) :
    Preparation roots scans canonical period :=
  match cached with
  | some retained => retained
  | none => ofScans (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)

/-- A supplied complete family is retained before any source, observation or endpoint work. -/
theorem prepare_saved (retained : Preparation roots scans canonical period) :
    prepare (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) (some retained) = retained := by rfl

/-- The missing branch invokes the same complete original-scan producer once. -/
theorem prepare_new :
    prepare (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) none =
    ofScans (roots := roots) (scans := scans) (positive := positive) (defined := defined) (proper := proper)
      (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal) (period := period)
      (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) := by rfl

open Purelib.Approximation.Gaussian.Coherent.Additive

section NegativeReading

variable (negativePrograms : Fin count → RefinementProgram)
  (negativeAdmitted : ∀ index, (negativePrograms index).Admits
    (fun time => (-1 : Canonical) * (roots index).turningCoefficient parameter time))
  (negativeObservations : ∀ index, (negativePrograms index).Observation)
  (negativeWhole : Sum.ObservedFold (fun index => (negativeObservations index).output)
    (fun index => (negativeObservations index).geometric) (List.ofFn fun index : Fin count => index))
  (first last : Fin count) (firstOriginal : first.val = 0) (lastOriginal : last.val + 1 = count)
  (meetings : ∀ left right : Fin count, left.val + 1 = right.val →
    (scans left).traversal.terminal.direction = (scans right).traversal.initial.direction)

/-- The retained canonical caches and signed source reading of one original ordered word. -/
structure NegativeReading where
  /-- The complete original period input is read from the retained signed word. -/
  periodInputs : canonical.PeriodInputs heads period
  /-- The original canonical source and endpoint family is read without replay. -/
  preparation : Preparation roots scans canonical period
  /-- The same derived per-entry source readings are retained for local and whole-word use. -/
  rows : preparation.input.Readings
  /-- The actual negative source fold has its retained signed open-endpoint and computed-crossing reading. -/
  meaning : Endpoint.Reading negativeWhole.value
    (CoherentNamed.neg (preparation.input.segments first).endpoints.initial.fold.1)
    (CoherentNamed.neg (preparation.input.segments last).endpoints.terminal.fold.1) period.1
    (-((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0))

/-- Construct only missing canonical caches and derive the same negative admitted word's signed reading. -/
@[noinline] def NegativeReading.ofScans
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period)) :
    NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last) := by
  let periodInput := canonical.preparePeriodInputs heads period headsOriginal
    periodOriginal periodGeometric state periodCached
  let completed := prepare (roots := roots) (scans := scans) (positive := positive)
    (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
    (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
    (periodGeometric := periodGeometric) preparationCached
  let rows := completed.input.readings
  let meaning := completed.input.negative_reading_from rows negativePrograms negativeAdmitted
    negativeObservations negativeWhole first last firstOriginal lastOriginal meetings
  exact ⟨periodInput, completed, rows, meaning⟩

/-- Adopt a whole signed reading before inspecting any period, programme or preparation operand. -/
@[noinline] def NegativeReading.prepare
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period))
    (cached : Option (NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last))) :
    NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last) :=
  match cached with
  | some retained => retained
  | none => NegativeReading.ofScans (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached

/-- A supplied whole signed reading is returned unchanged before any missing work. -/
theorem NegativeReading.prepare_saved
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period))
    (retained : NegativeReading (roots := roots) (scans := scans) (canonical := canonical) (heads := heads)
      (period := period) (negativeWhole := negativeWhole) (first := first) (last := last)) :
    NegativeReading.prepare (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached (some retained) = retained :=
  by rfl

/-- The missing branch calls the one retained-scan construction once. -/
theorem NegativeReading.prepare_new
    (state : canonical.periodProgram.State)
    (periodCached : Option (canonical.PeriodInputs heads period))
    (preparationCached : Option (Preparation roots scans canonical period)) :
    NegativeReading.prepare (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached none =
    NegativeReading.ofScans (roots := roots) (scans := scans) (positive := positive)
      (defined := defined) (proper := proper) (canonical := canonical) (heads := heads)
      (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) negativePrograms negativeAdmitted negativeObservations negativeWhole
      first last firstOriginal lastOriginal meetings state periodCached preparationCached := by rfl

end NegativeReading

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

end
