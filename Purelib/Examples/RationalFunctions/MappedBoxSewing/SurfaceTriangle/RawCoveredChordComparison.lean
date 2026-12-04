module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCovered
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredChordPaths

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Polynomial.Dense.Derivative
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent.Rows
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle
namespace Raw.Covered.ChordComparison

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.DependentVector (ofFn_vectorOfFn_get ofFn_ofFn_get)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (SlopeSources)
open Purelib.RationalFunctions.Curve.Canonical

/-- Pair the same original source curve and its cached actual endpoint chord. -/
private abbrev pairedCurves (root : Fin 3) := (ChordPaths.geometry.get root).pairedCurves

/-- Pair the same retained physical leaf span with its cached chord unit span. -/
private abbrev pairedIntervals (root : Fin 3) := (ChordPaths.geometry.get root).pairedIntervals

/-- Read both retained original preparations without invoking a curve or derivative factory. -/
private abbrev pairedPrepared (root : Fin 3) := (ChordPaths.geometry.get root).pairedPreparations

/-- The exact coordinate derivative bank has its original two coordinate-table owners. -/
private abbrev PartialBank := VectorData CoordinatePolynomial 2

/-- Endpoint adoption preserves the original source-coordinate tables through the retained restriction. -/
private theorem source_coordinates (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((ChordPaths.geometry.get root).source index).edge.realPart = (Corners.preparations.get root).edge.realPart ∧
      ((ChordPaths.geometry.get root).source index).edge.imagPart =
        (Corners.preparations.get root).edge.imagPart := by
  have viewed := (ChordPaths.geometry.get root).source_edge index
  have restricted := congrArg (fun prepared : CurvePrepared (Corners.curves.get root)
    (Covered.physical root index).start (Covered.physical root index).finish => prepared.edge)
      ((Covered.banks.get root).pieces_original index)
  exact ⟨(congrArg PolynomialEdge.realPart (viewed.trans restricted)).trans rfl,
    (congrArg PolynomialEdge.imagPart (viewed.trans restricted)).trans rfl⟩

/-- Endpoint adoption preserves the actual original source derivative bank, including both normalized tables. -/
private theorem source_partials (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    Corners.partials.get root = ((ChordPaths.geometry.get root).source index).edge.derivatives := by
  have viewed := congrArg PolynomialEdge.derivatives ((ChordPaths.geometry.get root).source_edge index)
  have restricted := congrArg (fun prepared : CurvePrepared (Corners.curves.get root)
    (Covered.physical root index).start (Covered.physical root index).finish => prepared.edge.derivatives)
      ((Covered.banks.get root).pieces_original index)
  have original : ((ChordPaths.geometry.get root).source index).edge.derivatives =
      (Corners.preparations.get root).edge.derivatives := (viewed.trans restricted).trans rfl
  exact (Corners.partials_original root).trans original.symm

/-- Target derivative rows retain the same original strict-leaf occurrence count. -/
private def TargetPartials (root : Fin 3) := VectorData PartialBank (Covered.leaves.get root).length

/-- Compute only the missing actual chord coordinate derivatives once before quotient construction. -/
private def targetPartials : DependentVector TargetPartials := .ofFn fun root => vectorOfFn fun index =>
  ((ChordPaths.geometry.get root).preparations.get index).edge.derivatives

/-- Each retained chord derivative bank is its actual original coordinate derivative constructor. -/
private theorem target_partials (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (targetPartials.get root).get index = ((ChordPaths.geometry.get root).preparations.get index).edge.derivatives := by
  dsimp only [targetPartials]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Paired derivative rows keep both original coordinate banks at the same original leaf index. -/
private def PairedPartials (root : Fin 3) := VectorData (VectorData PartialBank 2) (Covered.leaves.get root).length

/-- Retain original source derivatives beside only the missing saved chord derivatives. -/
private def partials : DependentVector PairedPartials := .ofFn fun root => vectorOfFn fun index =>
  .cons (Corners.partials.get root) (.cons ((targetPartials.get root).get index) .nil)

/-- Read both actual cached derivative banks on the same original leaf. -/
private theorem partials_readback (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (partials.get root).get index =
      .cons (Corners.partials.get root) (.cons ((targetPartials.get root).get index) .nil) := by
  dsimp only [partials]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Each paired derivative entry retains its actual prepared polynomial-edge equation. -/
private theorem partials_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    ((partials.get root).get index).get side = (pairedPrepared root index side).edge.derivatives := by
  refine (congrArg (fun row : VectorData PartialBank 2 => row.get side)
    (partials_readback root index)).trans ?_
  refine Fin.cases (source_partials root index) (fun next =>
    Fin.cases (target_partials root index) (fun empty => Fin.elim0 empty) next) side

/-- The real coordinate derivative reads its same original formally retained table. -/
private theorem real_partial (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((partials.get root).get index).get side).get 0 =
      Derivative.derivative (pairedPrepared root index side).edge.realPart := by
  rewrite [partials_original root index side]
  dsimp only [PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply]
  rfl

/-- The imaginary coordinate derivative reads its same original formally retained table. -/
private theorem imaginary_partial (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((partials.get root).get index).get side).get 1 =
      Derivative.derivative (pairedPrepared root index side).edge.imagPart := by
  rewrite [partials_original root index side]
  dsimp only [PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply]
  rfl

/-- Axis rows retain each actual original strict-leaf occurrence count. -/
private def AxisRow (root : Fin 3) := VectorData Bool (Covered.leaves.get root).length

/-- Retain the original successful strict-coordinate choice once before the paired table callbacks. -/
private def axes : DependentVector AxisRow := .ofFn fun root => vectorOfFn fun index =>
  ((ChordPaths.geometry.get root).cell index).axis

/-- Every stored axis belongs to the same original source strict cell. -/
private theorem axis_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (axes.get root).get index = ((ChordPaths.geometry.get root).cell index).axis := by
  dsimp only [axes]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Coordinate rows retain the same original strict-leaf occurrence count. -/
private def CoordinateRow (root : Fin 3) := VectorData CoordinatePolynomial (Covered.leaves.get root).length

/-- Compute only one missing negated source coordinate table per original root, shared by all its leaves. -/
private def negativeSources : VectorData CoordinatePolynomial 3 := vectorOfFn fun root =>
  -(Corners.preparations.get root).edge.realPart

/-- Each source negation is the actual same original coordinate at the retained leaf preparation. -/
private theorem negative_source (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    negativeSources.get root = -((ChordPaths.geometry.get root).source index).edge.realPart :=
  (vectorOfFn_apply _ root).trans
    (congrArg (fun value : CoordinatePolynomial => -value) (source_coordinates root index).1.symm)

/-- Compute only each missing negated chord coordinate table from its already retained preparation. -/
private def negativeTargets : DependentVector CoordinateRow := .ofFn fun root => vectorOfFn fun index =>
  -((ChordPaths.geometry.get root).preparations.get index).edge.realPart

/-- Each target negation has the complete original prepared-coordinate equation. -/
private theorem negative_target (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (negativeTargets.get root).get index = -((ChordPaths.geometry.get root).preparations.get index).edge.realPart := by
  dsimp only [negativeTargets]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Retain the missing derivative of each original negated source coordinate once across its leaf family. -/
private def negativeSourceDerivatives : VectorData CoordinatePolynomial 3 := vectorOfFn fun root =>
  Derivative.derivative (negativeSources.get root)

/-- The retained negative source derivative belongs to the same original viewed coordinate. -/
private theorem negative_source_derivative (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    negativeSourceDerivatives.get root =
      Derivative.derivative (-((ChordPaths.geometry.get root).source index).edge.realPart) :=
  (vectorOfFn_apply _ root).trans (congrArg Derivative.derivative (negative_source root index))

/-- Retain only the missing derivatives of the already saved negated chord-coordinate tables. -/
private def negativeTargetDerivatives : DependentVector CoordinateRow := .ofFn fun root => vectorOfFn fun index =>
  Derivative.derivative ((negativeTargets.get root).get index)

/-- The retained negative target derivative belongs to the same original saved coordinate. -/
private theorem negative_target_derivative (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (negativeTargetDerivatives.get root).get index =
      Derivative.derivative (-((ChordPaths.geometry.get root).preparations.get index).edge.realPart) := by
  dsimp only [negativeTargetDerivatives]
  exact (ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index).trans
    (congrArg Derivative.derivative (negative_target root index))

/-- Paired selected-coordinate rows retain both original curves at each actual leaf occurrence. -/
private def PairedCoordinates (root : Fin 3) :=
  VectorData (VectorData CoordinatePolynomial 2) (Covered.leaves.get root).length

/-- Cache both genuine strict pivots once from the same original prepared-coordinate fields. -/
private def pivots : DependentVector PairedCoordinates := .ofFn fun root => vectorOfFn fun index =>
  vectorOfFn fun side : Fin 2 => if (axes.get root).get index then
    (pairedPrepared root index side).edge.imagPart else (pairedPrepared root index side).edge.realPart

/-- Every pivot table retains the chosen original coordinate and both prepared parents. -/
private theorem pivots_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((pivots.get root).get index).get side) = if (axes.get root).get index then
      (pairedPrepared root index side).edge.imagPart else (pairedPrepared root index side).edge.realPart := by
  dsimp only [pivots]
  refine (congrArg (fun row : VectorData CoordinatePolynomial 2 => row.get side)
    (ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)).trans ?_
  exact vectorOfFn_apply _ side

/-- Cache the oriented transverse tables, sharing the same negative source table across all original leaves. -/
private def transverses : DependentVector PairedCoordinates := .ofFn fun root => vectorOfFn fun index =>
  .cons (if (axes.get root).get index then negativeSources.get root else (pairedPrepared root index 0).edge.imagPart)
    (.cons (if (axes.get root).get index then (negativeTargets.get root).get index else
      (pairedPrepared root index 1).edge.imagPart) .nil)

/-- Every oriented transverse retains its exact original prepared-coordinate sign. -/
private theorem transverses_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((transverses.get root).get index).get side) = if (axes.get root).get index then
      -(pairedPrepared root index side).edge.realPart else (pairedPrepared root index side).edge.imagPart := by
  dsimp only [transverses]
  refine (congrArg (fun row : VectorData CoordinatePolynomial 2 => row.get side)
    (ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)).trans ?_
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) side
  · cases selected : (axes.get root).get index
    · rfl
    · exact negative_source root index
  · cases selected : (axes.get root).get index
    · rfl
    · exact negative_target root index

/-- Cache pivot derivatives only by reading the two same original formal derivative banks. -/
private def pivotDerivatives : DependentVector PairedCoordinates := .ofFn fun root => vectorOfFn fun index =>
  vectorOfFn fun side : Fin 2 => if (axes.get root).get index then
    (((partials.get root).get index).get side).get 1 else (((partials.get root).get index).get side).get 0

/-- The selected pivot derivative retains the exact original formal derivative equation. -/
private theorem pivot_derivatives (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((pivotDerivatives.get root).get index).get side) =
      Derivative.derivative (((pivots.get root).get index).get side) := by
  dsimp only [pivotDerivatives]
  refine (congrArg (fun row : VectorData CoordinatePolynomial 2 => row.get side)
    (ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)).trans ?_
  rewrite [vectorOfFn_apply, pivots_original root index side]
  cases selected : (axes.get root).get index
  · exact real_partial root index side
  · exact imaginary_partial root index side

/-- Cache transverse derivatives from original positive partials and saved negative-coordinate tables. -/
private def transverseDerivatives : DependentVector PairedCoordinates := .ofFn fun root => vectorOfFn fun index =>
  .cons (if (axes.get root).get index then negativeSourceDerivatives.get root else (Corners.partials.get root).get 1)
    (.cons (if (axes.get root).get index then (negativeTargetDerivatives.get root).get index else
      ((targetPartials.get root).get index).get 1) .nil)

/-- The selected transverse derivative retains the actual negative or positive original coordinate equation. -/
private theorem transverse_derivatives (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((transverseDerivatives.get root).get index).get side) =
      Derivative.derivative (((transverses.get root).get index).get side) := by
  dsimp only [transverseDerivatives]
  refine (congrArg (fun row : VectorData CoordinatePolynomial 2 => row.get side)
    (ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index)).trans ?_
  rewrite [transverses_original root index side]
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) side
  · cases selected : (axes.get root).get index
    · exact (congrArg (fun row : VectorData PartialBank 2 => (row.get 0).get 1)
        (partials_readback root index)).symm.trans (imaginary_partial root index 0)
    · exact negative_source_derivative root index
  · cases selected : (axes.get root).get index
    · exact (congrArg (fun row : VectorData PartialBank 2 => (row.get 1).get 1)
        (partials_readback root index)).symm.trans (imaginary_partial root index 1)
    · exact negative_target_derivative root index

/-- Scalar floor rows retain the actual original strict-leaf occurrence count. -/
private def FloorRow (root : Fin 3) := VectorData Rational (Covered.leaves.get root).length

/-- Retain the original strict source floors once before quotient and common-source construction. -/
private def sourceFloors : DependentVector FloorRow := .ofFn fun root => vectorOfFn fun index =>
  ((Covered.leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor

/-- Every retained source floor is the exact same old successful coordinate-certificate reading. -/
private theorem source_floor (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (sourceFloors.get root).get index = ((ChordPaths.geometry.get root).cell index).pivotCertificate.squaredFloor := by
  have original : (sourceFloors.get root).get index =
      ((Covered.leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
    dsimp only [sourceFloors]
    exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index
  exact original.trans (((ChordPaths.geometry.get root).cell_squaredFloor index).trans
    ((Covered.banks.get root).cell_squaredFloor index)).symm

/-- The exact existing slope-source tuple keeps the same paired curve, jet, strict-coordinate and endpoint owners. -/
private abbrev Slopes (root : Fin 3) := SlopeSources (pairedCurves root) (pairedIntervals root) (pairedPrepared root)
  (ChordPaths.geometry.get root).cell (ChordPaths.geometry.get root).first (ChordPaths.geometry.get root).last
  (axes.get root) (pivots.get root) (transverses.get root) (pivotDerivatives.get root) (transverseDerivatives.get root)

/-- Construct only missing paired quotient Values and common symmetric-kernel numeric/programme caches. -/
private def slopeAt (root : Fin 3) : Slopes root :=
  SlopeSources.ofCaches (pairedCurves root) (pairedIntervals root) (pairedPrepared root)
    (ChordPaths.geometry.get root).cell (ChordPaths.geometry.get root).first (ChordPaths.geometry.get root).last
    (axes.get root) (pivots.get root) (transverses.get root) (pivotDerivatives.get root)
    (transverseDerivatives.get root) (axis_original root) (pivots_original root) (transverses_original root)
    (pivot_derivatives root) (transverse_derivatives root)
    (fun index => (sourceFloors.get root).get index) (ChordPaths.geometry.get root).minima
    (source_floor root) (fun index =>
      ((ChordPaths.geometry.get root).minima_source index).trans
        (congrArg (fun axis : Bool => min
          ((if axis then ((ChordPaths.geometry.get root).first index).im else
            ((ChordPaths.geometry.get root).first index).re) ^ 2)
          ((if axis then ((ChordPaths.geometry.get root).last index).im else
            ((ChordPaths.geometry.get root).last index).re) ^ 2)) (axis_original root index).symm))

/-- Retain all paired quotient and symmetric-source banks before any local comparison callback. -/
private def slopes : DependentVector Slopes := .ofFn slopeAt

/-- Every complete slope-source bank retains the same original supplied-coordinate constructor. -/
private theorem slope_original (root : Fin 3) : slopes.get root = slopeAt root := DependentVector.ofFn_get _ root

/-- Common programme rows retain the same original strict-leaf occurrence count. -/
private def ProgramRow (root : Fin 3) := VectorData RefinementProgram (Covered.leaves.get root).length

/-- Retain only the missing half-scaled symmetric-kernel programmes before paid comparison callbacks. -/
private def common : DependentVector ProgramRow := .ofFn fun root => vectorOfFn fun index =>
  ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical)

/-- Every common programme keeps the exact same saved symmetric-source pointer and true half factor. -/
private theorem common_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (common.get root).get index =
      ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) := by
  dsimp only [common]
  exact ofFn_vectorOfFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Genuine retained symmetric sources admit the actual positive-parameter common ratio coefficient. -/
private theorem common_admitted (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((common.get root).get index).Admits (fun time =>
      (⟨2 * (slopes.get root).radii index /
        (1 + (1 : Rational) * (-(slopes.get root).radii index + 2 * (slopes.get root).radii index * time) ^ 2),
        0⟩ : Canonical)) := by
  have actual := Circle.Source.interval_half_admits_ofSource
    (-(slopes.get root).radii index) ((slopes.get root).radii index) _ _ _
    ((slopes.get root).sources.get index) ((common.get root).get index) (common_original root index)
  exact actual.congr (fun time _ _ => by
    rewrite [show (slopes.get root).radii index - -(slopes.get root).radii index =
      2 * (slopes.get root).radii index by ring1, Purelib.Data.Rat.Fraction.Field.one_mul]
    rfl)

/-- The chosen pivot rows keep the same original strict-cell axis used by the existing quadratic engine. -/
private theorem chosen_pivots (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((pivots.get root).get index).get side) = if ((ChordPaths.geometry.get root).cell index).axis then
      (pairedPrepared root index side).edge.imagPart else (pairedPrepared root index side).edge.realPart :=
  (pivots_original root index side).trans
    (congrArg (fun axis : Bool => if axis then (pairedPrepared root index side).edge.imagPart else
      (pairedPrepared root index side).edge.realPart) (axis_original root index))

/-- The same original oriented transverse is precisely the genuine negative-real-over-parameter table. -/
private theorem weighted_transverses (root : Fin 3) (index : Fin (Covered.leaves.get root).length) (side : Fin 2) :
    (((transverses.get root).get index).get side) = if ((ChordPaths.geometry.get root).cell index).axis then
      DensePolynomial.scale (-1 / (1 : Rational)) (pairedPrepared root index side).edge.realPart else
        (pairedPrepared root index side).edge.imagPart := by
  have negativeScale (polynomial : CoordinatePolynomial) :
      DensePolynomial.scale (-1 / (1 : Rational)) polynomial = -polynomial :=
    (congrArg (fun scalar : Rational => DensePolynomial.scale scalar polynomial)
      (by decide : (-1 / (1 : Rational)) = -1)).trans
      ((DensePolynomial.scale_neg_left 1 polynomial).trans
        ((congrArg (fun value : CoordinatePolynomial => -value) (DensePolynomial.scale_one_left polynomial)).trans
          (DensePolynomial.neg_normalize polynomial)))
  have original := transverses_original root index side
  rewrite [axis_original root index] at original
  cases selected : ((ChordPaths.geometry.get root).cell index).axis
  · rewrite [selected] at original
    exact original
  · rewrite [selected] at original
    exact original.trans (negativeScale (pairedPrepared root index side).edge.realPart).symm

/-- The original opaque radius cache has its genuine quotient/floor-plus-unit scalar reading. -/
private theorem radius_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (slopes.get root).radii index =
      (((slopes.get root).values.get index).get 0).numeratorBounds.value /
        ((ChordPaths.geometry.get root).cell index).pivotCertificate.squaredFloor + 1 :=
  ((slopes.get root).radius_original index).trans
    ((congrArg (fun floor : Rational => Path.HalfPlane.ratioRadius
      (((slopes.get root).values.get index).get 0).numeratorBounds floor)
        ((slopes.get root).sourceFloor_original index)).trans
      (Path.HalfPlane.ratioRadius_original _ _))

/-- The original cover-source adopter preserves each complete original physical-leaf programme pointer. -/
private theorem leaf_program (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((Covered.sources.get root).get index).program = ((Covered.banks.get root).sources.get index).program :=
  (congrArg (fun row : Covered.SourceRow root => (row.get index).program) (Covered.sources_original root)).symm

/-- Complete leaf-observer rows keep the exact adopted original programme as their correctness-bearing index. -/
private def LeafObservationRow (root : Fin 3) := DependentVector fun index : Fin (Covered.leaves.get root).length =>
  ((Covered.banks.get root).sources.get index).program.Observation

/-- Adopt the same complete original leaf observations through only their exact programme equality. -/
private def leafObservations : DependentVector LeafObservationRow := .ofFn fun root => .ofFn fun index =>
  Eq.mp (congrArg RefinementProgram.Observation (leaf_program root index)) ((Covered.observations.get root).get index)

/-- Each leaf view is the exact original complete observation transport and evaluates no observation factory. -/
private theorem leaf_observation_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (leafObservations.get root).get index =
      Eq.mp (congrArg RefinementProgram.Observation (leaf_program root index))
        ((Covered.observations.get root).get index) := by
  dsimp only [leafObservations]
  exact ofFn_ofFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Exact programme-index transport retains the whole same original leaf observation and both of its controllers. -/
private theorem leaf_observation_retained (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    HEq ((leafObservations.get root).get index) ((Covered.observations.get root).get index) := by
  have retained {first last : RefinementProgram} (same : first = last) (actual : first.Observation) :
      HEq (Eq.mp (congrArg RefinementProgram.Observation same) actual) actual := by
    cases same
    rfl
  exact (heq_of_eq (leaf_observation_original root index)).trans
    (retained (leaf_program root index) ((Covered.observations.get root).get index))

/-- Exact programme-index transport retains the same original leaf output head. -/
private theorem leaf_output (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    ((leafObservations.get root).get index).output = ((Covered.observations.get root).get index).output := by
  have retained {first last : RefinementProgram} (same : first = last) (actual : first.Observation) :
      (Eq.mp (congrArg RefinementProgram.Observation same) actual).output = actual.output := by
    cases same
    rfl
  exact (congrArg (fun actual : ((Covered.banks.get root).sources.get index).program.Observation => actual.output)
    (leaf_observation_original root index)).trans
      (retained (leaf_program root index) ((Covered.observations.get root).get index))

/-- Local paid relations retain the original physical leaf and new genuine endpoint-chord observation owners. -/
@[expose] public def Meaning (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :=
  NamedEquivalent ((Covered.observations.get root).get index).output.name
    ((ChordPaths.observations.get root).get index).output.name

/-- Pay the genuine paired quotient discrepancy with both same saved original programme observations. -/
public def compareAt (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : Meaning root index := by
  let actual := (ChordPaths.geometry.get root).quadratic_output_equivalent_ofObservations index
    (by decide) (ChordPaths.domain root index)
    ((ChordPaths.expressions.get root).get index) (ChordPaths.expression_original root index)
    ((ChordPaths.ceilings.get root).get index) (ChordPaths.ceiling_original root index)
    ((ChordPaths.numerators.get root).get index) (ChordPaths.numerator_original root index)
    ((ChordPaths.sources.get root).get index) (Corners.partials.get root) (Corners.partials_original root)
    (Corners.expression_original root) (fun leaf time _ _ =>
      Corners.defined root ((Covered.physical root leaf).start +
        ((Covered.physical root leaf).finish - (Covered.physical root leaf).start) * time))
    ((partials.get root).get index) (partials_original root index)
    ((pivots.get root).get index) ((transverses.get root).get index)
    ((pivotDerivatives.get root).get index) ((transverseDerivatives.get root).get index)
    (chosen_pivots root index) (weighted_transverses root index)
    (pivot_derivatives root index) (transverse_derivatives root index)
    (fun side => ((slopes.get root).values.get index).get side)
    ((slopes.get root).radii index) ((slopes.get root).factors index) (radius_original root index)
    ((slopes.get root).factor_original index) ((common.get root).get index) (common_admitted root index)
    ((leafObservations.get root).get index) ((ChordPaths.observations.get root).get index)
  exact Eq.mp (congrArg (fun output : CoherentNamed => NamedEquivalent output.name
    ((ChordPaths.observations.get root).get index).output.name) (leaf_output root index)) actual

/-- Paid comparison rows retain every original strict-leaf occurrence without changing its order or sign. -/
@[expose] public def MeaningRow (root : Fin 3) := DependentVector (Meaning root)

/-- Retain each newly required physical-leaf-to-chord paid comparison once before canonical consumers. -/
@[expose] public def meanings : DependentVector MeaningRow := .ofFn fun root => .ofFn (compareAt root)

/-- Every actual paid local comparison keeps its complete original saved-observation constructor. -/
private theorem meaning_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (meanings.get root).get index = compareAt root index := by
  dsimp only [meanings]
  exact ofFn_ofFn_get (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

end Raw.Covered.ChordComparison

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
