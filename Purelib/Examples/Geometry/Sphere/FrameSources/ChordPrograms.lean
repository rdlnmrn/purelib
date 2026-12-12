module
import Purelib.Approximation.Matrix.Operational.Named

public import Purelib.Examples.Geometry.Sphere.FrameSources

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Partition.Affine
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Integration.Program.Gaussian.Scale

import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Phase
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace.Source
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Coefficients
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.Flatten
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Integration.Partition.Interval.Coverage
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# FrameSources on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Adopt the same existing quotient chord geometry; no curve/preparation/scan bank is reconstructed. -/
public abbrev geometry := chordRows

/-- Genuine original quotient denominators remain nonzero throughout every same physical leaf. -/
public theorem domains (quarter : Quadrant) (index : Fin (leaves.get quarter).length) (time : Rational)
    (_inside : ((leaves.get quarter)[index.val]'index.isLt).1.Contains time) :
    (traces.get quarter).output.outputCurve.denominatorAt time ≠ 0 := defined quarter time

/-- Compute only the missing source coefficient arrays from the same shared geometric endpoint and floor caches. -/
public def coefficients : DependentVector (fun side => SegmentSources.Coefficients
    (geometry.get side).first (geometry.get side).last (geometry.get side).minima) := .ofFn fun side =>
  let actual := geometry.get side
  SegmentSources.Coefficients.prepare actual.first actual.last actual.minima
/-- The raw chord source bank retains its same original physical source cells and exact quotient-cache indices. -/
@[expose] public def Bank (side : Fin 4) : Type 1 := SegmentSources
  (fun _ => (traces.get side).output.outputCurve)
  (fun index => ((leaves.get side)[index.val]'index.isLt).1)
  (geometry.get side).source (geometry.get side).cell (geometry.get side).first (geometry.get side).last
  (geometry.get side).first_point (geometry.get side).last_point (domains side)
  (geometry.get side).curves (geometry.get side).curves_original
  (fun index => (geometry.get side).preparations.get index)
  (geometry.get side).pivots (geometry.get side).pivots_source (geometry.get side).minima
  (coefficients.get side).ceilings (geometry.get side).minima_source (coefficients.get side).ceiling_original
  (coefficients.get side).expressions (coefficients.get side).expression_original
  (coefficients.get side).numeratorBounds (coefficients.get side).numerator_original
  (coefficients.get side).reciprocals (coefficients.get side).reciprocal_original
  (coefficients.get side).scaledNumerators (coefficients.get side).residuals
  (coefficients.get side).scaled_original (coefficients.get side).residual_original
  (coefficients.get side).blocks (coefficients.get side).block_original
/-- Genuine retained physical geometry derives only the missing original raw-chord programs, views and heads. -/
private def prepare (side : Fin 4) : Bank side := SegmentSources.ofCoefficients
  (fun _ => (traces.get side).output.outputCurve)
  (fun index => ((leaves.get side)[index.val]'index.isLt).1)
  (geometry.get side).source (geometry.get side).cell (geometry.get side).first (geometry.get side).last
  (geometry.get side).first_point (geometry.get side).last_point (domains side)
  (geometry.get side).curves (geometry.get side).curves_original
  (fun index => (geometry.get side).preparations.get index)
  (geometry.get side).pivots (geometry.get side).pivots_source (geometry.get side).minima
  (geometry.get side).minima_source (coefficients.get side)
/-- Retain all four missing original raw-chord source banks outside later comparison and observation callbacks. -/
public def chordSources : DependentVector Bank := .ofFn prepare
/-- Every retained original raw chord program has its genuine actual physical angular admission. -/
public theorem admitted (side : Fin 4) (index : Fin (leaves.get side).length) :
    ((chordSources.get side).programs index).Admits
      (((geometry.get side).preparations.get index).turningCoefficient 1) :=
  (chordSources.get side).admitted index
namespace Slope
open Purelib.Polynomial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
variable (root : Fin 4)
/-- The same original source and chord curves retain their actual pair positions. -/
@[expose] public def pairedCurves (index : Fin (leaves.get root).length) (side : Fin 2) :=
  if side = 0 then (traces.get root).output.outputCurve else (geometry.get root).curves index
/-- The genuine physical leaf and unit chord intervals remain distinct. -/
@[expose] public def pairedIntervals (index : Fin (leaves.get root).length) (side : Fin 2) : Interval.Bounds :=
  if side = 0 then ((leaves.get root)[index.val]'index.isLt).1 else ⟨0, 1, by decide⟩
/-- Both paired preparations are exact views of the already retained original geometric objects. -/
@[expose] public def pairedPrepared (index : Fin (leaves.get root).length) (side : Fin 2) :
    Prepared (pairedCurves root index side)
      (pairedIntervals root index side).lower (pairedIntervals root index side).upper :=
  if zero : side = 0 then by
    subst side
    exact (geometry.get root).source index
  else by
    have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    exact (geometry.get root).preparations.get index
/-- Retain only the missing actual chord derivative banks outside later quotient and sample callbacks. -/
private def targetPartials : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => ((geometry.get root).preparations.get index).edge.derivatives
/-- Each source leaf retains the same original physical Trace derivative tables. -/
private theorem sourcePartials_original (index : Fin (leaves.get root).length) :
    (traces.get root).output.edgePartials = ((geometry.get root).source index).edge.derivatives := by
  have viewed := congrArg (fun edge => edge.derivatives) ((geometry.get root).source_edge index)
  have restricted := congrArg (fun value : Prepared
      (traces.get root).output.outputCurve ((physical.get root) index).start ((physical.get root) index).finish =>
    value.edge.derivatives) ((banks.get root).pieces_original index)
  exact (traces.get root).output.edgePartials_eq.trans (viewed.trans restricted).symm
/-- Paired derivative rows retain the original Trace table and the saved missing chord table. -/
private def partials : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData (VectorData CoordinatePolynomial 2) 2) (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then (traces.get root).output.edgePartials else (targetPartials.get root) index
/-- Both paired derivative rows have their exact original preparation equations. -/
private theorem partials_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (partials.get root index) side = (pairedPrepared root index side).edge.derivatives := by
  by_cases zero : side = 0
  · subst side
    dsimp only [partials]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    exact sourcePartials_original root index
  · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
    subst side
    dsimp only [partials]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
    change (targetPartials.get root).get index = ((geometry.get root).preparations.get index).edge.derivatives
    dsimp only [targetPartials]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    rfl
/-- The exact supplied real-coordinate partial reads its original formal derivative. -/
private theorem realPartial_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((partials.get root index) side).get 0 = Dense.Derivative.derivative
      (pairedPrepared root index side).edge.realPart := by
  rewrite [partials_original]
  dsimp only [Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_left (by decide)]
  rfl
/-- The exact supplied imaginary-coordinate partial reads its original formal derivative. -/
private theorem imaginaryPartial_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((partials.get root index) side).get 1 = Dense.Derivative.derivative
      (pairedPrepared root index side).edge.imagPart := by
  rewrite [partials_original]
  dsimp only [Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_right (by decide)]
  rfl
/-- Original successful source cells retain their same coordinate selection in one finite array. -/
public def axes : DependentVector (fun root : Fin 4 => VectorData Bool (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => ((geometry.get root).cell index).axis
/-- Each retained axis row belongs to the same original strict source cell. -/
private theorem axes_original (index : Fin (leaves.get root).length) :
    (axes.get root) index = ((geometry.get root).cell index).axis := by
  dsimp only [axes]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Both original selected pivot coefficient rows are retained once. -/
public def pivots : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
  if (axes.get root) index then (pairedPrepared root index side).edge.imagPart else
    (pairedPrepared root index side).edge.realPart
/-- Both oriented transverse coefficient rows retain their genuine chosen sign. -/
public def transverses : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
  if (axes.get root) index then -(pairedPrepared root index side).edge.realPart else
    (pairedPrepared root index side).edge.imagPart
/-- The selected pivot rows keep their original preparation readbacks. -/
private theorem pivots_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (pivots.get root index) side = if (axes.get root) index then (pairedPrepared root index side).edge.imagPart else
      (pairedPrepared root index side).edge.realPart := by
  dsimp only [pivots]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  rfl
/-- The oriented transverse rows keep their original preparation readbacks. -/
private theorem transverses_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (transverses.get root index) side = if (axes.get root) index then
      -(pairedPrepared root index side).edge.realPart else
      (pairedPrepared root index side).edge.imagPart := by
  dsimp only [transverses]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  rfl
/-- The source selected pivot is the same original strict-cell coefficient table. -/
private theorem sourcePivot_original (index : Fin (leaves.get root).length) :
    (pivots.get root index) 0 = ((geometry.get root).cell index).pivot := by
  rewrite [pivots_original,
    show (axes.get root) index = ((geometry.get root).cell index).axis from axes_original root index]
  exact ((geometry.get root).cell index).pivot_axis.symm
/-- The source oriented transverse is the same original strict-cell coefficient table. -/
private theorem sourceTransverse_original (index : Fin (leaves.get root).length) :
    (transverses.get root index) 0 = ((geometry.get root).cell index).transverse := by
  rewrite [transverses_original,
    show (axes.get root) index = ((geometry.get root).cell index).axis from axes_original root index]
  exact ((geometry.get root).cell index).transverse_axis.symm
/-- Share the one missing formally negated-coordinate derivative for each original Trace across every leaf. -/
private def negativeSourceDerivatives : VectorData CoordinatePolynomial 4 := vectorOfFn fun root =>
  Dense.Derivative.derivative (-(traces.get root).output.outputPrepared.edge.realPart)
/-- Retain each missing formally negated chord-coordinate derivative outside the sample callbacks. -/
private def negativeTargetDerivatives : DependentVector (fun root : Fin 4 =>
    VectorData CoordinatePolynomial (leaves.get root).length) := .ofFn fun root => vectorOfFn fun index =>
  Dense.Derivative.derivative (-((geometry.get root).preparations.get index).edge.realPart)
/-- Every source leaf reads the same cached formally negated-coordinate derivative. -/
private theorem negativeSource_original (index : Fin (leaves.get root).length) :
    negativeSourceDerivatives.get root = Dense.Derivative.derivative
      (-((geometry.get root).source index).edge.realPart) := by
  have viewed := congrArg (fun edge => Dense.Derivative.derivative (-edge.realPart))
    ((geometry.get root).source_edge index)
  have restricted := congrArg (fun value : Prepared
      (traces.get root).output.outputCurve ((physical.get root) index).start ((physical.get root) index).finish =>
    Dense.Derivative.derivative (-value.edge.realPart)) ((banks.get root).pieces_original index)
  exact (vectorOfFn_apply _ root).trans (viewed.trans restricted).symm
/-- Pivot derivatives read the same supplied original positive-coordinate partials. -/
public def pivotDerivatives : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 => if (axes.get root) index then
    ((partials.get root index) side).get 1 else
    ((partials.get root index) side).get 0
/-- Oriented transverse derivatives read only retained positive or formally negated-coordinate tables. -/
public def transverseDerivatives : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData CoordinatePolynomial 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 => if (axes.get root) index then
    (if side = 0 then negativeSourceDerivatives.get root else (negativeTargetDerivatives.get root) index)
  else ((partials.get root index) side).get 1
/-- Every pivot derivative retains its genuine formal table equation without recomputation. -/
private theorem pivotDerivatives_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (pivotDerivatives.get root index) side = Dense.Derivative.derivative ((pivots.get root index) side) := by
  dsimp only [pivotDerivatives]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply, pivots_original]
  cases chosen : (axes.get root) index
  · exact realPartial_original root index side
  · exact imaginaryPartial_original root index side
/-- Every oriented transverse derivative retains its genuine formal table equation. -/
private theorem transverseDerivatives_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    (transverseDerivatives.get root index) side = Dense.Derivative.derivative ((transverses.get root index) side) := by
  dsimp only [transverseDerivatives]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply, transverses_original]
  cases chosen : (axes.get root) index
  · exact imaginaryPartial_original root index side
  · by_cases zero : side = 0
    · subst side
      exact negativeSource_original root index
    · have one : side = 1 := ((by decide : ∀ value : Fin 2, value = 0 ∨ value = 1) side).resolve_left zero
      subst side
      change (negativeTargetDerivatives.get root).get index = Dense.Derivative.derivative
        (-((geometry.get root).preparations.get index).edge.realPart)
      dsimp only [negativeTargetDerivatives]
      rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
      rfl
open Purelib.Data.List
/-- The original cached source-floor list has the exact same retained leaf occurrence length. -/
private theorem sourceFloors_length : (floorLists.get root).length = (leaves.get root).length := by
  dsimp only [floorLists]
  rewrite [vectorOfFn_apply]
  exact Map.length_map _ _
/-- Read one already retained original source floor without reevaluating a sign certificate or Horner bound. -/
private def sourceFloor (index : Fin (leaves.get root).length) : Rational :=
  (floorLists.get root)[index.val]'((sourceFloors_length root).symm ▸ index.isLt)
/-- Each saved floor belongs to the same original strict source-cell view. -/
private theorem sourceFloor_original (index : Fin (leaves.get root).length) :
    sourceFloor root index = ((geometry.get root).cell index).pivotCertificate.squaredFloor := by
  have original : floorLists.get root = (leaves.get root).map
      (fun leaf => leaf.2.pivotCertificate.squaredFloor) := vectorOfFn_apply _ root
  have actual : sourceFloor root index =
      ((leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
    have read (values : List Rational)
        (same : values = (leaves.get root).map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
        (bound : index.val < values.length) : values[index.val]'bound =
          ((leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
      cases same
      exact Map.getElem_map _ _ index.val index.isLt bound
    exact read (floorLists.get root) original ((sourceFloors_length root).symm ▸ index.isLt)
  exact actual.trans (((geometry.get root).cell_squaredFloor index).trans
    ((banks.get root).cell_squaredFloor index)).symm
/-- The original slope-source owner remains indexed by the same actual retained paired coefficient rows. -/
public abbrev SlopeBank (root : Fin 4) := SlopeSources (pairedCurves root) (pairedIntervals root)
  (pairedPrepared root) (geometry.get root).cell (geometry.get root).first (geometry.get root).last
  (axes.get root) (pivots.get root) (transverses.get root) (pivotDerivatives.get root)
  (transverseDerivatives.get root)
/-- Construct only the missing original slope stages on the same retained paired rows. -/
private def prepareSlopes : SlopeBank root := SlopeSources.ofCaches
  (pairedCurves root) (pairedIntervals root) (pairedPrepared root)
  (geometry.get root).cell (geometry.get root).first (geometry.get root).last
  (axes.get root) (pivots.get root) (transverses.get root)
  (pivotDerivatives.get root) (transverseDerivatives.get root) (axes_original root) (pivots_original root)
  (transverses_original root) (pivotDerivatives_original root) (transverseDerivatives_original root)
  (sourceFloor root) (geometry.get root).minima (sourceFloor_original root) (by
    intro index
    rewrite [show (axes.get root) index = ((geometry.get root).cell index).axis from axes_original root index]
    exact (geometry.get root).minima_source index)
/-- Retain all four actual common-primitive slope banks before any comparison callback reads their fields. -/
public def slopes : DependentVector SlopeBank := .ofFn prepareSlopes
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Approximation.Gaussian.Coherent.Additive
/-- Paired program rows retain the original physical-leaf and raw-chord program pointers. -/
private def programs : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData RefinementProgram 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then ((banks.get root).sources.get index).program else (chordSources.get root).programs index
/-- Every paired program position reads its same original physical or chord source cache. -/
private theorem programs_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((programs.get root) index) side = if side = 0 then ((banks.get root).sources.get index).program else
      (chordSources.get root).programs index := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply, vectorOfFn_apply]
  rfl
/-- Equal interval adoption preserves each same original affine-source tuple and program pointer. -/
private def sourceViews (index : Fin (leaves.get root).length) :=
  ((banks.get root).sources.get index).cast (target := raw.get root) rfl (physical_original root index)
/-- The adopted affine source is the same retained original physical-leaf program. -/
private theorem sourceViews_program (index : Fin (leaves.get root).length) :
    (sourceViews root index).program = ((banks.get root).sources.get index).program :=
  ((banks.get root).sources.get index).cast_program rfl (physical_original root index)
/-- Same-edge and endpoint-index laws identify the retained physical source's original raw expression. -/
private theorem sourceRaw_original (index : Fin (leaves.get root).length) :
    raw.get root = (pairedPrepared root index 0).turningExpression ((partials.get root index) 0) 1 := by
  have partialsSame : (partials.get root index) 0 = (traces.get root).output.edgePartials :=
    (partials_original root index 0).trans (sourcePartials_original root index).symm
  have viewed := ((geometry.get root).source index).turningExpression_eq_of_edge
    ((banks.get root).pieces.get index) ((geometry.get root).source_edge index) (traces.get root).output.edgePartials 1
  have restricted := congrArg (fun value : Prepared (traces.get root).output.outputCurve
      ((physical.get root) index).start ((physical.get root) index).finish =>
    value.turningExpression (traces.get root).output.edgePartials 1) ((banks.get root).pieces_original index)
  have original : ((geometry.get root).source index).turningExpression (traces.get root).output.edgePartials 1 =
      (traces.get root).output.outputPrepared.turningExpression (traces.get root).output.edgePartials 1 :=
    viewed.trans (restricted.trans ((traces.get root).output.outputPrepared.turningExpression_restrict
      (traces.get root).output.edgePartials 1 ((physical.get root) index).start ((physical.get root) index).finish))
  exact (vectorOfFn_apply _ root).trans (original.symm.trans
    (congrArg (fun bank => ((geometry.get root).source index).turningExpression bank 1) partialsSame.symm))
/-- The common primitive programs scale only the same retained symmetric kernel source programs. -/
private def common : DependentVector (fun root : Fin 4 =>
    VectorData RefinementProgram (leaves.get root).length) := .ofFn fun root => vectorOfFn fun index =>
  ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical)
/-- Reuse the same already retained original bounded position bank. -/
public abbrev positions := Radial.positions
/-- Retain each original physical source program word once. -/
private def sourceWord : VectorData (List RefinementProgram) 4 := vectorOfFn fun root => (banks.get root).word
/-- Retain each same ordered original raw-chord program word once. -/
public def targetWord : VectorData (List RefinementProgram) 4 := vectorOfFn fun root =>
  List.ofFn (chordSources.get root).programs
/-- Fold the original already saved physical source heads once. -/
public def sourceOutput : VectorData CoherentNamed 4 := vectorOfFn fun root => (banks.get root).outputSum
/-- Fold the original already saved chord heads once, without calling any output factory. -/
public def targetOutput : VectorData CoherentNamed 4 := vectorOfFn fun root =>
  Sum.sumList (List.ofFn (chordSources.get root).heads)
/-- Retain each missing complete physical source-word geometry once. -/
private def sourceGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun root =>
  RefinementProgram.geometricSum (sourceWord.get root)
/-- Retain each missing complete chord-word geometry once. -/
public def targetGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun root =>
  RefinementProgram.geometricSum (targetWord.get root)
/-- The saved physical head fold belongs to its same original retained source-program word. -/
private theorem sourceOutput_original : sourceOutput.get root =
    RefinementProgram.outputSum (sourceWord.get root) := by
  have original : sourceWord.get root = (banks.get root).word := vectorOfFn_apply _ root
  exact (vectorOfFn_apply _ root).trans ((banks.get root).outputSum_original.trans
    (congrArg RefinementProgram.outputSum original.symm))
/-- The saved chord head fold belongs to its same original retained chord-program word. -/
public theorem targetOutput_original : targetOutput.get root =
    RefinementProgram.outputSum (targetWord.get root) := by
  rewrite [show targetOutput.get root = Sum.sumList (List.ofFn (chordSources.get root).heads) from
      vectorOfFn_apply _ root,
    show targetWord.get root = List.ofFn (chordSources.get root).programs from vectorOfFn_apply _ root,
    RefinementProgram.outputSum_eq_sumList, map_ofFn]
  exact congrArg Sum.sumList (ofFn_congr (fun index => (chordSources.get root).head_original index))
/-- The same actual positions select exactly the saved physical source word. -/
private theorem sourceWord_original : (positions.get root).map
    (fun index => ((programs.get root) index) 0) = sourceWord.get root := by
  rewrite [show positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      (Radial.positions_original root).trans (geometry.get root).positions_original,
    show sourceWord.get root = (banks.get root).word from vectorOfFn_apply _ root,
    (banks.get root).word_original, map_ofFn]
  exact ofFn_congr (fun index => programs_original root index 0)
/-- The same actual positions select exactly the saved raw-chord source word. -/
private theorem targetWord_original : (positions.get root).map
    (fun index => ((programs.get root) index) 1) = targetWord.get root := by
  rewrite [show positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      (Radial.positions_original root).trans (geometry.get root).positions_original,
    show targetWord.get root = List.ofFn (chordSources.get root).programs from vectorOfFn_apply _ root, map_ofFn]
  exact ofFn_congr (fun index => programs_original root index 1)
/-- The retained common program reads the same symmetric kernel source and its genuine half factor. -/
private theorem common_original (index : Fin (leaves.get root).length) :
    (common.get root) index = ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) := by
  dsimp only [common]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Bundled per-occurrence charts, laws, endpoints and programs for one side root's leaf/chord word. -/
private def wordEntries (index : Fin (leaves.get root).length) : SegmentOccurrence :=
  ⟨⟨pairedCurves root index, pairedIntervals root index, pairedPrepared root index, (axes.get root) index,
      fun side => (partials.get root index) side, partials_original root index,
      fun side => (pivots.get root index) side, fun side => (transverses.get root index) side,
      fun side => (pivotDerivatives.get root index) side,
      fun side => (transverseDerivatives.get root index) side⟩,
    ⟨⟨(slopes.get root).radii index, (slopes.get root).factors index,
        fun side => ((slopes.get root).values.get index).get side, fun side => (slopes.get root).floors index side⟩,
      ⟨pivots_original root index, transverses_original root index,
        pivotDerivatives_original root index, transverseDerivatives_original root index,
        (slopes.get root).factor_original index, ((slopes.get root).radius_original index).symm.le⟩⟩,
    ⟨⟨(geometry.get root).cell index, (geometry.get root).first index, (geometry.get root).last index⟩,
      ⟨(geometry.get root).first_point index, (geometry.get root).last_point index, domains root index,
        (geometry.get root).curves_original index, rfl, (slopes.get root).targetFloor_original index⟩⟩,
    ⟨fun side => (programs.get root index) side, (common.get root) index,
      (banks.get root).heads index, (chordSources.get root).heads index,
      ((banks.get root).heads_original index).trans
        (congrArg RefinementProgram.output (programs_original root index 0).symm),
      ((chordSources.get root).head_original index).trans
        (congrArg RefinementProgram.output (programs_original root index 1).symm)⟩⟩
/-- Retained source-cell readbacks for one side root's leaf/chord word. -/
private theorem wordReadbacks (index : Fin (leaves.get root).length) :
    SegmentOccurrenceCellReadback (wordEntries root index).charts (wordEntries root index).laws
      (wordEntries root index).endpoints :=
  ⟨sourcePivot_original root index, sourceTransverse_original root index, (slopes.get root).sourceFloor_original index⟩
/-- Retained affine, chord and symmetric circle-kernel source bundles for one side root's leaf/chord word. -/
private def wordSources (index : Fin (leaves.get root).length) :
    SegmentOccurrenceSourceBundle (wordEntries root index).charts (wordEntries root index).laws
      (wordEntries root index).endpoints (wordEntries root index).programs :=
  ⟨⟨raw.get root, sourceRaw_original root index, floors.get root,
      (realBounds.get root).value + (imaginaryBounds.get root).value,
      (((physical.get root) index).finish - ((physical.get root) index).start) ^ 2 *
        (((realBounds.get root).value + (imaginaryBounds.get root).value) *
          ((realDerivativeBounds.get root).value + (imaginaryDerivativeBounds.get root).value)),
      sourceViews root index, (programs_original root index 0).trans (sourceViews_program root index).symm⟩,
    ⟨(geometry.get root).preparations.get index, (geometry.get root).pivots index,
      (geometry.get root).pivots_source index, (geometry.get root).minima index,
      (geometry.get root).minima_source index,
      ⟨(coefficients.get root).ceilings index, (coefficients.get root).ceiling_original index,
        (coefficients.get root).expressions index, (coefficients.get root).expression_original index,
        (coefficients.get root).numeratorBounds index, (coefficients.get root).numerator_original index⟩,
      ⟨⟨(coefficients.get root).reciprocals index, (coefficients.get root).scaledNumerators index,
          (coefficients.get root).residuals index, (coefficients.get root).blocks index⟩,
        ⟨(coefficients.get root).reciprocal_original index, (coefficients.get root).scaled_original index,
          (coefficients.get root).residual_original index, (coefficients.get root).block_original index⟩⟩,
      (programs_original root index 1).trans ((chordSources.get root).program_original index)⟩,
    ⟨1, 1 + 2 * ((-(slopes.get root).radii index) ^ 2 +
        ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2),
      4 * ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2,
      (slopes.get root).sources.get index, common_original root index⟩⟩
/-- Genuine actual source, chord and common-primitive caches derive both saved whole output comparisons. -/
private def comparison := segment_word_compare_ofSourcesAndWholeObservations
  (wordEntries root) (wordReadbacks root) (wordSources root)
  (positions.get root) (sourceOutput.get root) (targetOutput.get root)
  ((sourceOutput_original root).trans (congrArg RefinementProgram.outputSum (sourceWord_original root).symm))
  ((targetOutput_original root).trans (congrArg RefinementProgram.outputSum (targetWord_original root).symm))
  (sourceGeometric.get root) (targetGeometric.get root)
  ((show sourceGeometric.get root = RefinementProgram.geometricSum (sourceWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (sourceWord_original root).symm))
  ((show targetGeometric.get root = RefinementProgram.geometricSum (targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (targetWord_original root).symm))
/-- The source-specific comparison retains both supplied actual output folds. -/
private theorem comparison_original : (comparison root).first = sourceOutput.get root ∧
    (comparison root).last = targetOutput.get root :=
  segment_word_compare_ofSourcesAndWholeObservations_original
  (wordEntries root) (wordReadbacks root) (wordSources root)
  (positions.get root) (sourceOutput.get root) (targetOutput.get root)
  ((sourceOutput_original root).trans (congrArg RefinementProgram.outputSum (sourceWord_original root).symm))
  ((targetOutput_original root).trans (congrArg RefinementProgram.outputSum (targetWord_original root).symm))
  (sourceGeometric.get root) (targetGeometric.get root)
  ((show sourceGeometric.get root = RefinementProgram.geometricSum (sourceWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (sourceWord_original root).symm))
  ((show targetGeometric.get root = RefinementProgram.geometricSum (targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (targetWord_original root).symm))
/-- Retain every derived physical-leaf to chord whole comparison before operational observations consume it. -/
private def comparisons : DependentVector (fun root : Fin 4 => RefinementProgram.OutputSumComparison
    ((positions.get root).map (fun index => (programs.get root index) 0))
    ((positions.get root).map (fun index => (programs.get root index) 1))) := .ofFn comparison
/-- Both displayed outputs are the same original cached source and chord head folds. -/
private theorem comparisons_original : (comparisons.get root).first = sourceOutput.get root ∧
    (comparisons.get root).last = targetOutput.get root := by
  rewrite [show comparisons.get root = comparison root from DependentVector.ofFn_get _ root]
  exact comparison_original root
/-- The actual whole-fold adopter reuses the derived comparison and both saved original output objects. -/
public def meanings : DependentVector (fun root : Fin 4 => Equivalence.NamedEquivalent
    (sourceOutput.get root).name (targetOutput.get root).name) := .ofFn fun root =>
  (comparisons.get root).onOutputs (sourceOutput.get root) (targetOutput.get root)
    (comparisons_original root).1 (comparisons_original root).2
end Slope

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Whole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (length_ofFn getElem_ofFn map_ofFn ofFn_congr)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- The actual saved head pair and its completed cover controller retain their exact original identities. -/
private structure CoverComparison (quarter : Quadrant) : Type 1 where
  /-- The retained quotient-cover bank output head. -/
  first : CoherentNamed
  /-- The retained slope source output head. -/
  last : CoherentNamed
  /-- The completed equivalence controller between the two retained heads. -/
  reading : Equivalence.NamedEquivalent first.name last.name
  /-- The first head equals the retained quotient-cover bank output. -/
  first_eq : first = (banks.get quarter).output
  /-- The second head equals the retained slope source output. -/
  last_eq : last = Slope.sourceOutput.get quarter

/-- The original retained quotient cover supplies each whole-to-leaf source comparison.

Both existing source geometric streams and the saved strict-leaf head fold
remain operands. The normalized interval list is only the finite erased
partition witness; the source or observation banks are never replayed.
The existing dependent tuple forces the completed controller to be retained
before request callbacks consume it.
-/
private def prepareCover (quarter : Quadrant) : CoverComparison quarter :=
  let compared : Equivalence.NamedEquivalent (banks.get quarter).output.name
      (Slope.sourceOutput.get quarter).name :=
    let reciprocal : Rational := ((1 : Rational) - 0)⁻¹
    let normalized := List.ofFn fun index : Fin (leaves.get quarter).length =>
      Partition.Affine.normalize ⟨0, 1⟩ reciprocal rfl ((physical.get quarter) index)
    let ends := FramePath.quotient_interval (preparations.get quarter) (traces.get quarter)
      (quotientComparisons.get quarter)
    (banks.get quarter).output_equivalent_ofObservations
      (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      (traces.get quarter).output.edgePartials
      (traces.get quarter).output.edgePartials_eq (vectorOfFn_apply _ quarter) ends.1 ends.2 (by decide)
      (fun time _ _ => by
        rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
        exact defined quarter time)
      reciprocal rfl normalized length_ofFn
      (fun index => getElem_ofFn _ (Fin.cast (show normalized.length = (leaves.get quarter).length from
        length_ofFn) index) index.isLt)
      (Slope.sourceWord.get quarter) (vectorOfFn_apply _ quarter)
      (Slope.sourceOutput.get quarter) (Slope.sourceOutput_original quarter)
      (Windows.Observations.sourceGeometries.get quarter) (Slope.sourceGeometric.get quarter)
      (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter)
  ⟨(banks.get quarter).output, Slope.sourceOutput.get quarter, compared, rfl, rfl⟩

/-- Complete each same original cover comparison once outside all operational request callbacks. -/
private def coverComparisons : DependentVector CoverComparison := .ofFn prepareCover

/-- Read only the same saved cover controller through its exact original head equations. -/
private def coverMeanings : DependentVector (fun quarter : Quadrant => Equivalence.NamedEquivalent
    (banks.get quarter).output.name (Slope.sourceOutput.get quarter).name) := .ofFn fun quarter => by
  let actual := coverComparisons.get quarter
  let first : CoherentNamed := actual.first
  let last : CoherentNamed := actual.last
  have compared : Equivalence.NamedEquivalent first.name last.name := actual.reading
  exact Eq.mp (congrArg₂ (fun before after : CoherentNamed =>
    Equivalence.NamedEquivalent before.name after.name)
    actual.first_eq actual.last_eq) compared

/-- Retain the genuine whole-quotient source to raw-chord fold controllers once in their original quarter order. -/
public def meanings : DependentVector (fun quarter : Quadrant => Equivalence.NamedEquivalent
    (banks.get quarter).output.name (Slope.targetOutput.get quarter).name) := .ofFn fun quarter =>
  (coverMeanings.get quarter).trans (Slope.meanings.get quarter)

/-- The same actual chord rows supply the bounded heterogeneous source occurrence family. -/
private abbrev Occurrence := (quarter : Quadrant) × Fin (leaves.get quarter).length

/-- Read each original raw-chord programme at its actual source occurrence without rebuilding it. -/
private def program (entry : Occurrence) : RefinementProgram :=
  (chordSources.get entry.1).programs entry.2

/-- Read the corresponding complete saved raw-chord head. -/
private def head (entry : Occurrence) : CoherentNamed :=
  (chordSources.get entry.1).heads entry.2

/-- Each adopted head belongs to the same actual raw-chord programme. -/
private theorem head_original (entry : Occurrence) : head entry = (program entry).output :=
  (chordSources.get entry.1).head_original entry.2

/-- Retain only the missing quarter-to-occurrence spines on the same saved chord positions. -/
private def rows : VectorData (List Occurrence) 4 := vectorOfFn fun quarter =>
  (Radial.positions.get quarter).map (fun index => ⟨quarter, index⟩)

/-- Each new spine reads its same original retained chord position order. -/
private theorem rows_original (quarter : Quadrant) : rows.get quarter =
    (Radial.positions.get quarter).map (fun index => ⟨quarter, index⟩) := vectorOfFn_apply _ quarter

/-- The retained raw-chord word reads the exact same heterogeneous source row. -/
private theorem word_original (quarter : Quadrant) :
    Slope.targetWord.get quarter = (rows.get quarter).map program := by
  rewrite [rows_original, Map.map_map,
    show Radial.positions.get quarter = List.ofFn (fun index : Fin (leaves.get quarter).length => index) from
      (Radial.positions_original quarter).trans (chordRows.get quarter).positions_original,
    map_ofFn]
  exact vectorOfFn_apply _ quarter

/-- Materialize only the missing complete chronological raw-chord occurrence spine. -/
private def positions : List Occurrence := Windows.Observations.quarters.flatMap rows.get

/-- Fold the same saved raw-chord heads once in their actual complete chronological order. -/
public def output : CoherentNamed := Sum.sumList (positions.map head)

/-- The supplied complete raw-chord fold has its exact original programme-word provenance. -/
private theorem output_original : output = RefinementProgram.outputSum (positions.map program) := by
  have mapped : positions.map head = positions.map (fun entry => (program entry).output) :=
    Map.map_congr_left (fun entry _ => head_original entry)
  exact (congrArg Sum.sumList mapped).trans
    ((congrArg Sum.sumList (Map.map_map (fun value : RefinementProgram => value.output)
      program positions).symm).trans (RefinementProgram.outputSum_eq_sumList _).symm)

/-- Adopt both saved complete folds using the actual quarter controllers and original chronological rows. -/
private def comparison := RefinementProgram.outputSum_flatMap_compare_ofObservations
  Windows.Observations.source rows.get program (fun quarter => (banks.get quarter).output) head
  (fun quarter => (banks.get quarter).output_original) head_original Slope.targetOutput.get
  (fun quarter => (Slope.targetOutput_original quarter).trans
    (congrArg RefinementProgram.outputSum (word_original quarter))) meanings.get
  Windows.Observations.quarters Windows.Observations.output output
  Windows.Observations.output_original output_original

/-- The actual comparison retains both supplied complete output objects literally. -/
private theorem comparison_original : comparison.first = Windows.Observations.output ∧ comparison.last = output :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    Windows.Observations.source rows.get program (fun quarter => (banks.get quarter).output) head
    (fun quarter => (banks.get quarter).output_original) head_original Slope.targetOutput.get
    (fun quarter => (Slope.targetOutput_original quarter).trans
      (congrArg RefinementProgram.outputSum (word_original quarter))) meanings.get
    Windows.Observations.quarters Windows.Observations.output output
    Windows.Observations.output_original output_original

/-- The original twelve nonlinear quotient programmes have the genuine saved raw-chord whole output meaning. -/
private def quotient_meaning : Equivalence.NamedEquivalent quotientOutput.name output.name :=
  Windows.Observations.source_meaning.symm.trans
    (comparison.onOutputs Windows.Observations.output output comparison_original.1 comparison_original.2)

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Whole

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr map_ofFn)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Read each same saved normalized partition without reconstructing its geometry or program bank. -/
@[expose] public def partition (root : Fin 4) (index : Fin (leaves.get root).length) :=
  ((sourceRows.get root).get index).partition
/-- Save both true inverse endpoint weights from the same raw scan's original positive sample lengths. -/
private def weights := DependentVector.ofFn fun root : Fin 4 => vectorOfFn fun index : Fin (leaves.get root).length =>
  (((geometry.get root).comparisons.get index).traversal.initial.length⁻¹,
    ((geometry.get root).comparisons.get index).traversal.terminal.length⁻¹)
/-- Both cached inverse sample lengths are positive by the original two retained samples. -/
private theorem weights_positive (root : Fin 4) (index : Fin (leaves.get root).length) :
    0 < ((weights.get root) index).1 ∧ 0 < ((weights.get root) index).2 := by
  dsimp only [weights]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  exact ⟨Field.inv_pos_direct ((geometry.get root).comparisons.get index).traversal.initial.positive,
    Field.inv_pos_direct ((geometry.get root).comparisons.get index).traversal.terminal.positive⟩
/-- Retain the genuine endpoint-weight matrix once for each same raw chord outside all radial cell callbacks. -/
private def matrices := DependentVector.ofFn fun root : Fin 4 => vectorOfFn fun index : Fin (leaves.get root).length =>
  Parameter.endpointWeights ((weights.get root) index).1 ((weights.get root) index).2
/-- Each cached matrix retains its original same-weight constructor identity. -/
private theorem matrix_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (matrices.get root) index =
      Parameter.endpointWeights ((weights.get root) index).1 ((weights.get root) index).2 := by
  dsimp only [matrices]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Every stored inverse weight belongs to its same retained original raw endpoint sample. -/
private theorem weights_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (weights.get root) index =
      (((geometry.get root).comparisons.get index).traversal.initial.length⁻¹,
        ((geometry.get root).comparisons.get index).traversal.terminal.length⁻¹) := by
  dsimp only [weights]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- The normalized endpoints are the genuine positive inverse-length images of the same raw endpoints. -/
private theorem weighted_endpoints (root : Fin 4) (index : Fin (leaves.get root).length) :
    Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction =
        (⟨((weights.get root) index).1 * ((geometry.get root).first index).re,
          ((weights.get root) index).1 * ((geometry.get root).first index).im⟩ : Canonical) ∧
      Turning.point ((segments.get root).get index).product =
        (⟨((weights.get root) index).2 * ((geometry.get root).last index).re,
          ((weights.get root) index).2 * ((geometry.get root).last index).im⟩ : Canonical) := by
  have actual := Segment.ofAffineComparison_weighted_endpoints ((geometry.get root).comparisons.get index)
    ((geometry.get root).first index) ((geometry.get root).last index)
    (real root index) (imaginary root index)
    ((geometry.get root).preparations.get index).edge_start
    ((geometry.get root).preparations.get index).edge_stop
    ((geometry.get root).cell index).axis (products root index)
  have product := congrArg (fun segment : Segment
      ((geometry.get root).comparisons.get index).traversal.initial.direction
      ((geometry.get root).comparisons.get index).traversal.turn => Turning.point segment.product)
    (segments_original root index)
  exact ⟨actual.1.trans (congrArg (fun weight : Rational × Rational =>
      (⟨weight.1 * ((geometry.get root).first index).re,
        weight.1 * ((geometry.get root).first index).im⟩ : Canonical)) (weights_original root index).symm),
    product.trans (actual.2.trans (congrArg (fun weight : Rational × Rational =>
      (⟨weight.2 * ((geometry.get root).last index).re,
        weight.2 * ((geometry.get root).last index).im⟩ : Canonical)) (weights_original root index).symm))⟩
/-- The same chord positions read the original raw program word without identifying unrelated stage views. -/
public theorem rawWord_original (root : Fin 4) : Slope.targetWord.get root =
    (Slope.positions.get root).map (chordSources.get root).programs := by
  rewrite [show Slope.targetWord.get root = List.ofFn (chordSources.get root).programs from
    vectorOfFn_apply _ root,
    show Slope.positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
    (Radial.positions_original root).trans (geometry.get root).positions_original, map_ofFn]
  rfl
/-- The actual normalized cell count determines the same original raw interval row type. -/
private abbrev IntervalRow (root : Fin 4) (index : Fin (leaves.get root).length) : Type :=
  VectorData Partition.Interval (partition root index).count
/-- The same original physical leaf indices retain their genuine unequal radial row dimensions. -/
private def IntervalRows (root : Fin 4) : Type 1 :=
  DependentVector (IntervalRow root)
/-- Build one missing raw image row from its same cached homography and original radial cells. -/
private def physicalIntervalRow (root : Fin 4) (index : Fin (leaves.get root).length) : IntervalRow root index :=
  let actual := partition root index
  let matrix := (matrices.get root) index
  vectorOfFn fun cell : Fin actual.count =>
    (⟨Parameter.value matrix (Line.Radial.cellAt actual cell).lower,
      Parameter.value matrix (Line.Radial.cellAt actual cell).upper⟩ : Partition.Interval)
/-- Build one whole original physical leaf bank of raw image rows without recomputing any normalized source. -/
private def physicalIntervalRows (root : Fin 4) : IntervalRows root := .ofFn (physicalIntervalRow root)
/-- Retain every actual inverse-weight image interval before source construction or request callbacks. -/
private def physicalIntervals : DependentVector IntervalRows := .ofFn physicalIntervalRows
/-- Each retained interval reads its same scalar homography and actual original normalized endpoints. -/
private theorem physicalInterval_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((physicalIntervals.get root).get index) cell =
      (⟨Parameter.value ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).lower,
        Parameter.value ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).upper⟩ :
        Partition.Interval) := by
  have first : physicalIntervals.get root = physicalIntervalRows root := DependentVector.ofFn_get _ root
  have last : (physicalIntervalRows root).get index = physicalIntervalRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : IntervalRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : IntervalRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- True positive endpoint weights place every actual radial image interval inside the same raw chord. -/
private theorem physicalInterval_within (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : (((physicalIntervals.get root).get index) cell).Within 0 1 := by
  have bounds := (partition root index).interval_bounds (Line.Radial.cellAt_mem (partition root index) cell)
  have ordered := (Line.Radial.cellAt (partition root index) cell).ordered
  have firstInside := And.intro bounds.1 (ordered.le.trans bounds.2)
  have lastInside := And.intro (bounds.1.trans ordered.le) bounds.2
  have positive := weights_positive root index
  have first := Parameter.endpointWeights_inside ((weights.get root) index).1 ((weights.get root) index).2 _
    positive.1 positive.2 firstInside
  have last := Parameter.endpointWeights_inside ((weights.get root) index).1 ((weights.get root) index).2 _
    positive.1 positive.2 lastInside
  have increasing := Parameter.endpointWeights_increasing
    ((weights.get root) index).1 ((weights.get root) index).2 _ _
    positive.1 positive.2 firstInside lastInside ordered
  have initial := (congrArg Partition.Interval.start (physicalInterval_original root index cell)).trans
    (congrArg (fun matrix => Parameter.value matrix (Line.Radial.cellAt (partition root index) cell).lower)
      (matrix_original root index))
  have terminal := (congrArg Partition.Interval.finish (physicalInterval_original root index cell)).trans
    (congrArg (fun matrix => Parameter.value matrix (Line.Radial.cellAt (partition root index) cell).upper)
      (matrix_original root index))
  exact ⟨first.1.trans_eq initial.symm,
    initial.trans_le (increasing.le.trans_eq terminal.symm), terminal.trans_le last.2⟩
/-- Genuine whole raw bounds and each actual interval determine the original retained affine-source row. -/
private def IntervalSourceRow (root : Fin 4) (index : Fin (leaves.get root).length) : Type 1 :=
  DependentVector fun cell : Fin (partition root index).count =>
    let span := ((physicalIntervals.get root).get index) cell
    RefinementProgram.AffineSource ((coefficients.get root).expressions index) span
      ((geometry.get root).minima index) ((coefficients.get root).ceilings index)
      (((span.finish - span.start) * (span.finish - span.start)) * ((coefficients.get root).numeratorBounds index))
/-- Same original physical leaf indices retain every actual source row and its unequal cell count. -/
private def IntervalSourceRows (root : Fin 4) : Type 2 := DependentVector (IntervalSourceRow root)
/-- Construct one missing interval source row with the same retained whole reciprocal and contraction block. -/
private def intervalSourceRow (root : Fin 4) (index : Fin (leaves.get root).length) : IntervalSourceRow root index :=
  ((chordSources.get root).sources.get index).intervalSources
    ((physicalIntervals.get root).get index) (physicalInterval_within root index)
/-- Construct each same original physical bank's missing interval source rows once. -/
private def intervalSourceRows (root : Fin 4) : IntervalSourceRows root := .ofFn (intervalSourceRow root)
/-- Retain all actual interval sources before program, head or comparison callbacks read them. -/
private def intervalSources : DependentVector IntervalSourceRows := .ofFn intervalSourceRows
/-- Every stored source row retains its exact original shared-cache whole-source constructor. -/
private theorem intervalSourceRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (intervalSources.get root).get index =
      ((chordSources.get root).sources.get index).intervalSources
        ((physicalIntervals.get root).get index) (physicalInterval_within root index) := by
  have first : intervalSources.get root = intervalSourceRows root := DependentVector.ofFn_get _ root
  have last : (intervalSourceRows root).get index = intervalSourceRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : IntervalSourceRows root => rows.get index) first).trans last
/-- The same actual radial images form the genuine complete raw endpoint chain. -/
private theorem intervalChain (root : Fin 4) (index : Fin (leaves.get root).length) :
    Partition.Interval.Chain 0 1 (List.ofFn ((physicalIntervals.get root).get index)) :=
  Line.weighted_partition_chain ((weights.get root) index).1 ((weights.get root) index).2
    ((matrices.get root) index) (matrix_original root index)
    (weights_positive root index).1 (weights_positive root index).2 (partition root index)
    (Line.Radial.cellAt (partition root index)) (fun _ => rfl)
    ((physicalIntervals.get root).get index) (physicalInterval_original root index)
/-- Same original radial counts determine each retained interval-program vector type. -/
public abbrev ProgramRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData RefinementProgram (partition root index).count
/-- The same physical leaf family retains its exact original heterogeneous program row dimensions. -/
@[expose] public def ProgramRows (root : Fin 4) : Type 1 := DependentVector (ProgramRow root)
/-- Read one missing program row from only the same actually retained affine-source entries. -/
private def intervalProgramRow (root : Fin 4) (index : Fin (leaves.get root).length) : ProgramRow root index :=
  let actual := (intervalSources.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count => (actual.get cell).program
/-- Construct one original physical bank of saved interval program pointers without source-factory replay. -/
private def intervalProgramRows (root : Fin 4) : ProgramRows root := .ofFn (intervalProgramRow root)
/-- Retain every actual interval program pointer before output or request callbacks. -/
public def intervalPrograms : DependentVector ProgramRows := .ofFn intervalProgramRows
/-- The saved scalar interval program belongs to its same actual original source cache. -/
private theorem intervalProgram_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((intervalPrograms.get root).get index) cell =
      (((intervalSources.get root).get index).get cell).program := by
  have first : intervalPrograms.get root = intervalProgramRows root := DependentVector.ofFn_get _ root
  have last : (intervalProgramRows root).get index = intervalProgramRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : ProgramRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : ProgramRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Retain each original row word once, with the same actual radial-cell multiplicities. -/
public def intervalRows := DependentVector.ofFn fun root : Fin 4 => vectorOfFn
  fun index : Fin (leaves.get root).length => List.ofFn ((intervalPrograms.get root).get index)
/-- Every retained row is the original finite enumeration of its same interval programs. -/
private theorem intervalRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (intervalRows.get root) index = List.ofFn ((intervalPrograms.get root).get index) := by
  have original : intervalRows.get root = vectorOfFn
      (fun index : Fin (leaves.get root).length => List.ofFn ((intervalPrograms.get root).get index)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData (List RefinementProgram) (leaves.get root).length => row index)
    original).trans (vectorOfFn_apply _ index)
/-- The original finite primitive row payment has its exact retained scalar program/word proposition. -/
@[expose] public def RowPayment (program : RefinementProgram) (word : List RefinementProgram) (stage : Nat) : Prop :=
  Norm.Basic.normSq ((program.model stage).integralSample -
    (RefinementProgram.geometricSum word).sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale program.errorScale word) stage
/-- Actual saved interval admissions and the inverse-weight chain pay each genuine whole-raw primitive row. -/
public theorem interval_row_samples (root : Fin 4) (stage : Nat) (index : Fin (leaves.get root).length) :
    RowPayment ((chordSources.get root).programs index) ((intervalRows.get root) index) stage := by
  have paid := RefinementProgram.RationalSource.interval_sample_le ((chordSources.get root).sources.get index)
    ((physicalIntervals.get root).get index) (physicalInterval_within root index) (intervalChain root index)
    ((intervalSources.get root).get index) stage
  have table : List.ofFn (fun cell : Fin (partition root index).count =>
      (((intervalSources.get root).get index).get cell).program) = (intervalRows.get root) index :=
    (ofFn_congr fun cell => (intervalProgram_original root index cell).symm).trans
      (intervalRow_original root index).symm
  have program := congrArg (fun actual : RefinementProgram => RowPayment actual
      (List.ofFn (fun cell : Fin (partition root index).count =>
        (((intervalSources.get root).get index).get cell).program)) stage)
    ((chordSources.get root).source_program index)
  exact Eq.mp (congrArg (fun word => RowPayment ((chordSources.get root).programs index) word stage) table)
    (Eq.mp program paid)
/-- Original radial counts determine the same exact saved interval head vector type. -/
public abbrev HeadRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData CoherentNamed (partition root index).count
/-- The same physical leaf family retains every unequal original head row dimension. -/
@[expose] public def HeadRows (root : Fin 4) : Type 2 := DependentVector (HeadRow root)
/-- Construct one missing head row from only the same actually retained interval program pointers. -/
private def intervalHeadRow (root : Fin 4) (index : Fin (leaves.get root).length) : HeadRow root index :=
  let actual := (intervalPrograms.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count => (actual cell).output
/-- Construct the same original physical bank's missing output head rows once. -/
private def intervalHeadRows (root : Fin 4) : HeadRows root := .ofFn (intervalHeadRow root)
/-- Retain every original interval head before whole folds and request callbacks consume it. -/
public def intervalHeads : DependentVector HeadRows := .ofFn intervalHeadRows
/-- Each saved head belongs to its same actually retained interval program. -/
public theorem intervalHead_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((intervalHeads.get root).get index) cell =
      (((intervalPrograms.get root).get index) cell).output := by
  have first : intervalHeads.get root = intervalHeadRows root := DependentVector.ofFn_get _ root
  have last : (intervalHeadRows root).get index = intervalHeadRow root index :=
    DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : HeadRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : HeadRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Retain complete original chord order and every actual bounded radial interval occurrence. -/
public def intervalOccurrences := DependentVector.ofFn fun root : Fin 4 =>
  (Slope.positions.get root).flatMap fun index => List.ofFn fun cell : Fin (partition root index).count =>
    (⟨index, cell⟩ : (index : Fin (leaves.get root).length) × Fin (partition root index).count)
/-- Read the same saved raw interval programs in their actual flattened source occurrence order. -/
public def intervalWord := vectorOfFn fun root : Fin 4 => (intervalOccurrences.get root).map
  fun entry => ((intervalPrograms.get root).get entry.1) entry.2
/-- The saved interval word reads the same exact flattened original program occurrence list. -/
public theorem intervalWord_mapping (root : Fin 4) : intervalWord root =
    (intervalOccurrences.get root).map (fun entry => ((intervalPrograms.get root).get entry.1) entry.2) :=
  vectorOfFn_apply _ root
/-- The retained complete interval word is exactly the ordered concatenation of those same saved rows. -/
public theorem intervalWord_original (root : Fin 4) : intervalWord root =
    (Slope.positions.get root).flatMap fun index => (intervalRows.get root) index := by
  rewrite [show intervalWord root = (intervalOccurrences.get root).map
    (fun entry => ((intervalPrograms.get root).get entry.1) entry.2) from vectorOfFn_apply _ root]
  exact Prepared.partition_word_inventory (fun index => (partition root index).count)
    (intervalPrograms.get root) (intervalRows.get root) (intervalRow_original root)
    (Slope.positions.get root) (intervalOccurrences.get root) (DependentVector.ofFn_get _ root)
/-- Fold the missing complete interval observation once from the same saved original output heads. -/
public def intervalOutput := vectorOfFn fun root : Fin 4 => Sum.sumList ((intervalOccurrences.get root).map
  fun entry => ((intervalHeads.get root).get entry.1) entry.2)
/-- The saved whole interval output belongs to exactly that same complete original interval word. -/
public theorem intervalOutput_original (root : Fin 4) : intervalOutput root =
    RefinementProgram.outputSum (intervalWord root) := by
  let programs := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2
  let heads := fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalHeads.get root).get entry.1) entry.2
  have same : (intervalOccurrences.get root).map heads =
      (intervalOccurrences.get root).map (fun entry => (programs entry).output) :=
    Map.map_congr_left fun entry _ => intervalHead_original root entry.1 entry.2
  exact (show intervalOutput root = Sum.sumList ((intervalOccurrences.get root).map heads) from
    vectorOfFn_apply _ root).trans ((congrArg Sum.sumList same).trans
      ((congrArg Sum.sumList (Map.map_map (fun program : RefinementProgram => program.output)
        programs (intervalOccurrences.get root)).symm).trans
          ((RefinementProgram.outputSum_eq_sumList _).symm.trans
            (congrArg RefinementProgram.outputSum (intervalWord_mapping root).symm))))
/-- Retain only the missing complete interval geometric fold on the same original saved program word. -/
public def intervalGeometric := vectorOfFn fun root : Fin 4 => RefinementProgram.geometricSum (intervalWord root)
/-- The original finite primitive bound compares both saved whole words and genuine interval rows. -/
public def intervalComparisonAt (root : Fin 4) := Prepared.partition_word_compare_ofBounds
  (chordSources.get root).programs (intervalRows.get root) (Slope.positions.get root)
  (fun entry : (index : Fin (leaves.get root).length) × Fin (partition root index).count =>
    ((intervalPrograms.get root).get entry.1) entry.2)
  (intervalOccurrences.get root) ((intervalWord_mapping root).symm.trans (intervalWord_original root))
  (chordSources.get root).heads (fun entry => ((intervalHeads.get root).get entry.1) entry.2)
  (chordSources.get root).head_original (fun entry => intervalHead_original root entry.1 entry.2)
  (Slope.targetOutput.get root) (intervalOutput root) (Slope.targetGeometric.get root) (intervalGeometric root)
  ((Slope.targetOutput_original root).trans (congrArg RefinementProgram.outputSum (rawWord_original root)))
  ((intervalOutput_original root).trans (congrArg RefinementProgram.outputSum (intervalWord_mapping root)))
  ((show Slope.targetGeometric.get root = RefinementProgram.geometricSum (Slope.targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (rawWord_original root)))
  ((show intervalGeometric root = RefinementProgram.geometricSum (intervalWord root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (intervalWord_mapping root)))
  (interval_row_samples root)
/-- Retain all four genuinely derived raw-word/interval-word comparisons before later request callbacks. -/
public def intervalComparisons := DependentVector.ofFn intervalComparisonAt
/-- The actual whole-fold adopter consumes the same two saved outputs and completed comparison. -/
public def intervalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  let actual := intervalComparisons.get root
  actual.onOutputs (Slope.targetOutput.get root) (intervalOutput root)
    (actual.source_eq.trans ((Slope.targetOutput_original root).trans
      (congrArg RefinementProgram.outputSum (rawWord_original root))).symm)
    (actual.target_eq.trans ((intervalOutput_original root).trans
      (congrArg RefinementProgram.outputSum (intervalWord_mapping root))).symm)
/-- The same original physical angular output reaches the actual complete inverse-weight interval source fold. -/
public def physicalIntervalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  (Whole.meanings.get root).trans (intervalMeanings.get root)
/-- The same saved normalized source curve is the actual positive endpoint-weighted raw chord. -/
private theorem weighted_curve (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((sourceRows.get root).get index).curve = Line.segment
      ⟨((weights.get root) index).1 * ((geometry.get root).first index).re,
        ((weights.get root) index).1 * ((geometry.get root).first index).im⟩
      ⟨((weights.get root) index).2 * ((geometry.get root).last index).re,
        ((weights.get root) index).2 * ((geometry.get root).last index).im⟩ :=
  ((sourceRows.get root).get index).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints root index).1 (weighted_endpoints root index).2)
/-- The same complete normalized preparation is adopted at its genuine weighted-curve presentation. -/
private def weightedWhole (root : Fin 4) (index : Fin (leaves.get root).length) :=
  ((sourceRows.get root).get index).prepared.cast (weighted_curve root index)
/-- The same saved radial cell preparation is adopted at that exact weighted whole-curve index. -/
private def weightedCell (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :=
  (CellPrograms.physical ((sourceRows.get root).get index).cells cell).cast (weighted_curve root index)
/-- Each actual normalized radial program admits its same transported physical coefficient. -/
private theorem weighted_admitted (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (CellPrograms.program ((sourceRows.get root).get index).cells cell).Admits
      ((weightedCell root index cell).turningCoefficient 1) :=
  (((sourceRows.get root).get index).admitted cell).congr fun time _ _ =>
    (CellPrograms.physical ((sourceRows.get root).get index).cells cell).turningCoefficient_congr
      (weightedCell root index cell) (weighted_curve root index) rfl rfl 1 time
/-- The original saved raw program admits the same preparation at its genuine affine presentation. -/
private theorem raw_admitted (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((chordSources.get root).programs index).Admits ((views root index).turningCoefficient 1) :=
  (admitted root index).congr fun time _ _ =>
    ((geometry.get root).preparations.get index).turningCoefficient_congr
      (views root index) ((geometry.get root).curves_original index) rfl rfl 1 time
/-- Nonzero readback of a canonical point also excludes zero in its same parameter-one pair. -/
private theorem pair_ne_zero_of_point_ne_zero {point : Canonical} (nonzero : point ≠ 0) :
    (⟨point.re, point.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have re := congrArg (fun value : Pair Rational 1 => value.re) zero
  have im := congrArg (fun value : Pair Rational 1 => value.im) zero
  exact nonzero (Canonical.ext re im)

/-- A saved comparison of an affine chord excludes zero in the original prepared coordinates. -/
private theorem chord_position_nonzero {first last : Canonical}
    (prepared : Prepared (Line.segment first last) 0 1)
    (comparison : Comparison prepared.edge 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : prepared.position 1 time ≠ 0 := by
  have domain : (Line.segment first last).denominatorAt time ≠ 0 := by
    rewrite [Line.segment_denominator]
    exact one_ne_zero
  have inside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact ⟨lower, upper⟩
  have point : (Line.segment first last).point time ≠ 0 :=
    prepared.point_nonzero_of_comparison 1 comparison time inside domain
  exact pair_ne_zero_of_point_ne_zero point

/-- The actual independent raw comparison excludes zero on every same whole-chord parameter. -/
private theorem raw_nonzero (root : Fin 4) (index : Fin (leaves.get root).length)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : (views root index).position 1 time ≠ 0 :=
  chord_position_nonzero (views root index)
    (((geometry.get root).comparisons.get index).cast (views_edge root index).symm) time lower upper
/-- Read each same raw image interval as a restriction of its original whole preparation. -/
private def rawInterval (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :=
  (views root index).restrict (((physicalIntervals.get root).get index) cell).start
    (((physicalIntervals.get root).get index) cell).finish
/-- Each same saved interval program admits its genuine original restricted raw coefficient. -/
private theorem raw_interval_admitted (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (((intervalPrograms.get root).get index) cell).Admits ((rawInterval root index cell).turningCoefficient 1) := by
  have supplied := RefinementProgram.RationalSource.intervalSources_admitted
    ((chordSources.get root).sources.get index) ((physicalIntervals.get root).get index)
    (physicalInterval_within root index) cell
  have sourceProgram := congrArg (fun row : IntervalSourceRow root index => (row.get cell).program)
    (intervalSourceRow_original root index)
  have programOriginal := (intervalProgram_original root index cell).trans sourceProgram
  have admitted : (((intervalPrograms.get root).get index) cell).Admits (fun time =>
      let physical := ((physicalIntervals.get root).get index) cell
      (⟨physical.finish - physical.start, 0⟩ : Canonical) *
        ((coefficients.get root).expressions index).eval ⟨Partition.Affine.sourceParameter physical time, 0⟩) :=
    Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits (fun time =>
      let physical := ((physicalIntervals.get root).get index) cell
      (⟨physical.finish - physical.start, 0⟩ : Canonical) *
        ((coefficients.get root).expressions index).eval ⟨Partition.Affine.sourceParameter physical time, 0⟩))
      programOriginal) supplied
  apply admitted.congr
  intro time lower upper
  let physical := ((physicalIntervals.get root).get index) cell
  let actual := Partition.Affine.sourceParameter physical time
  have inside := (physicalInterval_within root index cell).sourceParameter_bounds time lower upper
  have unit (value : Rational) : (0 : Rational) + (1 - 0) * value = value := by ring1
  have nonzero : ((views root index).position 1 (0 + (1 - 0) * actual)).norm ≠ 0 := by
    rewrite [unit]
    exact (Pair.norm_pos (by decide) _ (raw_nonzero root index actual
      ((physicalInterval_within root index cell).1.trans inside.1)
      (inside.2.trans (physicalInterval_within root index cell).2.2))).ne'
  have coefficient := Line.turningExpression_coefficient
    (Line.segment ((geometry.get root).first index) ((geometry.get root).last index))
      ((geometry.get root).first index) ((geometry.get root).last index) rfl (views root index) 1
      ((coefficients.get root).expressions index) ((coefficients.get root).expression_original index)
      actual nonzero
  have restricted := (views root index).turningCoefficient_restrict physical.start physical.finish 1 time
  rewrite [unit, unit] at restricted
  change (⟨physical.finish - physical.start, 0⟩ : Canonical) *
    ((coefficients.get root).expressions index).eval ⟨actual, 0⟩ = _
  exact (congrArg (fun value : Canonical => (⟨physical.finish - physical.start, 0⟩ : Canonical) * value)
    coefficient).trans ((Canonical.mul_comm _ _).trans restricted.symm)
/-- Retain the true positive endpoint-weight denominator floor once per same original chord. -/
private def weightFloors := DependentVector.ofFn fun root : Fin 4 =>
  let actual := weights.get root
  vectorOfFn fun index : Fin (leaves.get root).length => min (actual index).1 (actual index).2
/-- Share both actual floor powers outside every radial cell and future request callback. -/
private def weightFloorPowers := DependentVector.ofFn fun root : Fin 4 =>
  let actual := weightFloors.get root
  vectorOfFn fun index : Fin (leaves.get root).length => ((actual index) ^ 4, (actual index) ^ 6)
/-- Original radial counts determine the same retained matrix restriction vector type. -/
private abbrev RestrictionRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData (Matrix Rational) (partition root index).count
/-- The same physical leaf indices retain every original heterogeneous matrix row dimension. -/
private def RestrictionRows (root : Fin 4) : Type 1 := DependentVector (RestrictionRow root)
/-- Construct each missing matrix row from only its same original saved endpoint weights and radial cells. -/
private def restrictionRow (root : Fin 4) (index : Fin (leaves.get root).length) : RestrictionRow root index :=
  let matrix := (matrices.get root) index
  vectorOfFn fun cell : Fin (partition root index).count =>
    Parameter.restrict matrix (Line.Radial.cellAt (partition root index) cell).lower
      (Line.Radial.cellAt (partition root index) cell).upper
/-- Construct the original physical bank of matrix restrictions without recreating endpoint weights. -/
private def restrictionRows (root : Fin 4) : RestrictionRows root := .ofFn (restrictionRow root)
/-- Retain every same original matrix restriction before derivative-bound or request callbacks. -/
private def weightedRestrictions : DependentVector RestrictionRows := .ofFn restrictionRows
/-- Every stored restricted matrix belongs to its same actual normalized interval and endpoint weights. -/
private theorem weightedRestriction_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((weightedRestrictions.get root).get index) cell =
      Parameter.restrict ((matrices.get root) index) (Line.Radial.cellAt (partition root index) cell).lower
        (Line.Radial.cellAt (partition root index) cell).upper := by
  have first : weightedRestrictions.get root = restrictionRows root := DependentVector.ofFn_get _ root
  have last : (restrictionRows root).get index = restrictionRow root index := DependentVector.ofFn_get _ index
  exact (congrArg (fun rows : RestrictionRows root => (rows.get index) cell) first).trans
    ((congrArg (fun row : RestrictionRow root index => row cell) last).trans (vectorOfFn_apply _ cell))
/-- Each saved pair contains the genuine original fourth and sixth floor powers. -/
private theorem weightFloorPowers_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (weightFloorPowers.get root) index = (((weightFloors.get root) index) ^ 4,
      ((weightFloors.get root) index) ^ 6) := by
  have original : weightFloorPowers.get root = vectorOfFn (fun index : Fin (leaves.get root).length =>
      (((weightFloors.get root) index) ^ 4, ((weightFloors.get root) index) ^ 6)) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData (Rational × Rational) (leaves.get root).length => row index) original).trans
    (vectorOfFn_apply _ index)
/-- Original radial dimensions retain each separate tangent and remainder allowance pair. -/
private abbrev BudgetRow (root : Fin 4) (index : Fin (leaves.get root).length) :=
  VectorData (Rational × Rational) (partition root index).count
/-- The actual physical leaf family retains the same original heterogeneous budget row dimensions. -/
private def BudgetRows (root : Fin 4) : Type 1 := DependentVector (BudgetRow root)
/-- Compute one missing derivative allowance row from only its retained restrictions and shared floor powers. -/
private def weightedBoundRow (root : Fin 4) (index : Fin (leaves.get root).length) : BudgetRow root index :=
  let powers := (weightFloorPowers.get root) index
  let restricted := (weightedRestrictions.get root).get index
  vectorOfFn fun cell : Fin (partition root index).count =>
    let matrix := restricted cell
    (matrix.determinant ^ 2 / powers.1, (matrix.determinant * matrix.c) ^ 2 / powers.2)
/-- Compute the same original physical bank's missing paid derivative rows once. -/
private def weightedBoundRows (root : Fin 4) : BudgetRows root := .ofFn (weightedBoundRow root)
/-- Retain every actual tangent and remainder payment before the comparison callbacks. -/
private def weightedBounds : DependentVector BudgetRows := .ofFn weightedBoundRows
/-- Each stored pair reads its same restricted matrix and original genuine floor powers. -/
private theorem weightedBound_value (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : ((weightedBounds.get root).get index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 / ((weightFloors.get root) index) ^ 4,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 / ((weightFloors.get root) index) ^ 6) := by
  have first : weightedBounds.get root = weightedBoundRows root := DependentVector.ofFn_get _ root
  have last : (weightedBoundRows root).get index = weightedBoundRow root index := DependentVector.ofFn_get _ index
  have entry : (weightedBoundRow root index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 /
          ((weightFloorPowers.get root) index).1,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 /
            ((weightFloorPowers.get root) index).2) := vectorOfFn_apply _ cell
  have scalar : ((weightedBounds.get root).get index) cell =
      ((((weightedRestrictions.get root).get index) cell).determinant ^ 2 /
          ((weightFloorPowers.get root) index).1,
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 /
            ((weightFloorPowers.get root) index).2) :=
    (congrArg (fun rows : BudgetRows root => (rows.get index) cell) first).trans
      ((congrArg (fun row : BudgetRow root index => row cell) last).trans entry)
  have transport (left right : Rational) (before after : Rational × Rational) (same : before = after) :
      (left / before.1, right / before.2) = (left / after.1, right / after.2) :=
    congrArg (fun powers : Rational × Rational => (left / powers.1, right / powers.2)) same
  exact scalar.trans (transport
    ((((weightedRestrictions.get root).get index) cell).determinant ^ 2)
    (((((weightedRestrictions.get root).get index) cell).determinant *
      (((weightedRestrictions.get root).get index) cell).c) ^ 2)
    ((weightFloorPowers.get root) index)
    (((weightFloors.get root) index) ^ 4, ((weightFloors.get root) index) ^ 6)
    (weightFloorPowers_original root index))
/-- Both separate derivative allowances have their same true original matrix/floor equations. -/
private theorem weightedBound_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) :
    (((weightedBounds.get root).get index) cell).1 =
        (((weightedRestrictions.get root).get index) cell).determinant ^ 2 / ((weightFloors.get root) index) ^ 4 ∧
      (((weightedBounds.get root).get index) cell).2 =
        ((((weightedRestrictions.get root).get index) cell).determinant *
          (((weightedRestrictions.get root).get index) cell).c) ^ 2 / ((weightFloors.get root) index) ^ 6 := by
  have separate {first last : Rational × Rational} (same : first = last) :
      first.1 = last.1 ∧ first.2 = last.2 :=
    ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
  exact separate (weightedBound_value root index cell)
/-- The same saved inverse-weight source and radial head pair retains its completed controller and exact identities. -/
private structure CellComparison (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : Type 1 where
  /-- The retained interval-program head for the radial cell. -/
  first : CoherentNamed
  /-- The retained normalized radial-cell program head. -/
  last : CoherentNamed
  /-- The completed equivalence controller between the two retained heads. -/
  reading : Equivalence.NamedEquivalent first.name last.name
  /-- The first head equals the retained interval head for this cell. -/
  first_eq : first = ((intervalHeads.get root).get index) cell
  /-- The second head equals the retained normalized radial-cell head. -/
  last_eq : last = CellPrograms.head ((sourceRows.get root).get index).cells cell

/-- True inverse-weight geometry derives and retains both same saved interval and normalized radial heads. -/
private def prepareCell (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : CellComparison root index cell := by
  have compared : Equivalence.NamedEquivalent (((intervalHeads.get root).get index) cell).name
      (CellPrograms.head ((sourceRows.get root).get index).cells cell).name := by
    have bounds := (partition root index).interval_bounds (Line.Radial.cellAt_mem (partition root index) cell)
    have ordered := (Line.Radial.cellAt (partition root index) cell).ordered
    have floorOriginal : (weightFloors.get root) index =
        min ((weights.get root) index).1 ((weights.get root) index).2 := by
      have original : weightFloors.get root = vectorOfFn (fun index : Fin (leaves.get root).length =>
          min ((weights.get root) index).1 ((weights.get root) index).2) := DependentVector.ofFn_get _ root
      exact (congrArg (fun row : VectorData Rational (leaves.get root).length => row index) original).trans
        (vectorOfFn_apply _ index)
    exact Line.weighted_interval_output_equivalent
      ((geometry.get root).first index) ((geometry.get root).last index)
      ((weights.get root) index).1 ((weights.get root) index).2 (views root index) (weightedWhole root index)
      ((matrices.get root) index) (matrix_original root index) (by decide)
      (weights_positive root index).1 (weights_positive root index).2
      ((weightFloors.get root) index) floorOriginal ((chordSources.get root).programs index)
      (CellPrograms.program ((sourceRows.get root).get index).cells cell)
      (Line.Radial.cellAt (partition root index) cell).lower (Line.Radial.cellAt (partition root index) cell).upper
      ⟨bounds.1, ordered.le.trans bounds.2⟩ ⟨bounds.1.trans ordered.le, bounds.2⟩
      (((physicalIntervals.get root).get index) cell).start (((physicalIntervals.get root).get index) cell).finish
      (congrArg Partition.Interval.start (physicalInterval_original root index cell))
      (congrArg Partition.Interval.finish (physicalInterval_original root index cell))
      (rawInterval root index cell) (weightedCell root index cell)
      (((weightedRestrictions.get root).get index) cell) (weightedRestriction_original root index cell)
      (((weightedBounds.get root).get index) cell).1 (((weightedBounds.get root).get index) cell).2
      (weightedBound_original root index cell).1 (weightedBound_original root index cell).2
      (((intervalPrograms.get root).get index) cell) (raw_admitted root index) (raw_interval_admitted root index cell)
      (weighted_admitted root index cell) (raw_nonzero root index)
      (((intervalHeads.get root).get index) cell) (CellPrograms.head ((sourceRows.get root).get index).cells cell)
      (intervalHead_original root index cell) (CellPrograms.head_original _ _)
  exact ⟨((intervalHeads.get root).get index) cell,
    CellPrograms.head ((sourceRows.get root).get index).cells cell, compared, rfl, rfl⟩

/-- The exact original radial dimensions retain each completed inverse-weight comparison row. -/
private def CellComparisons (root : Fin 4) := DependentVector fun index : Fin (leaves.get root).length =>
  DependentVector fun cell : Fin (partition root index).count => CellComparison root index cell

/-- Complete only the missing actual inverse-weight comparisons once, before per-occurrence request callbacks. -/
private def cellComparisons : DependentVector CellComparisons := .ofFn fun root =>
  .ofFn fun index => .ofFn fun cell => prepareCell root index cell

/-- Read the exact retained controller on its two same original supplied head owners. -/
public def interval_radial_compared (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin (partition root index).count) : Equivalence.NamedEquivalent
    (((intervalHeads.get root).get index) cell).name
      (CellPrograms.head ((sourceRows.get root).get index).cells cell).name := by
  let actual := ((cellComparisons.get root).get index).get cell
  let first : CoherentNamed := actual.first
  let last : CoherentNamed := actual.last
  have compared : Equivalence.NamedEquivalent first.name last.name := actual.reading
  exact Eq.mp (congrArg₂ (fun before after : CoherentNamed =>
    Equivalence.NamedEquivalent before.name after.name) actual.first_eq actual.last_eq) compared

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr map_ofFn)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Polygon
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same retained original realization and its supplied source tree keep their complete constructor identity. -/
private theorem original_pair (quarter : Quadrant) :
    (⟨Realized.originals.get quarter, Realized.sources.get quarter⟩ :
      PSigma fun original : Realized.Original quarter => Realization.Sources original) =
    ⟨Realized.prepare quarter,
      Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
        (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
        (Radial.positions.get quarter) (Realized.path quarter)⟩ := by
  have retained {first last : Realized.Original quarter} (same : first = last)
      (value : Realization.Sources last) :
      (⟨first, Eq.ndrec (motive := fun original : Realized.Original quarter =>
        Realization.Sources original) value same.symm⟩ :
          PSigma fun original : Realized.Original quarter => Realization.Sources original) = ⟨last, value⟩ := by
    cases same
    rfl
  rewrite [show Realized.sources.get quarter = Realized.adopt quarter from DependentVector.ofFn_get _ quarter]
  dsimp only [Realized.adopt]
  exact retained (Realized.originals_original quarter) _

/-- Every original source-tree cell word is the same supplied radial row in its actual retained raw-chord position. -/
private theorem source_word (quarter : Quadrant) :
    ((Realized.Canonical.observations.get quarter).summary.occurrences.map fun occurrence =>
      ((Realized.Canonical.observations.get quarter).programRows.programs.get occurrence.1) occurrence.2) =
    (Radial.positions.get quarter).flatMap (fun index => List.ofFn
      (fun cell : Fin (partition quarter index).count => CellPrograms.program
        ((sourceRows.get quarter).get index).cells cell)) := by
  let word := Radial.positions.get quarter
  let rows (index : Fin (leaves.get quarter).length) := List.ofFn
    (fun cell : Fin (partition quarter index).count => CellPrograms.program
      ((sourceRows.get quarter).get index).cells cell)
  have same := congrArg (fun actual : PSigma fun original : Realized.Original quarter =>
      Realization.Sources original => actual.1.positions.flatMap (fun entry => List.ofFn
        (fun cell : Fin (Realization.Sources.partition actual.1 actual.2 entry).count =>
          CellPrograms.program (Realization.Sources.cells actual.1 actual.2 entry) cell))) (original_pair quarter)
  have rowRead (index : Fin word.length) :
      List.ofFn (fun cell : Fin (Realization.Sources.partition (Realized.prepare quarter)
        (Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
          (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
          word (Realized.path quarter)) index).count =>
        CellPrograms.program (Realization.Sources.cells (Realized.prepare quarter)
          (Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
            (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
            word (Realized.path quarter)) index) cell) = rows (word[index.val]'index.isLt) :=
    Realization.Sources.ofSegments_cell_word (by decide) (Realized.turns quarter) (Realized.initial quarter)
      (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
      word (Realized.path quarter) index
  have reordered :
      (Realized.prepare quarter).positions.flatMap (fun entry => List.ofFn
        (fun cell : Fin (Realization.Sources.partition (Realized.prepare quarter)
          (Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
            (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
            word (Realized.path quarter)) entry).count =>
          CellPrograms.program (Realization.Sources.cells (Realized.prepare quarter)
            (Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
              (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
              word (Realized.path quarter)) entry) cell)) = word.flatMap rows := by
    let actualRows (entry : Fin word.length) := List.ofFn
      (fun cell : Fin (Realization.Sources.partition (Realized.prepare quarter)
        (Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
          (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
          word (Realized.path quarter)) entry).count =>
        CellPrograms.program (Realization.Sources.cells (Realized.prepare quarter)
          (Realization.Sources.ofSegments Realized.unit_pos (Realized.turns quarter) (Realized.initial quarter)
            (fun index => (segments.get quarter).get index) (fun index => (sourceRows.get quarter).get index)
            word (Realized.path quarter)) entry) cell)
    have positionRead : (Realized.prepare quarter).positions =
        List.ofFn (fun index : Fin word.length => index) := (Realized.prepare quarter).positions_eq
    have positioned := congrArg (fun positions : List (Fin word.length) => positions.flatMap actualRows) positionRead
    have rowMap := Flatten.flatMap_congr_direct actualRows
      (fun index : Fin word.length => rows (word[index.val]'index.isLt))
      (List.ofFn (fun index : Fin word.length => index)) (fun index _ => rowRead index)
    have enumerated : (List.ofFn (fun index : Fin word.length => index)).flatMap
        (fun index => rows (word[index.val]'index.isLt)) = word.flatMap rows := by
      rewrite [Flatten.flatMap_eq, map_ofFn]
      exact (congrArg List.flatten (OfFn.Basic.ofFn_map_cast word rfl rows)).trans
        (Flatten.flatMap_eq word rows).symm
    exact positioned.trans (rowMap.trans enumerated)
  exact (Realization.Sources.Observation.word_original (Realized.Canonical.observations.get quarter)).trans
    (same.trans reordered)

/-- The exact weighted interval occurrence order reads the same original fourteen-table programme word. -/
private theorem target_word (quarter : Quadrant) :
    (intervalOccurrences.get quarter).map
      (fun entry => CellPrograms.program ((sourceRows.get quarter).get entry.1).cells entry.2) =
    ((Realized.Canonical.observations.get quarter).summary.occurrences.map fun occurrence =>
      ((Realized.Canonical.observations.get quarter).programRows.programs.get occurrence.1) occurrence.2) := by
  let sizes (index : Fin (leaves.get quarter).length) := (partition quarter index).count
  let programs : DependentVector fun index => VectorData RefinementProgram (sizes index) :=
    .ofFn fun index => CellPrograms.programs ((sourceRows.get quarter).get index).cells
  let rows : VectorData (List RefinementProgram) (leaves.get quarter).length := vectorOfFn fun index =>
    List.ofFn fun cell : Fin (sizes index) => CellPrograms.program ((sourceRows.get quarter).get index).cells cell
  have programRead (index : Fin (leaves.get quarter).length) (cell : Fin (sizes index)) :
      (programs.get index) cell = CellPrograms.program ((sourceRows.get quarter).get index).cells cell :=
    (congrArg (fun values : VectorData RefinementProgram (sizes index) => values cell)
      (DependentVector.ofFn_get _ index)).trans (CellPrograms.programs_get _ cell)
  have rowRead (index : Fin (leaves.get quarter).length) : rows index = List.ofFn
      (fun cell => (programs.get index) cell) :=
    (vectorOfFn_apply _ index).trans (ofFn_congr fun cell => (programRead index cell).symm)
  have inventory : intervalOccurrences.get quarter = (Radial.positions.get quarter).flatMap
      (fun index => List.ofFn fun cell : Fin (sizes index) =>
        (⟨index, cell⟩ : (index : Fin (leaves.get quarter).length) × Fin (sizes index))) :=
    DependentVector.ofFn_get _ quarter
  have mapped := Prepared.partition_word_inventory sizes programs rows rowRead (Radial.positions.get quarter)
    (intervalOccurrences.get quarter) inventory
  have pointers := Map.map_congr_left (values := intervalOccurrences.get quarter)
    (fun entry _ => (programRead entry.1 entry.2).symm)
  have rowsRead := Flatten.flatMap_congr_direct rows
    (fun index => List.ofFn fun cell : Fin (sizes index) =>
      CellPrograms.program ((sourceRows.get quarter).get index).cells cell)
    (Radial.positions.get quarter) (fun index _ => vectorOfFn_apply _ index)
  exact pointers.trans (mapped.trans (rowsRead.trans (source_word quarter).symm))

/-- The old complete normalized output is the exact same programme fold of these retained weighted occurrences. -/
public theorem target_output (quarter : Quadrant) :
    (Realized.Canonical.observations.get quarter).summary.folds.1 = RefinementProgram.outputSum
      ((intervalOccurrences.get quarter).map
        (fun entry => CellPrograms.program ((sourceRows.get quarter).get entry.1).cells entry.2)) :=
  (Realized.Canonical.observations.get quarter).summary.folds_output.trans
    (congrArg RefinementProgram.outputSum (target_word quarter).symm)

/-- Genuine saved per-cell controllers compare both supplied interval and original fourteen-table whole outputs. -/
public def comparisonAt (quarter : Quadrant) := RefinementProgram.outputSum_map_compare_ofObservations
  (fun entry : (index : Fin (leaves.get quarter).length) × Fin (partition quarter index).count =>
    ((intervalPrograms.get quarter).get entry.1) entry.2)
  (fun entry => CellPrograms.program ((sourceRows.get quarter).get entry.1).cells entry.2)
  (fun entry => ((intervalHeads.get quarter).get entry.1) entry.2)
  (fun entry => CellPrograms.head ((sourceRows.get quarter).get entry.1).cells entry.2)
  (fun entry => intervalHead_original quarter entry.1 entry.2)
  (fun _ => CellPrograms.head_original _ _)
  (fun entry => interval_radial_compared quarter entry.1 entry.2)
  (intervalOccurrences.get quarter) (intervalOutput quarter)
    (Realized.Canonical.observations.get quarter).summary.folds.1
  ((intervalOutput_original quarter).trans (congrArg RefinementProgram.outputSum (intervalWord_mapping quarter)))
  (target_output quarter)

/-- Retain the same actual observed whole-output comparisons before operational requests read their controllers. -/
public def comparisons := DependentVector.ofFn comparisonAt

/-- Only the same completed whole comparison and original supplied wholefolds are read by each request callback. -/
public def meanings := DependentVector.ofFn fun quarter : Quadrant =>
  let actual := comparisons.get quarter
  actual.onOutputs (intervalOutput quarter) (Realized.Canonical.observations.get quarter).summary.folds.1
    (actual.source_eq.trans ((intervalOutput_original quarter).trans
      (congrArg RefinementProgram.outputSum (intervalWord_mapping quarter))).symm)
    (actual.target_eq.trans (target_output quarter).symm)

/-- The same original quotient source reaches the old complete normalized fourteen-table observation. -/
public def source_meanings := DependentVector.ofFn fun quarter : Quadrant =>
  (physicalIntervalMeanings.get quarter).trans (meanings.get quarter)

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Anchored

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The exact original refinement path type retains its complete endpoint and vertex indices. -/
private def StoredPath (quarter : Quadrant) := Refinement (by decide : (0 : Rational) < 1)
  (quotientComparisons.get quarter).traversal.initial.direction (Realized.originals.get quarter).terminal
    (Realized.Canonical.vertices.get quarter)

/-- The original path and supplied forward source tuple retain their complete constructor identity together. -/
private theorem forward_pair (quarter : Quadrant) :
    (⟨Realized.Canonical.paths.get quarter, Realized.Canonical.forwardSources.get quarter⟩ :
      PSigma fun path : StoredPath quarter => Refinement.Sources Realized.Canonical.canonical
        Realized.Canonical.canonicalFolds false path (Realized.Canonical.initials.get quarter)
          (Realized.Canonical.lastAnchors.get quarter)) =
    ⟨Realized.Canonical.refine quarter,
      Refinement.Sources.ofForward (Realized.originals.get quarter)
        (Realized.Canonical.vertices.get quarter) (Realized.Canonical.vertices_original quarter)
        (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)
        (Realized.Canonical.forward.get quarter)⟩ := by
  have retained {first last : StoredPath quarter} (same : first = last)
      (value : Refinement.Sources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false last
        (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)) :
      (⟨first, Eq.ndrec (motive := fun path : StoredPath quarter => Refinement.Sources
        Realized.Canonical.canonical Realized.Canonical.canonicalFolds false path
          (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter))
            value same.symm⟩ : PSigma fun path : StoredPath quarter => Refinement.Sources
              Realized.Canonical.canonical Realized.Canonical.canonicalFolds false path
                (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)) =
      ⟨last, value⟩ := by
    cases same
    rfl
  rewrite [show Realized.Canonical.forwardSources.get quarter = Realized.Canonical.adoptForward quarter from
    DependentVector.ofFn_get _ quarter]
  dsimp only [Realized.Canonical.adoptForward]
  exact retained (Realized.Canonical.paths_original quarter) _

/-- The original complete tuple equation reads its same supplied fold without expanding any actual source bank. -/
private theorem forward_fold_readback {parameter : Rational} {positive : 0 < parameter}
    {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
    {original : Realization positive turns base entries} (sources : Realization.Sources original)
    (count : {value : Nat // value = entries.length})
    (observed : Realization.Sources.Observation original sources count.val count.property) :
    (Refinement.Sources.Original.forward sources count observed).folds.1 = observed.summary.folds.1 := by
  rewrite [Refinement.Sources.Original.forward_original]
  rfl

/-- The retained original forward leaf has its exact original dependent type. -/
private def Leaf (quarter : Quadrant) := Refinement.Sources.Original false (Realized.originals.get quarter)

/-- Read only the supplied original leaf output while keeping the complete dependent source tuple opaque. -/
private def leafOutput (quarter : Quadrant) (value : Leaf quarter) : CoherentNamed :=
  (Refinement.Sources.Original.folds value).1

/-- The saved forward leaf reads its exact supplied fourteen-table output through the original complete tuple law. -/
private theorem forward_output (quarter : Quadrant) :
    (Realized.Canonical.forward.get quarter).folds.1 =
      (Realized.Canonical.observations.get quarter).summary.folds.1 := by
  have selected : Realized.Canonical.forward.get quarter = Refinement.Sources.Original.forward
      (Realized.sources.get quarter) ⟨(Radial.positions.get quarter).length, rfl⟩
        (Realized.Canonical.observations.get quarter) := DependentVector.ofFn_get _ quarter
  have mapped := congrArg (leafOutput quarter) selected
  exact mapped.trans (forward_fold_readback (Realized.sources.get quarter)
    ⟨(Radial.positions.get quarter).length, rfl⟩ (Realized.Canonical.observations.get quarter))

/-- The completed original refinement observation retains the same old fourteen-table whole output. -/
private theorem completed_output (quarter : Quadrant) :
    (Realized.Canonical.completed.get quarter).output =
      (Realized.Canonical.observations.get quarter).summary.folds.1 := by
  have selected := congrArg (fun value : Realized.Canonical.Completed quarter => value.output)
    (show Realized.Canonical.completed.get quarter = _ from DependentVector.ofFn_get _ quarter)
  have mapped := congrArg (fun value : PSigma fun path : StoredPath quarter => Refinement.Sources
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds false path
        (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter) =>
    (Refinement.Sources.prepare Realized.Canonical.canonical Realized.Canonical.canonicalFolds
      Realized.Canonical.canonicalOutput_original rfl Realized.Canonical.canonicalHeads
        (Purelib.Data.Vector.Basic.vectorOfFn_apply _) value.1 value.2).output) (forward_pair quarter)
  exact selected.trans (mapped.trans
    ((Refinement.Sources.Observation.prepare_forward_output (Realized.originals.get quarter)
      (Realized.Canonical.vertices.get quarter) (Realized.Canonical.vertices_original quarter)
      (Realized.Canonical.initials.get quarter) (Realized.Canonical.lastAnchors.get quarter)
      (Realized.Canonical.forward.get quarter) Realized.Canonical.canonicalOutput_original rfl
      Realized.Canonical.canonicalHeads (Purelib.Data.Vector.Basic.vectorOfFn_apply _)).trans
        (forward_output quarter)))

/-- The same retained normalized wholefold has its already completed original independent-scan endpoint reading. -/
private def normalized (quarter : Quadrant) : Endpoint.Reading
    (Realized.Canonical.observations.get quarter).summary.folds.1
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 (quotientComparisons.get quarter).traversal.crossings :=
  Eq.ndrec (motive := fun output => Endpoint.Reading output
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
      Realized.Canonical.canonicalFolds.1 (quotientComparisons.get quarter).traversal.crossings)
    (Realized.Canonical.readings.get quarter) (completed_output quarter)

/-- The same quotient source output reads both original endpoint observations and its own independent scanner count. -/
public def prepare (quarter : Quadrant) : Endpoint.Reading (banks.get quarter).output
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 (quotientComparisons.get quarter).traversal.crossings :=
  (source_meanings.get quarter).trans (normalized quarter)

/-- Retain the four original source-to-endpoint controllers once without preparing any observer or programme again. -/
@[expose] public def readings := DependentVector.ofFn prepare

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Anchored

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List.OfFn.Basic (ofFn_congr)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath (Traces)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Retain the one missing original certified diamond period programme shared by every independent endpoint pair. -/
@[expose] public def canonicalPeriod := Realized.Canonical.canonical.periodProgram

/-- The same canonical saved heads and wholefolds have their genuine programme-to-geometry controller once. -/
@[expose] public def periodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  Realized.Canonical.canonical.programs Realized.Canonical.canonicalHeads (vectorOfFn_apply _) [0, 1, 2, 3]
  Realized.Canonical.canonicalFolds.1 Realized.Canonical.canonicalFolds.2
  Realized.Canonical.canonicalOutput_original rfl

/-- Normalize only the supplied original endpoint's saved raw folds through its same canonical period controller. -/
public def endpointCompared {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds phase) :=
  Endpoint.equivalent actual.initial.quadrant actual.initial.time actual.raw
    Realized.Canonical.canonicalFolds actual.fold actual.fold_eq
    (Endpoint.folds_equivalent Realized.Canonical.canonical actual.initial.quadrant actual.initial.program
      Realized.Canonical.canonicalHeads actual.head (vectorOfFn_apply _) actual.head_eq actual.raw
        actual.raw_output actual.raw_geometric) periodCompared

/-- A supplied original endpoint head retains its already derived own normalized-output controller together. -/
@[expose] public def ComparedEndpoint {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds phase) :=
  {head : CoherentNamed // head = actual.fold.1} × Equivalence.NamedEquivalent actual.fold.1.name
    (geometricNamed actual.fold.2).name

/-- Complete the missing endpoint controller before retaining it beside its exact original saved head. -/
public def compareEndpoint {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds phase) :
    ComparedEndpoint actual := ⟨⟨actual.fold.1, rfl⟩, endpointCompared actual⟩

/-- Cache four eager original-head/controller tuples on the same complete initial endpoint observations. -/
@[expose] public def initialCompared := DependentVector.ofFn fun quarter : Quadrant =>
  compareEndpoint (Realized.Canonical.initials.get quarter)

/-- Cache four eager independent terminal-head/controller tuples while retaining both original endpoint folds. -/
@[expose] public def terminalCompared := DependentVector.ofFn fun quarter : Quadrant =>
  compareEndpoint (Realized.Canonical.terminals.get quarter)

/-- Actual quotient-curve endpoint incidence compares the two independently retained adjacent anchor folds. -/
public def meeting (quarter : Quadrant) := Endpoint.Observation.equivalent_ofComparisons
  Realized.Canonical.canonical canonicalPeriod rfl Realized.Canonical.canonicalFolds rfl
  (quotientComparisons.get quarter).traversal.terminal.direction
  (quotientComparisons.get (Quadrant.next quarter)).traversal.initial.direction
  (Traces.Comparisons.meeting quotientComparisons quarter)
  (Realized.Canonical.terminals.get quarter) (Realized.Canonical.initials.get (Quadrant.next quarter))
  (terminalCompared.get quarter).2 (initialCompared.get (Quadrant.next quarter)).2

/-- Retain the four genuine inter-occurrence controllers before endpoint-reading callbacks use them. -/
@[expose] public def meetings := DependentVector.ofFn meeting

/-- Only the original quotient scanner initial direction is read at each retained quarter. -/
@[expose] public def initial (quarter : Quadrant) := (quotientComparisons.get quarter).traversal.initial.direction

/-- Only the original quotient scanner terminal direction is read at the same quarter. -/
@[expose] public def terminal (quarter : Quadrant) := (quotientComparisons.get quarter).traversal.terminal.direction

/-- A certified original quarter index views its actual source and target phases without copying a scan. -/
@[expose] public def Step (first last : Direction (1 : Rational)) :=
  {quarter : Quadrant // first = initial quarter ∧ last = terminal quarter}

/-- The genuine four-quarter closed path retains the exact source order and independently proved endpoint incidence. -/
public def path : Purelib.Data.List.Path Step (fun _ => True) (initial 0)
    [initial 1, initial 2, initial 3, initial 0] :=
  .cons ⟨0, rfl, (Traces.Comparisons.meeting quotientComparisons 0).symm⟩
    (.cons ⟨1, rfl, (Traces.Comparisons.meeting quotientComparisons 1).symm⟩
      (.cons ⟨2, rfl, (Traces.Comparisons.meeting quotientComparisons 2).symm⟩
        (.cons ⟨3, rfl, (Traces.Comparisons.meeting quotientComparisons 3).symm⟩ (.nil _ True.intro))))

/-- Each bounded path occurrence is exactly its same original chronological quarter index. -/
private theorem step_index : ∀ index : Quadrant, (path.step index).val = index := by decide

/-- Read the genuine bounded quarter index of each endpoint occurrence, including the closed first index. -/
private def anchorIndex (index : Fin 5) : Quadrant := ⟨index.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Each endpoint occurrence reads only its same original complete initial output. -/
private def anchorHead (index : Fin 5) := (Realized.Canonical.initials.get (anchorIndex index)).fold.1

/-- Cache the five genuine occurrence anchors before the whole-path fold reads them. -/
public def anchors : VectorData CoherentNamed 5 := vectorOfFn anchorHead

/-- The original initial occurrence reads its same completed endpoint fold. -/
private theorem anchor_initial (quarter : Quadrant) :
    anchors quarter.castSucc = (Realized.Canonical.initials.get quarter).fold.1 :=
  (vectorOfFn_apply _ _).trans (congrArg (fun index : Quadrant =>
    (Realized.Canonical.initials.get index).fold.1) (Fin.ext (Nat.mod_eq_of_lt quarter.isLt)))

/-- The genuine next occurrence reads the next original complete initial anchor, with the closing cut kept explicit. -/
private theorem anchor_terminal (quarter : Quadrant) :
    anchors quarter.succ = (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1 :=
  (vectorOfFn_apply _ _).trans (congrArg (fun index : Quadrant =>
    (Realized.Canonical.initials.get index).fold.1) (show
      (anchorIndex quarter.succ) = Quadrant.next quarter from
        (show ∀ entry : Quadrant, anchorIndex entry.succ = Quadrant.next entry from by decide) quarter))

/-- Every actual path step reads only its same saved original whole-source output. -/
public def output {first last : Direction (1 : Rational)} (actual : Step first last) :=
  (banks.get actual.val).output

/-- Each actual occurrence retains the signed count of its own original quotient scanner. -/
@[expose] public def counts (quarter : Quadrant) := (quotientComparisons.get quarter).traversal.crossings

/-- Genuine adjacent anchor comparison transports the same completed source reading without changing its count. -/
private def adjacent (quarter : Quadrant) : Endpoint.Reading (banks.get quarter).output
    (Realized.Canonical.initials.get quarter).fold.1
    (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1
    Realized.Canonical.canonicalFolds.1 (counts quarter) := by
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact (counts quarter : Canonical))
    Realized.Canonical.canonicalFolds.1
  let before := subtractName (Realized.Canonical.terminals.get quarter).fold.1
    (Realized.Canonical.initials.get quarter).fold.1
  let after := subtractName (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1
    (Realized.Canonical.initials.get quarter).fold.1
  have changed := Congruence.coherentAdd_respects
    (Realized.Canonical.terminals.get quarter).fold.1
    (Realized.Canonical.initials.get (Quadrant.next quarter)).fold.1
    (CoherentNamed.neg (Realized.Canonical.initials.get quarter).fold.1)
    (CoherentNamed.neg (Realized.Canonical.initials.get quarter).fold.1)
    (meetings.get quarter) (Equivalence.NamedEquivalent.refl _)
  exact (Anchored.readings.get quarter).trans
    (Congruence.coherentAdd_respects before after increment increment changed (Equivalence.NamedEquivalent.refl _))

/-- Retain all four same-source adjacent-anchor readings before the chronological whole-path fold is constructed. -/
private def adjacentReadings := DependentVector.ofFn adjacent

/-- Each retained path occurrence uses its same saved output, count and both cached occurrence anchors. -/
public def readingAt (quarter : Quadrant) : Endpoint.Reading (output (path.step quarter))
    (anchors quarter.castSucc) (anchors quarter.succ) Realized.Canonical.canonicalFolds.1 (counts quarter) := by
  have sameOutput : output (path.step quarter) = (banks.get quarter).output :=
    congrArg (fun index : Quadrant => (banks.get index).output) (step_index quarter)
  rewrite [sameOutput, anchor_initial, anchor_terminal]
  exact adjacentReadings.get quarter

/-- The original saved four-source fold retains the exact same chronological path output order. -/
public theorem output_original : Windows.Observations.output = Sum.sumList (path.readSteps output) := by
  have order : path.readSteps output = List.ofFn (fun quarter : Quadrant => (banks.get quarter).output) :=
    (path.readSteps_eq_ofFn output).trans (ofFn_congr fun quarter =>
      congrArg (fun index : Quadrant => (banks.get index).output) (step_index quarter))
  exact congrArg Sum.sumList order.symm

/-- Fold the completed same-source readings on their genuine original path and saved whole output. -/
@[expose] public def whole := Endpoint.Reading.path_ofIndexedObservations Realized.Canonical.canonicalFolds.1
  output path anchors counts readingAt Windows.Observations.output output_original

/-- Each original quarter supplies its own genuine included-cut crossing formula. -/
private theorem counts_original (quarter : Quadrant) :
    counts quarter = if quarter.val = 0 ∨ quarter.val = 2 then 0 else -1 :=
  FramePath.quotient_crossings (preparations.get quarter) (traces.get quarter) (quotientComparisons.get quarter)

/-- The four actual original scanner formulas derive the whole coefficient without any source reading premise. -/
private theorem count_value : whole.2.1.val = -2 := by
  have ordered := congrArg (fun values : List Int => values.foldr Int.add 0) (ofFn_congr counts_original)
  exact whole.2.1.property.1.trans (ordered.trans (by decide))

/-- Genuine cyclic source endpoint incidence removes only the endpoint discrepancy, preserving the computed count. -/
private def close_phase_reading (count : Int)
    (original : Endpoint.Reading Windows.Observations.output (anchors 0) (anchors (Fin.last 4))
      Realized.Canonical.canonicalFolds.1 count) :
    Equivalence.NamedEquivalent Windows.Observations.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
      Realized.Canonical.canonicalFolds.1).name := by
  have closed : anchors (Fin.last 4) = anchors 0 := by
    have same : anchorIndex (Fin.last 4) = anchorIndex 0 := rfl
    exact (vectorOfFn_apply anchorHead (Fin.last 4)).trans
      ((congrArg (fun index : Quadrant => (Realized.Canonical.initials.get index).fold.1) same).trans
        (vectorOfFn_apply anchorHead (0 : Fin 5)).symm)
  have reading := original
  rewrite [closed] at reading
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
    Realized.Canonical.canonicalFolds.1
  let zero := CoherentNamed.Coherence.exact 0
  have cancel : Equivalence.NamedEquivalent (subtractName (anchors 0) (anchors 0)).name zero.name :=
    Arithmetic.Neg.coherentAdd_neg_right (anchors 0)
  have reduced := Congruence.coherentAdd_respects (subtractName (anchors 0) (anchors 0)) zero
    increment increment cancel (Equivalence.NamedEquivalent.refl increment.name)
  exact reading.trans (reduced.trans (Arithmetic.Add.coherentAdd_zero_left increment))

/-- The original frame-window observation reads its exact anchored transition phase at the selected seam.

The two endpoint heads are both retained operands of the independently
scanned phase. The branch inherited from the prior quarters supplies the
signed winding change of this same transition occurrence.
-/
public def branch_reading (quarter : Quadrant) :
    Endpoint.Reading (Windows.Observations.outputs.get quarter)
      (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
      Realized.Canonical.canonicalFolds.1
      ((anchoredPhaseWalk.get quarter).2.final.winding - (anchoredPhaseWalk.get quarter).1.winding) := by
  let branch := anchoredPhaseWalk.get quarter
  let read := (Windows.Observations.meanings.get quarter).symm.trans (Anchored.readings.get quarter)
  have count : (quotientComparisons.get quarter).traversal.crossings =
      branch.2.final.winding - branch.1.winding := by
    rewrite [branch.2.winding_eq, Int.add_comm branch.1.winding, Int.add_sub_cancel]
    rfl
  exact Eq.ndrec (motive := fun winding : Int => Endpoint.Reading (Windows.Observations.outputs.get quarter)
    (Realized.Canonical.initials.get quarter).fold.1 (Realized.Canonical.terminals.get quarter).fold.1
    Realized.Canonical.canonicalFolds.1 winding) read count

/-- The same anchored sphere branches, viewed on the exact dependent source path. -/
private def sequentialPhases :
    Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Sequential
      (fun quarter : Quadrant => quotientComparisons.get quarter)
      (path.readSteps (fun step => step.val)) (Traces.Comparisons.anchor quotientComparisons) :=
  .cons anchoredPhaseWalk.first (.cons anchoredPhaseWalk.second
    (.cons anchoredPhaseWalk.third (.cons anchoredPhaseWalk.fourth (.nil anchoredPhaseWalk.final))))

/-- The original four phase branches read their saved output with the actual total winding change. -/
public def anchored_reading : Endpoint.Reading Windows.Observations.output (anchors 0)
    (anchors (Fin.last 4)) Realized.Canonical.canonicalFolds.1
    (anchoredPhaseWalk.final.winding - (Traces.Comparisons.anchor quotientComparisons).winding) :=
  let read := fun index : Quadrant => (quotientComparisons.get (path.step index).val).traversal.crossings
  have ordered : path.positions.map counts = path.positions.map read :=
    Purelib.Data.List.Map.map_congr_left (fun index _ => (congrArg counts (step_index index)).symm)
  let countOriginal := whole.2.1.property.2.trans (congrArg (fun values => values.foldr Int.add 0) ordered)
  Endpoint.Reading.ofSequential (fun quarter : Quadrant => quotientComparisons.get quarter) path
    (fun step => step.val) sequentialPhases Windows.Observations.output (anchors 0) (anchors (Fin.last 4))
    Realized.Canonical.canonicalFolds.1 whole.2.1.val countOriginal whole.2.2

/-- The saved transition source reads the signed winding change of the original anchored phase walk.

The original ordered source folds and canonical period remain operands.
The geometric closure identifies the endpoint anchors, and the actual
anchored walk supplies the retained signed coefficient.
-/
public def anchored_source : Equivalence.NamedEquivalent Windows.Observations.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      ((anchoredPhaseWalk.final.winding - (Traces.Comparisons.anchor quotientComparisons).winding : Int) : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  close_phase_reading _ anchored_reading

/-- The unchanged original twelve programmes have the canonical period reading derived from their genuine geometry. -/
public def quotient_period : Equivalence.NamedEquivalent quotientOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((-2 : Int) : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => Equivalence.NamedEquivalent quotientOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
      Realized.Canonical.canonicalFolds.1).name)
    (Windows.Observations.source_meaning.symm.trans (close_phase_reading _ whole.2.2)) count_value

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Closed

namespace Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Period

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Retain the same exact signed integer factor used by both independently proved original source readings. -/
private def factor : Canonical := ((-2 : Int) : Canonical)

/-- Retain the exact rational inverse of that displayed signed factor without any source or period observation. -/
private def inverse : Canonical := ⟨-1 / 2, 0⟩

/-- The actual displayed rational factors multiply to the original unit by closed finite coefficient calculation. -/
private theorem inverse_factor : inverse * factor = 1 := by
  change (⟨-1 / 2, 0⟩ : Canonical) * ⟨-2, 0⟩ = ⟨1, 0⟩
  decide

/-- The exact factor name is shared by both original period observations. -/
private def factorHead := CoherentNamed.Coherence.exact factor

/-- The exact inverse name is retained once outside every period comparison callback. -/
private def inverseHead := CoherentNamed.Coherence.exact inverse

/-- The two original source meanings compare the same nonzero signed multiples of the distinct retained periods. -/
private def scaled : Equivalence.NamedEquivalent (CoherentNamed.mul factorHead circle).name
    (CoherentNamed.mul factorHead Realized.Canonical.canonicalFolds.1).name :=
  (intMultiple_mul circle (-2)).symm.trans (quotient_period.symm.trans Closed.quotient_period)

/-- The actual retained exact factors have their finite productive multiplication reading. -/
private def factorMeaning : Equivalence.NamedEquivalent (CoherentNamed.mul inverseHead factorHead).name
    (CoherentNamed.Coherence.exact 1).name :=
  Eq.ndrec (motive := fun value : Canonical => Equivalence.NamedEquivalent
    (CoherentNamed.mul inverseHead factorHead).name (CoherentNamed.Coherence.exact value).name)
    (Name.Coherent.Exact.Arithmetic.exact_mul inverse factor) inverse_factor

/-- Applying the exact inverse reads the same supplied original period without selecting a completed value. -/
private def undo (value : CoherentNamed) : Equivalence.NamedEquivalent
    (CoherentNamed.mul inverseHead (CoherentNamed.mul factorHead value)).name value.name :=
  (Product.Laws.coherentMul_assoc inverseHead factorHead value).symm.trans
    ((Product.Congruence.coherentMul_respects (CoherentNamed.mul inverseHead factorHead)
      (CoherentNamed.Coherence.exact 1) value value factorMeaning (Equivalence.NamedEquivalent.refl _)).trans
        (Arithmetic.Mul.coherentMul_one_left value))

/-- Retain the actual inverse-factor controller on the unchanged original sphere circle output. -/
private def circleUndo := undo circle

/-- Retain the independent inverse-factor controller on the old canonical diamond wholefold. -/
private def diamondUndo := undo Realized.Canonical.canonicalFolds.1

/-- The same retained signed-source comparison is transported by the same actual exact inverse name. -/
private def inverselyScaled := Product.Congruence.coherentMul_respects inverseHead inverseHead
  (CoherentNamed.mul factorHead circle) (CoherentNamed.mul factorHead Realized.Canonical.canonicalFolds.1)
  (Equivalence.NamedEquivalent.refl inverseHead.name) scaled

/-- The independently retained sphere circle and canonical diamond outputs have the same derived period units.

Both original owners remain distinct. Genuine whole-interval source
comparisons give their same minus-two multiple first; only the exact
finite rational factor is cancelled, with no exponential or integer premise.
-/
public def identification : Equivalence.NamedEquivalent circle.name Realized.Canonical.canonicalFolds.1.name :=
  circleUndo.symm.trans (inverselyScaled.trans diamondUndo)

/-- The original physical frame source retains its own scanner coefficient in those now-compared period units. -/
public def physical_reading : Equivalence.NamedEquivalent Purelib.Examples.Geometry.Sphere.physical.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (winding : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  scanned_period.trans ((intMultiple_respects circle Realized.Canonical.canonicalFolds.1 identification winding).trans
    (intMultiple_mul Realized.Canonical.canonicalFolds.1 winding))

end Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings.Period
