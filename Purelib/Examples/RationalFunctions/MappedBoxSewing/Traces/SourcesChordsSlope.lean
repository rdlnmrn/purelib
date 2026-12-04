module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Coefficients
import Purelib.Polynomial.Dense.Derivative
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Traces
namespace Sources
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Geometric
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
namespace Chords
namespace Slope
open Purelib.Polynomial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
variable (root : Fin 4)
/-- The same original source and chord curves retain their actual pair positions. -/
@[expose] public def pairedCurves (index : Fin (leaves.get root).length) (side : Fin 2) :=
  if side = 0 then (retained.get root).outputCurve else (geometry.get root).curves index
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
    (retained.get root).edgePartials = ((geometry.get root).source index).edge.derivatives := by
  have viewed := congrArg (fun edge => edge.derivatives) ((geometry.get root).source_edge index)
  have restricted := congrArg (fun value : Prepared
      (retained.get root).outputCurve ((physical.get root) index).start ((physical.get root) index).finish =>
    value.edge.derivatives) ((banks.get root).pieces_original index)
  exact (retained.get root).edgePartials_eq.trans (viewed.trans restricted).symm
/-- Paired derivative rows retain the original Trace table and the saved missing chord table. -/
private def partials : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData (VectorData CoordinatePolynomial 2) 2) (leaves.get root).length) :=
  .ofFn fun root => vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then (retained.get root).edgePartials else (targetPartials.get root) index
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
  Dense.Derivative.derivative (-(retained.get root).outputPrepared.edge.realPart)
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
      (retained.get root).outputCurve ((physical.get root) index).start ((physical.get root) index).finish =>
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
private theorem sourceFloors_length : (floors.get root).length = (leaves.get root).length := by
  dsimp only [floors]
  rewrite [vectorOfFn_apply]
  exact Map.length_map _ _
/-- Read one already retained original source floor without reevaluating a sign certificate or Horner bound. -/
private def sourceFloor (index : Fin (leaves.get root).length) : Rational :=
  (floors.get root)[index.val]'((sourceFloors_length root).symm ▸ index.isLt)
/-- Each saved floor belongs to the same original strict source-cell view. -/
private theorem sourceFloor_original (index : Fin (leaves.get root).length) :
    sourceFloor root index = ((geometry.get root).cell index).pivotCertificate.squaredFloor := by
  have original : floors.get root = (leaves.get root).map
      (fun leaf => leaf.2.pivotCertificate.squaredFloor) := vectorOfFn_apply _ root
  have actual : sourceFloor root index =
      ((leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
    have read (values : List Rational)
        (same : values = (leaves.get root).map (fun leaf => leaf.2.pivotCertificate.squaredFloor))
        (bound : index.val < values.length) : values[index.val]'bound =
          ((leaves.get root)[index.val]'index.isLt).2.pivotCertificate.squaredFloor := by
      cases same
      exact Map.getElem_map _ _ index.val index.isLt bound
    exact read (floors.get root) original ((sourceFloors_length root).symm ▸ index.isLt)
  exact actual.trans (((geometry.get root).cell_squaredFloor index).trans
    ((banks.get root).cell_squaredFloor index)).symm
/-- The original slope-source owner remains indexed by the same actual retained paired coefficient rows. -/
public abbrev SlopeBank (root : Fin 4) := SlopeSources (pairedCurves root) (pairedIntervals root)
  (pairedPrepared root) (geometry.get root).cell (geometry.get root).first (geometry.get root).last
  (axes.get root) (pivots.get root) (transverses.get root) (pivotDerivatives.get root)
  (transverseDerivatives.get root)
/-- Construct only the missing original slope stages on the same retained paired rows. -/
public def prepareSlopes : SlopeBank root := SlopeSources.ofCaches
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
@[expose] public def slopes : DependentVector SlopeBank := .ofFn prepareSlopes
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Approximation.Gaussian.Coherent.Additive
/-- Paired program rows retain the original physical-leaf and raw-chord program pointers. -/
public def programs : DependentVector (fun root : Fin 4 =>
    VectorData (VectorData RefinementProgram 2) (leaves.get root).length) := .ofFn fun root =>
  vectorOfFn fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then ((banks.get root).sources.get index).program else (chordSources.get root).programs index
/-- Every paired program position reads its same original physical or chord source cache. -/
private theorem programs_original (index : Fin (leaves.get root).length) (side : Fin 2) :
    ((programs.get root) index) side = if side = 0 then ((banks.get root).sources.get index).program else
      (chordSources.get root).programs index := by
  have table : programs.get root = vectorOfFn (fun index => vectorOfFn fun side : Fin 2 =>
      if side = 0 then ((banks.get root).sources.get index).program else (chordSources.get root).programs index) :=
    DependentVector.ofFn_get _ root
  have row := vectorOfFn_apply (fun index => vectorOfFn fun side : Fin 2 =>
    if side = 0 then ((banks.get root).sources.get index).program else (chordSources.get root).programs index) index
  have entry := vectorOfFn_apply (fun side : Fin 2 =>
    if side = 0 then ((banks.get root).sources.get index).program else (chordSources.get root).programs index) side
  exact (congrArg (fun entries => (entries index) side) table).trans
    ((congrArg (fun entries => entries side) row).trans entry)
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
  have partialsSame : (partials.get root index) 0 = (retained.get root).edgePartials :=
    (partials_original root index 0).trans (sourcePartials_original root index).symm
  have viewed := ((geometry.get root).source index).turningExpression_eq_of_edge
    ((banks.get root).pieces.get index) ((geometry.get root).source_edge index) (retained.get root).edgePartials 1
  have restricted := congrArg (fun value : Prepared (retained.get root).outputCurve
      ((physical.get root) index).start ((physical.get root) index).finish =>
    value.turningExpression (retained.get root).edgePartials 1) ((banks.get root).pieces_original index)
  have original : ((geometry.get root).source index).turningExpression (retained.get root).edgePartials 1 =
      (retained.get root).outputPrepared.turningExpression (retained.get root).edgePartials 1 :=
    viewed.trans (restricted.trans ((retained.get root).outputPrepared.turningExpression_restrict
      (retained.get root).edgePartials 1 ((physical.get root) index).start ((physical.get root) index).finish))
  exact (vectorOfFn_apply _ root).trans (original.symm.trans
    (congrArg (fun bank => ((geometry.get root).source index).turningExpression bank 1) partialsSame.symm))
/-- The common primitive programs scale only the same retained symmetric kernel source programs. -/
private def common : DependentVector (fun root : Fin 4 =>
    VectorData RefinementProgram (leaves.get root).length) := .ofFn fun root => vectorOfFn fun index =>
  ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical)
/-- Original physical leaf occurrence positions are materialized once, with all multiplicities retained. -/
@[expose] public def positions : DependentVector (fun root : Fin 4 => List (Fin (leaves.get root).length)) :=
  .ofFn fun root => List.ofFn (fun index : Fin (leaves.get root).length => index)
/-- Retain each original physical source program word once. -/
@[expose] public def sourceWord : VectorData (List RefinementProgram) 4 := vectorOfFn fun root => (banks.get root).word
/-- Retain each same ordered original raw-chord program word once. -/
@[expose] public def targetWord : VectorData (List RefinementProgram) 4 := vectorOfFn fun root =>
  List.ofFn (chordSources.get root).programs
/-- Fold the original already saved physical source heads once. -/
@[expose] public def sourceOutput : VectorData CoherentNamed 4 := vectorOfFn fun root => (banks.get root).outputSum
/-- Fold the original already saved chord heads once, without calling any output factory. -/
@[expose] public def targetOutput : VectorData CoherentNamed 4 := vectorOfFn fun root =>
  Sum.sumList (List.ofFn (chordSources.get root).heads)
/-- Retain each missing complete physical source-word geometry once. -/
@[expose] public def sourceGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun root =>
  RefinementProgram.geometricSum (sourceWord.get root)
/-- Retain each missing complete chord-word geometry once. -/
@[expose] public def targetGeometric : VectorData GeometricApproximation 4 := vectorOfFn fun root =>
  RefinementProgram.geometricSum (targetWord.get root)
/-- The saved physical head fold belongs to its same original retained source-program word. -/
public theorem sourceOutput_original : sourceOutput.get root =
    RefinementProgram.outputSum (sourceWord.get root) := by
  have original : sourceWord.get root = (banks.get root).word := vectorOfFn_apply _ root
  exact (vectorOfFn_apply _ root).trans ((banks.get root).outputSum_original.trans
    (congrArg RefinementProgram.outputSum original.symm))
/-- The saved chord head fold belongs to its same original retained chord-program word. -/
public theorem targetOutput_original : targetOutput.get root =
    RefinementProgram.outputSum (targetWord.get root) := by
  have output : targetOutput.get root = Sum.sumList (List.ofFn (chordSources.get root).heads) :=
    vectorOfFn_apply _ root
  have word : targetWord.get root = List.ofFn (chordSources.get root).programs := vectorOfFn_apply _ root
  have heads := ofFn_congr (fun index => (chordSources.get root).head_original index)
  have mapped := map_ofFn (function := (chordSources.get root).programs)
    (transform := fun program => program.output)
  exact output.trans ((congrArg Sum.sumList heads).trans ((congrArg Sum.sumList mapped.symm).trans
    ((RefinementProgram.outputSum_eq_sumList _).symm.trans (congrArg RefinementProgram.outputSum word.symm))))
/-- The same actual positions select exactly the saved physical source word. -/
private theorem sourceWord_original : (positions.get root).map
    (fun index => ((programs.get root) index) 0) = sourceWord.get root := by
  rewrite [show positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      DependentVector.ofFn_get _ root,
    show sourceWord.get root = (banks.get root).word from vectorOfFn_apply _ root,
    (banks.get root).word_original, map_ofFn]
  exact ofFn_congr (fun index => programs_original root index 0)
/-- The same actual positions select exactly the saved raw-chord source word. -/
private theorem targetWord_original : (positions.get root).map
    (fun index => ((programs.get root) index) 1) = targetWord.get root := by
  rewrite [show positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      DependentVector.ofFn_get _ root,
    show targetWord.get root = List.ofFn (chordSources.get root).programs from vectorOfFn_apply _ root, map_ofFn]
  exact ofFn_congr (fun index => programs_original root index 1)
/-- The retained common program reads the same symmetric kernel source and its genuine half factor. -/
private theorem common_original (index : Fin (leaves.get root).length) :
    (common.get root) index = ((slopes.get root).sources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical) := by
  dsimp only [common]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl
/-- Genuine actual source, chord and common-primitive caches derive both saved whole output comparisons. -/
private def comparison := segment_word_compare_ofSourcesAndWholeObservations
  (pairedCurves root) (pairedIntervals root) (pairedPrepared root) (axes.get root)
  (fun index side => (partials.get root index) side) (partials_original root)
  (fun index side => (pivots.get root index) side) (fun index side => (transverses.get root index) side)
  (fun index side => (pivotDerivatives.get root index) side)
  (fun index side => (transverseDerivatives.get root index) side)
  (pivots_original root) (transverses_original root) (pivotDerivatives_original root)
  (transverseDerivatives_original root) (slopes.get root).radii (slopes.get root).factors
  (slopes.get root).factor_original (geometry.get root).cell
  (sourcePivot_original root) (sourceTransverse_original root)
  (geometry.get root).first (geometry.get root).last (geometry.get root).first_point (geometry.get root).last_point
  (domains root) (geometry.get root).curves_original (fun _ => rfl)
  (fun index side => ((slopes.get root).values.get index).get side)
  (fun index side => (slopes.get root).floors index side)
  (slopes.get root).sourceFloor_original (slopes.get root).targetFloor_original
  (fun index => ((slopes.get root).radius_original index).symm.le)
  (fun index side => (programs.get root index) side) (common.get root)
  (banks.get root).heads (chordSources.get root).heads
  (fun index => ((banks.get root).heads_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 0).symm))
  (fun index => ((chordSources.get root).head_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 1).symm))
  (fun _ => raw.get root) (sourceRaw_original root) (fun _ => minima.get root)
  (fun _ => (realBounds.get root).value + (imaginaryBounds.get root).value)
  (fun index => (((physical.get root) index).finish - ((physical.get root) index).start) ^ 2 *
    (((realBounds.get root).value + (imaginaryBounds.get root).value) *
      ((realDerivativeBounds.get root).value + (imaginaryDerivativeBounds.get root).value)))
  (sourceViews root) (fun index => (programs_original root index 0).trans (sourceViews_program root index).symm)
  (fun index => (geometry.get root).preparations.get index) (geometry.get root).pivots
  (geometry.get root).pivots_source (geometry.get root).minima (coefficients.get root).ceilings
  (geometry.get root).minima_source (coefficients.get root).ceiling_original
  (coefficients.get root).expressions (coefficients.get root).expression_original
  (coefficients.get root).numeratorBounds (coefficients.get root).numerator_original
  (coefficients.get root).reciprocals (coefficients.get root).reciprocal_original
  (coefficients.get root).scaledNumerators (coefficients.get root).residuals
  (coefficients.get root).scaled_original (coefficients.get root).residual_original
  (coefficients.get root).blocks (coefficients.get root).block_original
  (fun index => (programs_original root index 1).trans ((chordSources.get root).program_original index))
  (fun _ => 1) (fun index => 1 + 2 * ((-(slopes.get root).radii index) ^ 2 +
    ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2))
  (fun index => 4 * ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2)
  (fun index => (slopes.get root).sources.get index) (common_original root)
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
  (pairedCurves root) (pairedIntervals root) (pairedPrepared root) (axes.get root)
  (fun index side => (partials.get root index) side) (partials_original root)
  (fun index side => (pivots.get root index) side) (fun index side => (transverses.get root index) side)
  (fun index side => (pivotDerivatives.get root index) side)
  (fun index side => (transverseDerivatives.get root index) side)
  (pivots_original root) (transverses_original root) (pivotDerivatives_original root)
  (transverseDerivatives_original root) (slopes.get root).radii (slopes.get root).factors
  (slopes.get root).factor_original (geometry.get root).cell
  (sourcePivot_original root) (sourceTransverse_original root)
  (geometry.get root).first (geometry.get root).last (geometry.get root).first_point (geometry.get root).last_point
  (domains root) (geometry.get root).curves_original (fun _ => rfl)
  (fun index side => ((slopes.get root).values.get index).get side)
  (fun index side => (slopes.get root).floors index side)
  (slopes.get root).sourceFloor_original (slopes.get root).targetFloor_original
  (fun index => ((slopes.get root).radius_original index).symm.le)
  (fun index side => (programs.get root index) side) (common.get root)
  (banks.get root).heads (chordSources.get root).heads
  (fun index => ((banks.get root).heads_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 0).symm))
  (fun index => ((chordSources.get root).head_original index).trans
    (congrArg RefinementProgram.output (programs_original root index 1).symm))
  (fun _ => raw.get root) (sourceRaw_original root) (fun _ => minima.get root)
  (fun _ => (realBounds.get root).value + (imaginaryBounds.get root).value)
  (fun index => (((physical.get root) index).finish - ((physical.get root) index).start) ^ 2 *
    (((realBounds.get root).value + (imaginaryBounds.get root).value) *
      ((realDerivativeBounds.get root).value + (imaginaryDerivativeBounds.get root).value)))
  (sourceViews root) (fun index => (programs_original root index 0).trans (sourceViews_program root index).symm)
  (fun index => (geometry.get root).preparations.get index) (geometry.get root).pivots
  (geometry.get root).pivots_source (geometry.get root).minima (coefficients.get root).ceilings
  (geometry.get root).minima_source (coefficients.get root).ceiling_original
  (coefficients.get root).expressions (coefficients.get root).expression_original
  (coefficients.get root).numeratorBounds (coefficients.get root).numerator_original
  (coefficients.get root).reciprocals (coefficients.get root).reciprocal_original
  (coefficients.get root).scaledNumerators (coefficients.get root).residuals
  (coefficients.get root).scaled_original (coefficients.get root).residual_original
  (coefficients.get root).blocks (coefficients.get root).block_original
  (fun index => (programs_original root index 1).trans ((chordSources.get root).program_original index))
  (fun _ => 1) (fun index => 1 + 2 * ((-(slopes.get root).radii index) ^ 2 +
    ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2))
  (fun index => 4 * ((slopes.get root).radii index - -(slopes.get root).radii index) ^ 2)
  (fun index => (slopes.get root).sources.get index) (common_original root)
  (positions.get root) (sourceOutput.get root) (targetOutput.get root)
  ((sourceOutput_original root).trans (congrArg RefinementProgram.outputSum (sourceWord_original root).symm))
  ((targetOutput_original root).trans (congrArg RefinementProgram.outputSum (targetWord_original root).symm))
  (sourceGeometric.get root) (targetGeometric.get root)
  ((show sourceGeometric.get root = RefinementProgram.geometricSum (sourceWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (sourceWord_original root).symm))
  ((show targetGeometric.get root = RefinementProgram.geometricSum (targetWord.get root) from
    vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (targetWord_original root).symm))
/-- Retain every derived physical-leaf to chord whole comparison before operational observations consume it. -/
public def comparisons : DependentVector (fun root : Fin 4 => RefinementProgram.OutputSumComparison
    ((positions.get root).map (fun index => (programs.get root index) 0))
    ((positions.get root).map (fun index => (programs.get root index) 1))) := .ofFn comparison
/-- Both displayed outputs are the same original cached source and chord head folds. -/
public theorem comparisons_original : (comparisons.get root).first = sourceOutput.get root ∧
    (comparisons.get root).last = targetOutput.get root := by
  rewrite [show comparisons.get root = comparison root from DependentVector.ofFn_get _ root]
  exact comparison_original root
/-- The actual whole-fold adopter reuses the derived comparison and both saved original output objects. -/
@[expose] public def meanings : DependentVector (fun root : Fin 4 => Equivalence.NamedEquivalent
    (sourceOutput.get root).name (targetOutput.get root).name) := .ofFn fun root =>
  (comparisons.get root).onOutputs (sourceOutput.get root) (targetOutput.get root)
    (comparisons_original root).1 (comparisons_original root).2
end Slope

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
