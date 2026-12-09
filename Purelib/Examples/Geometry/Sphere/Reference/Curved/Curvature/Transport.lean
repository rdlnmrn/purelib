module

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.RationalFunctions.Curve.Product
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic
import Purelib.NumberTheory.SquareClass.Rational.Nonsquare
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.Sign.Pair.Cut
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Polynomial.Dense.Gaussian.Derivative

import Purelib.Integration.Program.Comparison
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Dense.Derivative
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Geometry.Surfaces.Atlas

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
import Purelib.Examples.Geometry.Sphere.Reference.Seams.Jets
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Boundary

/-!
# Reference Curved Curvature Transport on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The two original curved-germ banks have the same full reading through independently retained positive common maps.

The actual saved transition Jacobian and metric isometry map the original
curved endpoint rays. The supplied target bank is adopted through its whole
original factory equation, and neither corner bank is constructed again.
No angle, charge or map-commutation equality is an input.
-/
public theorem mapped_common_lifted (metrics : Metrics) (maps : Maps) (changes : Isometries metrics maps)
    (original : Germs metrics) (saved : MappedGerms metrics maps)
    (savedOriginal : saved = mappedGerms metrics maps changes original) (quarter : Quadrant) (selected : Fin 2)
    {parameter : Rational} (parameterPositive : 0 < parameter)
    (sourceMap : Pair.ParameterMap Rational
      (metrics.get (vertexQuarter quarter selected)).form.determinant parameter)
    (targetMap : Pair.ParameterMap Rational
      (metrics.get (imageQuarter (vertexQuarter quarter selected))).form.determinant parameter)
    (sourceFactorPositive : 0 < sourceMap.factor) (targetFactorPositive : 0 < targetMap.factor) :
    Lifted.transport targetMap targetFactorPositive parameterPositive
        (((saved.get quarter).get selected).lifted
          (metrics.get (imageQuarter (vertexQuarter quarter selected))).positive) =
      Lifted.transport sourceMap sourceFactorPositive parameterPositive
        (((original.get quarter).get selected).lifted (metrics.get (vertexQuarter quarter selected)).positive) := by
  let vertex := vertexQuarter quarter selected
  let data := maps.get vertex
  let source := Sector.ofCorner ((original.get quarter).get selected)
  let target := Sector.ofCorner ((saved.get quarter).get selected)
  have fields := mappedGerms_fields metrics maps changes original quarter selected
  have left := (congrArg (fun bank : MappedGerms metrics maps => ((bank.get quarter).get selected).left)
    savedOriginal).trans fields.1
  have right := (congrArg (fun bank : MappedGerms metrics maps => ((bank.get quarter).get selected).right)
    savedOriginal).trans fields.2.1
  have actualLeft : target.corner.left = transform data.invertible.matrix source.corner.left := left
  have actualRight : target.corner.right = transform data.invertible.matrix source.corner.right := right
  let relation : Sector.Isometry source target := Sector.Isometry.ofRays data.invertible (changes.get vertex)
    1 1 (by decide) (by decide)
    (actualLeft.trans (by apply Point.ext <;> dsimp only <;> ring1))
    (actualRight.trans (by apply Point.ext <;> dsimp only <;> ring1))
  exact relation.lifted_common (metrics.get vertex).positive (metrics.get (imageQuarter vertex)).positive
    parameterPositive sourceMap targetMap sourceFactorPositive targetFactorPositive

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (scale transform)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (Composition)

/-- The initial meridian preparation adopts its complete original radial Differential once. -/
@[expose] public def meridianPrepared : Prepared (boundaries.curve 0 0) 0 1 :=
  Prepared.ofDifferential (Corners.radials.get 0).1 0 1

/-- The retained meridian preparation keeps its original derivative bank exactly. -/
private theorem meridianPrepared_differential : meridianPrepared.differential = (Corners.radials.get 0).1 :=
  Prepared.ofDifferential_differential _ _ _

/-- The same original arc preparation supplies its genuinely missing transition composition once. -/
private def arcImage : Composition (preparations.get 0) Transition.map :=
  Composition.prepare (preparations.get 0) Transition.map

/-- The same newly cleared meridian supplies its genuinely missing transition composition once. -/
@[expose] public def meridianImage : Composition meridianPrepared Transition.map :=
  Composition.prepare meridianPrepared Transition.map

/-- The source-coordinate first bank belongs to the same retained arc composition. -/
private def arcSourceFirst : Gates.Partials arcImage.coordinates.val :=
  ⟨RationalMap.FirstDerivatives.ofMap arcImage.coordinates.val,
    RationalMap.FirstDerivatives.ofMap_equations arcImage.coordinates.val⟩

/-- The target-coordinate first bank belongs to the same retained arc composition. -/
private def arcTargetFirst : Gates.Partials arcImage.actual.1 :=
  ⟨RationalMap.FirstDerivatives.ofMap arcImage.actual.1,
    RationalMap.FirstDerivatives.ofMap_equations arcImage.actual.1⟩

/-- The source-coordinate first bank belongs to the same retained meridian composition. -/
public def meridianSourceFirst : Gates.Partials meridianImage.coordinates.val :=
  ⟨RationalMap.FirstDerivatives.ofMap meridianImage.coordinates.val,
    RationalMap.FirstDerivatives.ofMap_equations meridianImage.coordinates.val⟩

/-- The target-coordinate first bank belongs to the same retained meridian composition. -/
public def meridianTargetFirst : Gates.Partials meridianImage.actual.1 :=
  ⟨RationalMap.FirstDerivatives.ofMap meridianImage.actual.1,
    RationalMap.FirstDerivatives.ofMap_equations meridianImage.actual.1⟩

/-- The entire newly missing cache chain keeps the old source preparation and radial derivative operands. -/
private theorem composedGerms_factories :
    meridianPrepared = Prepared.ofDifferential (Corners.radials.get 0).1 0 1 ∧
      arcImage = Composition.prepare (preparations.get 0) Transition.map ∧
      meridianImage = Composition.prepare meridianPrepared Transition.map ∧
      arcSourceFirst = ⟨RationalMap.FirstDerivatives.ofMap arcImage.coordinates.val,
        RationalMap.FirstDerivatives.ofMap_equations arcImage.coordinates.val⟩ ∧
      arcTargetFirst = ⟨RationalMap.FirstDerivatives.ofMap arcImage.actual.1,
        RationalMap.FirstDerivatives.ofMap_equations arcImage.actual.1⟩ ∧
      meridianSourceFirst = ⟨RationalMap.FirstDerivatives.ofMap meridianImage.coordinates.val,
        RationalMap.FirstDerivatives.ofMap_equations meridianImage.coordinates.val⟩ ∧
      meridianTargetFirst = ⟨RationalMap.FirstDerivatives.ofMap meridianImage.actual.1,
        RationalMap.FirstDerivatives.ofMap_equations meridianImage.actual.1⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both actual source endpoints meet the same original admitted equatorial axis. -/
private theorem composedGerms_points :
    (preparations.get 0).chartPoint 0 = (Sector.ofCorner ((sourceGerms.get 0).get 0)).base ∧
      meridianPrepared.chartPoint 1 = (Sector.ofCorner ((sourceGerms.get 0).get 0)).base := by
  constructor
  · exact (boundaries.arc_endpoints 0).1
  · change boundaries.point 0 0 1 = _
    exact (boundaries.radial_out_point 0 1).trans (Point.Vector.scale_one _)

/-- The original sector rays read the actual outgoing arc and negative incoming meridian jets. -/
private theorem composedGerms_source :
    ((sourceGerms.get 0).get 0).left = scale 1 ((preparations.get 0).chartTangent 0) ∧
      ((sourceGerms.get 0).get 0).right = scale (-1) (meridianPrepared.chartTangent 1) := by
  constructor
  · rewrite [Point.Vector.scale_one]
    exact (source_endpoint_rays 0).1
  · apply (source_endpoint_rays 0).2.1.trans
    change (⟨(-((Corners.radials.get 0).1.tangent 1)).re,
      (-((Corners.radials.get 0).1.tangent 1)).im⟩ : Point Rational) = _
    dsimp only [Prepared.chartTangent]
    rewrite [meridianPrepared_differential, Basic.neg_re, Basic.neg_im]
    apply Point.ext <;> change -_ = (-1 : Rational) * _ <;> ring1

/-- The source and target cached germs retain the exact nonlinear image and two actual composed endpoint jets.

Only the equatorial endpoints are admitted to the transition domain. The
meridian's other pole is not assumed to lie in that overlap; its retained
composition and denominator evidence remain separate.
-/
private theorem composedGerms_target :
    ((targetGerms.get 0).get 0).left = scale 1
        (⟨(arcImage.differential.tangent 0).re, (arcImage.differential.tangent 0).im⟩ : Point Rational) ∧
      ((targetGerms.get 0).get 0).right = scale (-1)
        (⟨(meridianImage.differential.tangent 1).re,
          (meridianImage.differential.tangent 1).im⟩ : Point Rational) := by
  have first := arcImage.tangent_at Transition.expressions (mapData.get 0)
    arcSourceFirst.val arcSourceFirst.property arcTargetFirst.val arcTargetFirst.property
    0 (boundaries.defined 0 1 0) composedGerms_points.1
  have last := meridianImage.tangent_at Transition.expressions (mapData.get 0)
    meridianSourceFirst.val meridianSourceFirst.property meridianTargetFirst.val meridianTargetFirst.property
    1 (boundaries.defined 0 0 1) composedGerms_points.2
  have saved := mappedGerms_fields metricData mapData changes sourceGerms 0 0
  constructor
  · rewrite [Point.Vector.scale_one]
    apply saved.1.trans
    exact (congrArg (transform (mapData.get 0).jacobian) composedGerms_source.1).trans
      ((congrArg (transform (mapData.get 0).jacobian) (Point.Vector.scale_one _)).trans first.symm)
  · apply saved.2.1.trans
    exact (congrArg (transform (mapData.get 0).jacobian) composedGerms_source.2).trans
      ((Point.Vector.transform_scale _ _ _).trans (congrArg (scale (-1)) last.symm))

/-- The shared composition constructor adopts the original cached source and mapped metric germs.

The actual original vertex Jacobian and Gram isometry derive both ray
images. Positive relative factors are one while the incoming tangent speed
remains negative. No scan, winding, coverage or charge is presumed.
-/
private def composedGerms_isometry :
    Sector.Isometry (Sector.ofCorner ((sourceGerms.get 0).get 0))
      (Sector.ofCorner ((targetGerms.get 0).get 0)) :=
  Composition.sector_isometry (Sector.ofCorner ((sourceGerms.get 0).get 0))
    (Sector.ofCorner ((targetGerms.get 0).get 0)) Transition.expressions (mapData.get 0) (changes.get 0)
    arcImage meridianImage arcSourceFirst.val arcSourceFirst.property arcTargetFirst.val arcTargetFirst.property
    meridianSourceFirst.val meridianSourceFirst.property meridianTargetFirst.val meridianTargetFirst.property
    0 1 (boundaries.defined 0 1 0) (boundaries.defined 0 0 1) composedGerms_points.1 composedGerms_points.2
    1 1 1 (-1) (-1) 1 (by decide) (by decide)
    composedGerms_source.1 composedGerms_target.1 composedGerms_source.2 composedGerms_target.2
    (Fraction.one_mul _).symm (Fraction.one_mul _).symm rfl

/-- The complete sector-isometry factory consumes the saved compositions and original metric caches verbatim. -/
private theorem composedGerms_isometry_original : composedGerms_isometry =
  Composition.sector_isometry (Sector.ofCorner ((sourceGerms.get 0).get 0))
    (Sector.ofCorner ((targetGerms.get 0).get 0)) Transition.expressions (mapData.get 0) (changes.get 0)
    arcImage meridianImage arcSourceFirst.val arcSourceFirst.property arcTargetFirst.val arcTargetFirst.property
    meridianSourceFirst.val meridianSourceFirst.property meridianTargetFirst.val meridianTargetFirst.property
    0 1 (boundaries.defined 0 1 0) (boundaries.defined 0 0 1) composedGerms_points.1 composedGerms_points.2
    1 1 1 (-1) (-1) 1 (by decide) (by decide)
    composedGerms_source.1 composedGerms_target.1 composedGerms_source.2 composedGerms_target.2
    (Fraction.one_mul _).symm (Fraction.one_mul _).symm rfl := by rfl

/-- Both true target quotient domains are certified only at the actual shared equatorial endpoint. -/
private theorem composedGerms_target_domains :
    arcImage.target.curve.denominatorAt 0 ≠ 0 ∧ meridianImage.target.curve.denominatorAt 1 ≠ 0 := by
  have original := (Transition.admitted (Quadrant.axis 0) (axis_overlap 0)).1
  exact ⟨arcImage.defined 0 (boundaries.defined 0 1 0)
    (Eq.mpr (congrArg Transition.map.Defined composedGerms_points.1) original),
    meridianImage.defined 1 (boundaries.defined 0 0 1)
      (Eq.mpr (congrArg Transition.map.Defined composedGerms_points.2) original)⟩

/-- The actual sector correspondence retains the original vertex Jacobian, isometry and both unit factors. -/
private theorem composedGerms_isometry_fields :
    composedGerms_isometry.map = (mapData.get 0).invertible ∧
      HEq composedGerms_isometry.change (changes.get 0) ∧
      composedGerms_isometry.leftFactor = 1 ∧ composedGerms_isometry.rightFactor = 1 := by
  rewrite [composedGerms_isometry_original]
  rewrite (config := {transparency := .default}) [Composition.sector_isometry_original]
  exact ⟨rfl, HEq.rfl, rfl, rfl⟩

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.Geometry.Plane.Point.Vector (scale transform)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (Composition)
open Purelib.Topology.Surface.Triangulation

/-- The actual neighboring returning meridian adopts its original radial Differential once. -/
@[expose] public def returningPrepared : Prepared (boundaries.curve 3 2) 0 1 :=
  Prepared.ofDifferential (Corners.radials.get 3).2 0 1

/-- The neighbor's missing transition quotient retains that same radial preparation once. -/
@[expose] public def returningImage : Composition returningPrepared Transition.map :=
  Composition.prepare returningPrepared Transition.map

/-- The same actual returning target map retains its original first bank outside all jet readers. -/
private def returningFirst : Gates.Partials returningImage.actual.1 :=
  ⟨RationalMap.FirstDerivatives.ofMap returningImage.actual.1,
    RationalMap.FirstDerivatives.ofMap_equations returningImage.actual.1⟩

/-- The same returning source-coordinate map retains its actual first bank before any endpoint reader. -/
private def returningSourceFirst : Gates.Partials returningImage.coordinates.val :=
  ⟨RationalMap.FirstDerivatives.ofMap returningImage.coordinates.val,
    RationalMap.FirstDerivatives.ofMap_equations returningImage.coordinates.val⟩

/-- The actual side parameter reverses its original first coordinate and retains a zero second coordinate. -/
private def seamParameter : RationalMap :=
  ⟨RationalFunction.sub (RationalFunction.constant 1) (RationalFunction.coordinate 0), RationalFunction.constant 0⟩

/-- The same original side parameter retains its complete first bank once. -/
private def seamParameterFirst : Gates.Partials seamParameter :=
  ⟨RationalMap.FirstDerivatives.ofMap seamParameter,
    RationalMap.FirstDerivatives.ofMap_equations seamParameter⟩

/-- The parameter's own horizontal restriction is retained once before its original quotient Differential. -/
private def seamParameterCurve := RationalMap.Horizontal.ofMap seamParameter 0

/-- The missing parameter quotient Differential belongs to that exact retained restriction. -/
private def seamParameterDifferential := Differential.ofCurve seamParameterCurve.curve

/-- The parameterized returning image retains one actual original shared clearing. -/
private def seamClearing := Source.ofCoordinates (Point.environment seamParameter)

/-- Only the missing parameterized returning target map and its actual realization are constructed. -/
private def seamActual := MapRealization.ofMaps returningImage.actual.1 seamParameter seamClearing

/-- The same retained actual result map owns the parameterized quotient curve. -/
private def seamResult := RationalMap.Horizontal.ofMap seamActual.1 0

/-- The missing result Differential belongs to its same original quotient curve. -/
private def seamResultDifferential := Differential.ofCurve seamResult.curve

/-- The same retained result map owns its genuine first-partial bank. -/
private def seamResultFirst : Gates.Partials seamActual.1 :=
  ⟨RationalMap.FirstDerivatives.ofMap seamActual.1, RationalMap.FirstDerivatives.ofMap_equations seamActual.1⟩

/-- The actual affine side parameter is defined everywhere and reads its true reversed coordinate. -/
private theorem seamParameter_value (time : Rational) :
    seamParameter.Defined (⟨time, 0⟩ : Point Rational) ∧
      seamParameter.eval (⟨time, 0⟩ : Point Rational) = (⟨1 - time, 0⟩ : Point Rational) := by
  have first := RationalFunction.defined_sub (Point.environment (⟨time, 0⟩ : Point Rational))
    (RationalFunction.constant 1) (RationalFunction.coordinate 0)
    (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _)
  refine ⟨⟨first, RationalFunction.defined_constant _ _⟩, ?_⟩
  apply Point.ext
  · change (RationalFunction.sub _ _).eval _ = _
    rewrite [RationalFunction.eval_sub _ (RationalFunction.constant 1) (RationalFunction.coordinate 0)
      (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _), RationalFunction.eval_constant,
      RationalFunction.eval_coordinate, Point.environment_zero]
    rfl
  · exact RationalFunction.eval_constant _ _

/-- The independently retained parameter Differential reads its genuine constant negative speed. -/
private theorem seamParameter_jet (time : Rational) :
    seamParameterDifferential.tangent time = (⟨-1, 0⟩ : Canonical) := by
  have original := seamParameterCurve.tangent_of_partials seamParameterDifferential
    seamParameterFirst.val seamParameterFirst.property time (seamParameter_value time).1
  apply original.trans
  apply Canonical.ext
  · change ((seamParameterFirst.val.get 0).get 0).eval _ = -1
    rewrite [seamParameterFirst.property]
    change ((RationalFunction.sub (RationalFunction.constant 1)
      (RationalFunction.coordinate 0)).derivative 0).eval _ = _
    rewrite [RationalFunction.derivative_eval_sub 0 _ (RationalFunction.constant 1) (RationalFunction.coordinate 0)
      (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _), RationalFunction.derivative_eval_constant,
      RationalFunction.derivative_eval_coordinate]
    change (0 : Rational) - 1 = -1
    ring1
  · change ((seamParameterFirst.val.get 0).get 1).eval _ = 0
    rewrite [seamParameterFirst.property]
    exact RationalFunction.derivative_eval_constant _ _ _

/-- The two original source curves read the same native radial point with their actual reversed parameters. -/
public theorem meridian_seam_points (time : Rational) :
    meridianPrepared.chartPoint time = returningPrepared.chartPoint (1 - time) ∧
      meridianPrepared.chartPoint time = (⟨time, 0⟩ : Point Rational) := by
  change boundaries.point 0 0 time = boundaries.point 3 2 (1 - time) ∧ boundaries.point 0 0 time = _
  rewrite [boundaries.radial_out_point, boundaries.radial_in_point,
    (by decide : Quadrant.next 3 = 0)]
  constructor
  · apply Point.ext <;> change time * _ = (1 - (1 - time)) * _ <;> ring1
  · apply Point.ext
    · change time * (1 : Rational) = time
      ring1
    · change time * (0 : Rational) = 0
      ring1

/-- Both source positions keep their original closed-disk domains on the retained proper side interval. -/
public theorem meridian_seam_disk (time : Rational) (lower : (1 / 2 : Rational) ≤ time) (upper : time ≤ 1) :
    InDisk (meridianPrepared.chartPoint time) ∧ InDisk (returningPrepared.chartPoint (1 - time)) := by
  have nonnegative : 0 ≤ time := (by decide : (0 : Rational) ≤ 1 / 2).trans lower
  have original := (boundaries.radial_out_contains 0 time nonnegative upper).1
  change InDisk (meridianPrepared.chartPoint time) at original
  exact ⟨original, Eq.mp (congrArg InDisk (meridian_seam_points time).1) original⟩

/-- The same radial interval has genuine nonzero source coordinates and lies in the opposite nonpole extension. -/
public theorem meridian_seam_region (time : Rational) (lower : (1 / 2 : Rational) ≤ time) :
    (Stereographic.position (meridianPrepared.chartPoint time)).quadrance = 1 ∧
      (Stereographic.position (meridianPrepared.chartPoint time)).s ≠ -1 := by
  have positive : 0 < time := (by decide : (0 : Rational) < 1 / 2).trans_le lower
  have nonzero : meridianPrepared.chartPoint time ≠ (⟨0, 0⟩ : Point Rational) := by
    intro zero
    have reading := congrArg Point.x ((meridian_seam_points time).2.symm.trans zero)
    exact positive.ne' reading
  have overlap := Transition.overlap_of_ne_zero _ nonzero
  have target := Opposite.chart_nonpole.image_mem (Transition.map.eval (meridianPrepared.chartPoint time)) True.intro
  exact Eq.mp (congrArg (fun ambient => ambient.quadrance = 1 ∧ ambient.s ≠ -1)
    (Transition.position_agreement _ overlap)) target

/-- The actual two-composition seam derives both signed endpoint jets in the common opposite chart. -/
private theorem meridian_seam_jet : meridianImage.differential.tangent 1 =
    returningImage.differential.tangent 0 * (⟨-1, 0⟩ : Canonical) := by
  have actual := Composition.tangent_eq_of_charts meridianImage returningImage seamActual.2
    seamParameterCurve seamResult seamParameterDifferential seamResultDifferential
    returningFirst.val returningFirst.property seamParameterFirst.val seamParameterFirst.property
    seamResultFirst.val seamResultFirst.property chart_transition_nonpole chart_transition_nonpole
    (fun time => 1 - time) (1 / 2) 1 (by decide)
    (fun time _ _ => seamParameter_value time)
    (fun time _ _ => ⟨boundaries.defined 0 0 time, boundaries.defined 3 2 (1 - time), True.intro, True.intro⟩)
    (fun time _ _ => congrArg Stereographic.position (meridian_seam_points time).1)
    (fun time lower _ => meridian_seam_region time lower)
    1 (by decide) (Fraction.Order.Basic.le_refl _) (-1) (seamParameter_jet 1)
  have zero : (1 : Rational) - 1 = 0 := by decide
  rewrite [zero] at actual
  exact actual

/-- The actual neighboring cached mapped corner reads its same outgoing returning-meridian Differential. -/
private theorem meridian_seam_outgoing : ((targetGerms.get 3).get 1).left =
    (⟨(returningImage.differential.tangent 0).re, (returningImage.differential.tangent 0).im⟩ : Point Rational) := by
  have point : returningPrepared.chartPoint 0 = Quadrant.axis 0 := by
    change boundaries.point 3 2 0 = _
    apply (boundaries.radial_in_point 3 0).trans
    exact Point.Vector.scale_one _
  have chain := returningImage.tangent_at Transition.expressions (mapData.get 0)
    returningSourceFirst.val returningSourceFirst.property
    returningFirst.val returningFirst.property 0 (boundaries.defined 3 2 0) point
  have source := (source_endpoint_rays 3).2.2.1
  have saved := (mappedGerms_fields metricData mapData changes sourceGerms 3 1).1
  apply saved.trans
  exact (congrArg (transform (mapData.get 0).jacobian) source).trans chain.symm

/-- The original predecessor ray follows from physical side agreement and the true negative parameter speed. -/
private theorem meridian_seam_predecessor :
    0 < (1 : Rational) ∧ ((targetGerms.get 3).get 1).left = scale 1 ((targetGerms.get 0).get 0).right := by
  have actual := Composition.predecessor_ray_of_charts meridianImage returningImage seamActual.2
    seamParameterCurve seamResult seamParameterDifferential seamResultDifferential
    returningFirst.val returningFirst.property seamParameterFirst.val seamParameterFirst.property
    seamResultFirst.val seamResultFirst.property chart_transition_nonpole chart_transition_nonpole
    (fun time => 1 - time) (1 / 2) 1 (by decide)
    (fun time _ _ => seamParameter_value time)
    (fun time _ _ => ⟨boundaries.defined 0 0 time, boundaries.defined 3 2 (1 - time), True.intro, True.intro⟩)
    (fun time _ _ => congrArg Stereographic.position (meridian_seam_points time).1)
    (fun time lower _ => meridian_seam_region time lower)
    1 (by decide) (Fraction.Order.Basic.le_refl _) (-1) (seamParameter_jet 1)
    (Sector.ofCorner ((targetGerms.get 0).get 0)) (Sector.ofCorner ((targetGerms.get 3).get 1))
    composedGerms_target.2 meridian_seam_outgoing (by decide)
  have factor : (-(-1 : Rational))⁻¹ = 1 := by decide
  rewrite [factor] at actual
  exact actual

/-- The same saved inverse Jacobian transports that physical ray meeting back to the original primary germ owners. -/
private theorem meridian_seam_source_predecessor :
    ((sourceGerms.get 3).get 1).left = ((sourceGerms.get 0).get 0).right := by
  have actual := meridian_seam_predecessor.2
  rewrite [Point.Vector.scale_one] at actual
  have after : ((targetGerms.get 3).get 1).left =
      transform (mapData.get 0).jacobian ((sourceGerms.get 3).get 1).left :=
    (mappedGerms_fields metricData mapData changes sourceGerms 3 1).1
  have before : ((targetGerms.get 0).get 0).right =
      transform (mapData.get 0).jacobian ((sourceGerms.get 0).get 0).right :=
    (mappedGerms_fields metricData mapData changes sourceGerms 0 0).2.1
  have original := congrArg (transform (mapData.get 0).inverse) (after.symm.trans (actual.trans before))
  have cancel (vector : Point Rational) :
      transform (mapData.get 0).inverse (transform (mapData.get 0).jacobian vector) = vector := by
    exact (Point.Vector.transform_mul _ _ vector).symm.trans
      ((congrArg (fun matrix => transform matrix vector) (mapData.get 0).inverse_mul).trans
        (Point.Vector.transform_identity vector))
  exact (cancel _).symm.trans (original.trans (cancel _))

/-- The genuine geometric meeting belongs to the actual original positive predecessor occurrences. -/
private theorem meridian_seam_occurrences :
    Purelib.Topology.Surface.Triangulation.Incidence.predecessor Octahedron.surface.incidence
        ⟨Cells.primaryFace 0, 1⟩ = some ⟨Cells.primaryFace 3, 2⟩ ∧
      Stars.initial ⟨Cells.primaryFace 3, 2⟩ = Stars.terminal ⟨Cells.primaryFace 0, 1⟩ :=
  ⟨by decide, meridian_seam_source_predecessor⟩

/-- Every new seam cache retains its exact supplied old Differential or original missing-cache constructor. -/
private theorem meridian_seam_factories :
    returningPrepared = Prepared.ofDifferential (Corners.radials.get 3).2 0 1 ∧
      returningImage = Composition.prepare returningPrepared Transition.map ∧
      returningFirst = ⟨RationalMap.FirstDerivatives.ofMap returningImage.actual.1,
        RationalMap.FirstDerivatives.ofMap_equations returningImage.actual.1⟩ ∧
      returningSourceFirst = ⟨RationalMap.FirstDerivatives.ofMap returningImage.coordinates.val,
        RationalMap.FirstDerivatives.ofMap_equations returningImage.coordinates.val⟩ ∧
      seamParameter = ⟨RationalFunction.sub (RationalFunction.constant 1) (RationalFunction.coordinate 0),
        RationalFunction.constant 0⟩ ∧
      seamParameterFirst = ⟨RationalMap.FirstDerivatives.ofMap seamParameter,
        RationalMap.FirstDerivatives.ofMap_equations seamParameter⟩ ∧
      seamParameterCurve = RationalMap.Horizontal.ofMap seamParameter 0 ∧
      seamParameterDifferential = Differential.ofCurve seamParameterCurve.curve ∧
      seamClearing = Source.ofCoordinates (Point.environment seamParameter) ∧
      seamActual = MapRealization.ofMaps returningImage.actual.1 seamParameter seamClearing ∧
      seamResult = RationalMap.Horizontal.ofMap seamActual.1 0 ∧
      seamResultDifferential = Differential.ofCurve seamResult.curve ∧
      seamResultFirst = ⟨RationalMap.FirstDerivatives.ofMap seamActual.1,
        RationalMap.FirstDerivatives.ofMap_equations seamActual.1⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The actual retained chart-image curve reads the original pulled physical connection coefficient. -/
private theorem image_composition_coefficient (time : Rational) :
    RationalForm.coefficient scaled.forms Equator.arcImage.target.curve Equator.arcImage.differential time =
      coefficient 0 time :=
  RationalMap.pullbackForm_compositionCoefficient Equator.arcImage Transition.expressions
    Equator.arcSourceFirst.val Equator.arcSourceFirst.property
    Equator.arcTargetFirst.val Equator.arcTargetFirst.property
    scaled.forms (composed Transition.map scaled.forms) (composed_original Transition.map scaled.forms)
    time (curve_defined 0 time) (chart_domain 0 time) (forms_defined 0 time)

/-- The same original kernel programme admits the independently retained chart-composition Differential. -/
private theorem image_composition_admitted : Circle.Source.program.Admits (fun time =>
    RationalForm.coefficient scaled.forms Equator.arcImage.target.curve Equator.arcImage.differential time) :=
  (admitted 0).congr (fun time _ _ => (image_composition_coefficient time).symm)

/-- The original guarded nonlinear target map receives only its genuinely missing horizontal quotient view. -/
private def guardedTargetHorizontal := RationalMap.Horizontal.ofMap (targetMaps 0) 0

/-- The same original guarded quotient view receives its own missing formal Differential once. -/
private def guardedTargetDifferential := Differential.ofCurve guardedTargetHorizontal.curve

/-- The complete auxiliary curve factory retains the original target map and its same new horizontal owner. -/
private theorem guardedTarget_factories :
    guardedTargetHorizontal = RationalMap.Horizontal.ofMap (targetMaps 0) 0 ∧
      guardedTargetDifferential = Differential.ofCurve guardedTargetHorizontal.curve := ⟨rfl, rfl⟩

/-- The retained guarded target point reads the same original native preparation at its true nonlinear time. -/
private theorem guardedTarget_point (time : Rational) (lower : 0 ≤ time) :
    guardedTargetHorizontal.curve.point time =
      (boundaries.curve (Quadrant.reflected 0) 1).point (Circle.reverseQuarter time) := by
  have actual := MapRealization.ofCaches _ _ parameterSource (targetMaps 0)
    (target_realization 0 0) (target_realization 0 1)
  have domain : (curveMaps (Quadrant.reflected 0)).Defined
      (CommonTime.parameterMap.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [CommonTime.parameter_value, curve_original]
    exact (preparations.get _).rationalMap_defined 0 _ (curve_defined _ _)
  have reading := guardedTargetHorizontal.point time (target_defined 0 time lower)
  have original := actual.eval _ (CommonTime.parameter_defined time lower) domain
  rewrite [CommonTime.parameter_value, curve_original] at original
  rewrite [(preparations.get _).rationalMap_eval 0 _ (curve_defined _ _)] at original
  rewrite [original] at reading
  exact reading

/-- The original parameter first bank retains its actual zero transverse jet. -/
private theorem parameter_transverse (time : Rational) :
    ((parameterPartials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 := by
  have original : (parameterPartials.get 0).get 1 = CommonTime.parameterMap.y.derivative 0 :=
    RationalMap.FirstDerivatives.ofMap_equations _ _ _
  rewrite [original]
  exact RationalFunction.derivative_eval_constant _ _ _

/-- The retained guarded target Differential has the signed first jet of the original native target preparation.

The old parameter, target map, clearing and all first banks stay original.
The true rational composition derives its jet; the auxiliary quotient does
not replace the native preparation or its independently saved Differential.
-/
private theorem guardedTarget_tangent (time : Rational) (lower : 0 ≤ time) :
    guardedTargetDifferential.tangent time =
      (preparations.get (Quadrant.reflected 0)).differential.tangent (Circle.reverseQuarter time) *
        (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) := by
  have actual := MapRealization.ofCaches _ _ parameterSource (targetMaps 0)
    (target_realization 0 0) (target_realization 0 1)
  have domain : (curveMaps (Quadrant.reflected 0)).Defined
      (CommonTime.parameterMap.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [CommonTime.parameter_value, curve_original]
    exact (preparations.get _).rationalMap_defined 0 _ (curve_defined _ _)
  have chain (component : Fin 2) := actual.first_compose_of_partials
    (curvePartials (Quadrant.reflected 0)) (curve_partial_equations _)
    parameterPartials (RationalMap.FirstDerivatives.ofMap_equations _)
    (targetPartials 0) (target_partial_equations 0) (⟨time, 0⟩ : Point Rational)
    (CommonTime.parameter_defined time lower) domain 0 component
  have native := (preparations.get (Quadrant.reflected 0)).rationalMap_first_of_partials 0
    (curvePartials (Quadrant.reflected 0)) (arc_first_equations _) 0
    (⟨Circle.reverseQuarter time, 0⟩ : Point Rational) (curve_defined _ _)
  have horizontal := guardedTargetHorizontal.tangent_of_partials guardedTargetDifferential
    (targetPartials 0) (target_partial_equations 0) time (target_defined 0 time lower)
  rewrite [horizontal]
  apply Canonical.ext
  · have first := chain 0
    rewrite [CommonTime.parameter_value, parameter_jet, parameter_transverse] at first
    have original := congrArg Point.x native
    change (((curvePartials (Quadrant.reflected 0)).get 0).get 0).eval
      (Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)) =
        ((preparations.get (Quadrant.reflected 0)).differential.tangent (Circle.reverseQuarter time)).re at original
    rewrite [original] at first
    exact first.trans (by rewrite [Basic.mul_re]; dsimp only; ring1)
  · have last := chain 1
    rewrite [CommonTime.parameter_value, parameter_jet, parameter_transverse] at last
    have original := congrArg Point.y native
    change (((curvePartials (Quadrant.reflected 0)).get 0).get 1).eval
      (Point.environment (⟨Circle.reverseQuarter time, 0⟩ : Point Rational)) =
        ((preparations.get (Quadrant.reflected 0)).differential.tangent (Circle.reverseQuarter time)).im at original
    rewrite [original] at last
    exact last.trans (by rewrite [Basic.mul_im]; dsimp only; ring1)

/-- The auxiliary guarded curve coefficient keeps the original target form, preparation and true signed speed. -/
private theorem guardedTarget_coefficient (time : Rational) (lower : 0 ≤ time) :
    RationalForm.coefficient scaled.forms guardedTargetHorizontal.curve guardedTargetDifferential time =
      RationalForm.coefficient scaled.forms (boundaries.curve (Quadrant.reflected 0) 1)
        (preparations.get (Quadrant.reflected 0)).differential (Circle.reverseQuarter time) *
          (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) :=
  RationalForm.coefficient_of_point_scaled_tangent scaled.forms
    (preparations.get (Quadrant.reflected 0)).differential guardedTargetDifferential
    (Circle.reverseQuarter time) time (-2 / (1 + time) ^ 2)
    (guardedTarget_point time lower) (guardedTarget_tangent time lower)

/-- The unchanged original signed target programme also admits its original guarded quotient view. -/
private theorem guardedTarget_admitted : Circle.Source.program.Admits (fun time =>
    RationalForm.coefficient scaled.forms guardedTargetHorizontal.curve guardedTargetDifferential time) :=
  (target_admitted 0).congr (fun time lower _ => (guardedTarget_coefficient time lower).symm)

/-- Both actual composition curves read the same original target coefficient through the true rational parameter. -/
private theorem compositions_coefficient (time : Rational) (lower : 0 ≤ time) :
    RationalForm.coefficient scaled.forms Equator.arcImage.target.curve Equator.arcImage.differential time =
      RationalForm.coefficient scaled.forms guardedTargetHorizontal.curve guardedTargetDifferential time := by
  have original := target_coefficient 0 time lower
  rewrite [face_original, Cells.quadrant_opposite, Reference.Reversal.tangent time lower] at original
  exact (image_composition_coefficient time).trans (original.trans (guardedTarget_coefficient time lower).symm)

/-- The genuine nominal and constructed metric chains derive the same old nonzero gauge-source addition. -/
private theorem composition_source_addition (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    PhysicalSources.faceCoefficient (Cells.primaryFace 0) time =
      RationalForm.coefficient scaled.forms Equator.arcImage.target.curve Equator.arcImage.differential time +
        Windows.coefficient 0 time :=
  (addition 0 time lower upper).trans
    (congrArg (fun target => target + Windows.coefficient 0 time) (image_composition_coefficient time).symm)

/-- The same original whole gauge programme admits the actual frame-form contraction on the original arc. -/
private theorem composition_gauge_admitted : (QuotientTrace.Sources.banks.get 0).whole.program.Admits (fun time =>
    (⟨RationalForm.value change.forms ((preparations.get 0).chartPoint time)
      ((preparations.get 0).chartTangent time), 0⟩ : Canonical)) :=
  (QuotientTrace.Sources.whole_admitted 0).congr
    (fun time lower upper => (Nominal.gauge_value 0 time lower upper).symm)

/-- The actual correction is nonconstant and nonzero on this same varying equator arc. -/
private theorem composition_gauge_values : Windows.coefficient 0 0 = (⟨-4, 0⟩ : Canonical) ∧
    Windows.coefficient 0 1 = (⟨-2, 0⟩ : Canonical) := by
  constructor
  · have actual := residual 0 0 (by decide) (by decide)
    rewrite [PhysicalSources.faceCoefficient_original, Faces.arc_value,
      kernel 0 0 (by decide), Circle.kernel_eval] at actual
    apply actual.symm.trans
    decide
  · have actual := residual 0 1 (by decide) (Fraction.Order.Basic.le_refl _)
    rewrite [PhysicalSources.faceCoefficient_original, Faces.arc_value,
      kernel 0 1 (by decide), Circle.kernel_eval] at actual
    apply actual.symm.trans
    decide

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Plane.Metric.Connection.Conformal
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The retained original first cap source arc has its genuine original unit-base circle coefficient owner. -/
public theorem capTransport_circle_original : ((SideSources.capCurves 0).get 1) = Circle.circle 1 := by
  change boundaries.curve (Cells.quadrant (Cells.primaryFace 0)) 1 = Circle.circle 1
  rewrite [Cells.quadrant_primary, boundaries.arc_curve]
  have base : Sector.base 0 = (1 : Canonical) := by apply Canonical.ext <;> decide
  exact congrArg Circle.circle base

/-- Adopt the original first cap's same source differential as the retained circle-derivative view. -/
@[expose] public def capTransportCircleDifferential : (Circle.circle 1).Differential :=
  ((SideSources.capDifferentials 0).get 1).cast capTransport_circle_original

/-- The circle view is exactly the supplied old derivative cache under its genuine original coefficient equation. -/
private theorem capTransportCircleDifferential_original : capTransportCircleDifferential =
    ((SideSources.capDifferentials 0).get 1).cast capTransport_circle_original := by rfl

/-- The same original cap source and physical factor caches give the actual all-time physical W jet.

The two source map partials are read from the same original prepared
quotient differential. Neither a horizontal replacement source nor an
additional derivative/preparation bank is constructed.
-/
private theorem capStep_tangent (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : step.2.differential.tangent time =
      (⟨-(Square.variation capLengthScale (step.1.val.chartPoint time) (step.1.val.chartTangent time)) /
        (capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
          capLengthScale.eval (Point.environment (step.1.val.chartPoint time))), 0⟩ : Canonical) *
        (Step.rotation (capFrozen side) 0).point time +
      (⟨1 / capLengthScale.eval (Point.environment (step.1.val.chartPoint time)), 0⟩ : Canonical) *
        ((⟨0, -capFrozen side / ((-capFrozen side * (time - 0) / 2) ^ 2 + 1)⟩ : Canonical) *
          (Step.rotation (capFrozen side) 0).point time) := by
  have first := step.1.val.rationalMap_partial_x 0 0 (⟨time, 0⟩ : Point Rational)
    (cap_source_defined quarter side time)
  have second := step.1.val.rationalMap_partial_y 0 0 (⟨time, 0⟩ : Point Rational)
    (cap_source_defined quarter side time)
  simp only [-eq_self, -iff_self, ite_eq_left rfl, Point.environment_zero] at first second
  have actual := step.2.tangent_of_jet capTransportCircleDifferential time (step.1.val.chartTangent time)
    first second (capStep_map_defined quarter side step time)
    (capLengthScale_defined _) (capLengthScale_positive _).ne'
  rewrite [capStep_map_point quarter side step time, Fraction.Field.one_mul] at actual
  exact actual

/-- The actual saved first arc uses its original W quotient jet and retained source owner. -/
private theorem firstCapTransport_arc_jet (time : Rational) :
    firstCapTransport.arc.2.differential.tangent time =
      (⟨-(Square.variation capLengthScale (firstCapTransport.arc.1.val.chartPoint time)
          (firstCapTransport.arc.1.val.chartTangent time)) /
        (capLengthScale.eval (Point.environment (firstCapTransport.arc.1.val.chartPoint time)) *
          capLengthScale.eval (Point.environment (firstCapTransport.arc.1.val.chartPoint time))), 0⟩ : Canonical) *
        (Step.rotation (capFrozen 1) 0).point time +
      (⟨1 / capLengthScale.eval (Point.environment (firstCapTransport.arc.1.val.chartPoint time)), 0⟩ : Canonical) *
        ((⟨0, -capFrozen 1 / ((-capFrozen 1 * (time - 0) / 2) ^ 2 + 1)⟩ : Canonical) *
          (Step.rotation (capFrozen 1) 0).point time) :=
  capStep_tangent 0 1 firstCapTransport.arc time

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original sphere length factor has its true first partial at the same physical point. -/
public theorem capLengthScale_derivative (point : Point Rational) (direction : Fin 2) :
    (capLengthScale.derivative direction).eval (Point.environment point) =
      -4 * Point.environment point direction * (denominator.eval (Point.environment point))⁻¹ *
        (denominator.eval (Point.environment point))⁻¹ := by
  change ((RationalFunction.div (RationalFunction.constant 2) denominator).derivative direction).eval _ = _
  rewrite [RationalFunction.derivative_eval_div _ _ _ _ (RationalFunction.defined_constant _ _)
    (denominator_defined point) (denominator_positive point).ne',
    RationalFunction.derivative_eval_constant, RationalFunction.eval_constant, denominator_derivative]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- The same genuine length partial equals the retained conformal connection slope times its positive factor. -/
private theorem capLengthScale_slope (point : Point Rational) (direction : Fin 2) :
    (capLengthScale.derivative direction).eval (Point.environment point) =
      capLengthScale.eval (Point.environment point) * Conformal.slope density point direction := by
  rewrite [capLengthScale_derivative, capLengthScale_eval, connection_slope]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The retained original factor's true directional jet is the original connection dilation times that factor. -/
public theorem capLengthScale_variation (point velocity : Point Rational) :
    Conformal.Square.variation capLengthScale point velocity =
      capLengthScale.eval (Point.environment point) *
        (velocity.x * Conformal.slope density point 0 + velocity.y * Conformal.slope density point 1) := by
  dsimp only [Conformal.Square.variation]
  rewrite [capLengthScale_slope, capLengthScale_slope]
  ring1

/-- The existing metric-to-curvature values retain all original sphere connection operands at this same cap point. -/
public abbrev CapPointValues {quarter : Quadrant} {side : Fin 4} (step : CapStep quarter side)
    (time : Rational) :=
  Metric.Curvature.Values connectionExpressions (step.1.val.chartPoint time)
    (metric_admitted (step.1.val.chartPoint time))

/-- The original physical form reads the same retained connection's rotation on every true velocity. -/
public theorem cap_connection_value (point velocity : Point Rational)
    (numeric : Metric.Curvature.Values connectionExpressions point (metric_admitted point)) :
    RationalForm.value scaled.forms point velocity = (numeric.connection.along velocity).c := by
  have actual := scaled.forms_value (differential := numeric.differential) velocity
  have first : numeric.data.form.matrix.a = density.eval (Point.environment point) := by
    rewrite [numeric.data.form_eq]
    rfl
  rewrite [first, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.mul_inv_cancel _ (density_positive point).ne', Fraction.Field.one_mul] at actual
  exact actual

/-- The same retained sphere connection has its true dilation and physical-form rotation matrix. -/
public theorem cap_connection_along (point velocity : Point Rational)
    (numeric : Metric.Curvature.Values connectionExpressions point (metric_admitted point)) :
    numeric.connection.along velocity =
      let dilation := velocity.x * Conformal.slope density point 0 + velocity.y * Conformal.slope density point 1
      let rotation := RationalForm.value scaled.forms point velocity
      (⟨dilation, -rotation, rotation, dilation⟩ : Matrix Rational) := by
  rewrite [cap_connection_value point velocity numeric]
  rewrite [Metric.Connection.along, Conformal.coefficients numeric.connection 0,
    Conformal.coefficients numeric.connection 1]
  dsimp only [Metric.Connection.formMatrix, Matrix.add, Matrix.scalarScale]
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
    ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide)]
  apply Matrix.ext <;> ring1

/-- The original connection acts on the same saved source velocity and physical quotient first jet. -/
private def capStepDefect {quarter : Quadrant} {side : Fin 4} (step : CapStep quarter side)
    (time : Rational) (numeric : CapPointValues step time) : Point Rational :=
  numeric.connection.covariantDerivative (step.1.val.chartTangent time)
    ⟨(step.2.curve.point time).re, (step.2.curve.point time).im⟩
    ⟨(step.2.differential.tangent time).re, (step.2.differential.tangent time).im⟩

/-- The actual physical connection-minus-frozen generator keeps its original source form and signed time. -/
private def capStepDiscrepancy {quarter : Quadrant} {side : Fin 4} (step : CapStep quarter side)
    (time : Rational) : Rational :=
  RationalForm.value scaled.forms (step.1.val.chartPoint time) (step.1.val.chartTangent time) -
    capFrozen side / ((-capFrozen side * (time - 0) / 2) ^ 2 + 1)

/-- The two real product-rule terms cancel only against their same positive normalizer and dilation. -/
public theorem cap_normalized_scalar (factor dilation rotation rate : Rational) (position : Canonical)
    (nonzero : factor ≠ 0) :
    let value := (⟨1 / factor, 0⟩ : Canonical) * position
    let derivative := (⟨-(factor * dilation) / (factor * factor), 0⟩ : Canonical) * position +
      (⟨1 / factor, 0⟩ : Canonical) * ((⟨0, rate⟩ : Canonical) * position)
    (⟨factor * (derivative.re + dilation * value.re + (-rotation) * value.im),
      factor * (derivative.im + rotation * value.re + dilation * value.im)⟩ : Canonical) =
        (⟨0, rotation + rate⟩ : Canonical) * position := by
  have cancel := Fraction.Field.mul_inv_cancel factor nonzero
  dsimp only
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  · calc
      _ = dilation * position.re * (factor * factor⁻¹ - (factor * factor⁻¹) * (factor * factor⁻¹)) -
          (rotation + rate) * position.im * (factor * factor⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · calc
      _ = dilation * position.im * (factor * factor⁻¹ - (factor * factor⁻¹) * (factor * factor⁻¹)) +
          (rotation + rate) * position.re * (factor * factor⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1

/-- The same genuine source/W jets derive the all-time signed covariant residual in the original sphere connection.

The positive length factor is retained explicitly. Its true derivative
cancels the actual original connection dilation; the remaining term is
precisely the original physical form coefficient minus the frozen Cayley
generator, with the original rotation and source time unchanged.
-/
private theorem capStep_normalized_defect (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) (numeric : CapPointValues step time) :
    (⟨capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
        (capStepDefect step time numeric).x,
      capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) *
        (capStepDefect step time numeric).y⟩ : Canonical) =
      (⟨0, capStepDiscrepancy step time⟩ : Canonical) * (Step.rotation (capFrozen side) 0).point time := by
  have actual := cap_normalized_scalar
    (capLengthScale.eval (Point.environment (step.1.val.chartPoint time)))
    ((step.1.val.chartTangent time).x * Conformal.slope density (step.1.val.chartPoint time) 0 +
      (step.1.val.chartTangent time).y * Conformal.slope density (step.1.val.chartPoint time) 1)
    (RationalForm.value scaled.forms (step.1.val.chartPoint time) (step.1.val.chartTangent time))
    (-capFrozen side / ((-capFrozen side * (time - 0) / 2) ^ 2 + 1))
    ((Step.rotation (capFrozen side) 0).point time) (capLengthScale_positive _).ne'
  dsimp only at actual
  have signed (coefficient frozen denominator : Rational) : coefficient + -frozen / denominator =
      coefficient - frozen / denominator := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [signed] at actual
  dsimp only [capStepDefect, Metric.Connection.covariantDerivative, capStepDiscrepancy]
  rewrite [cap_connection_along _ _ numeric, capStep_point, capStep_tangent, capLengthScale_variation]
  exact actual

/-- Read the same original metric on a supplied point vector without reconstructing its coordinate owner. -/
public theorem capMetric_point_quadrance (point vector : Point Rational) :
    (metric.formAt point).quadrance vector = density.eval (Point.environment point) *
      (⟨vector.x, vector.y⟩ : Canonical).normSq := by
  cases vector with
  | mk first last => exact capMetric_quadrance point (⟨first, last⟩ : Canonical)

/-- The original metric measures its same source/W residual by the exact signed scalar discrepancy squared. -/
private theorem capStep_defect_quadrance (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) (numeric : CapPointValues step time) :
    numeric.data.form.quadrance (capStepDefect step time numeric) = (capStepDiscrepancy step time) ^ 2 := by
  have actual := congrArg Canonical.normSq (capStep_normalized_defect quarter side step time numeric)
  rewrite [Canonical.normSq_mul, Step.rotation_normSq] at actual
  have scalar (factor first last error : Rational)
      (original : (⟨factor * first, factor * last⟩ : Canonical).normSq =
        (⟨0, error⟩ : Canonical).normSq * 1) :
      factor ^ 2 * (⟨first, last⟩ : Canonical).normSq = error ^ 2 := by
    exact (show factor ^ 2 * (⟨first, last⟩ : Canonical).normSq =
        (⟨factor * first, factor * last⟩ : Canonical).normSq by dsimp only [Canonical.normSq]; ring1).trans
      (original.trans (by dsimp only [Canonical.normSq]; ring1))
  have measured := scalar _ _ _ _ actual
  have form := congrArg (fun form : Metric.Gram Rational => form.quadrance (capStepDefect step time numeric))
    numeric.data.form_eq
  have metricRead := capMetric_point_quadrance (step.1.val.chartPoint time) (capStepDefect step time numeric)
  have factorRead := congrArg (fun value : Rational => value *
    (⟨(capStepDefect step time numeric).x, (capStepDefect step time numeric).y⟩ : Canonical).normSq)
      (capLengthScale_square (step.1.val.chartPoint time)).symm
  exact form.trans (metricRead.trans (factorRead.trans measured))

/-- The genuine continued curve is differentiated by the same connection along its original descending source. -/
private def capContinuationDefect {quarter : Quadrant} (cached : CapContinuation quarter) (time : Rational)
    (numeric : CapPointValues cached.chord time) : Point Rational :=
  numeric.connection.covariantDerivative (cached.chord.1.val.chartTangent time)
    ⟨(cached.continued.point time).re, (cached.continued.point time).im⟩
    ⟨(cached.differential.tangent time).re, (cached.differential.tangent time).im⟩

/-- The same retained unit arc endpoint multiplies the full genuine descending residual as well as its field. -/
private theorem capContinuation_defect (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) (numeric : CapPointValues cached.chord time) :
    (⟨(capContinuationDefect cached time numeric).x,
      (capContinuationDefect cached time numeric).y⟩ : Canonical) =
      cached.arc.2.curve.point 1 *
        (⟨(capStepDefect cached.chord time numeric).x, (capStepDefect cached.chord time numeric).y⟩ : Canonical) := by
  dsimp only [capContinuationDefect, capStepDefect, Metric.Connection.covariantDerivative]
  rewrite [capContinuation_point, capContinuation_tangent, capStep_arc_terminal,
    cap_connection_along _ _ numeric]
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1

/-- The actual chronological field keeps both its saved prefix and the signed all-time normalized residual. -/
private theorem capContinuation_normalized_defect (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) (numeric : CapPointValues cached.chord time) :
    (⟨capLengthScale.eval (Point.environment (cached.chord.1.val.chartPoint time)) *
        (capContinuationDefect cached time numeric).x,
      capLengthScale.eval (Point.environment (cached.chord.1.val.chartPoint time)) *
        (capContinuationDefect cached time numeric).y⟩ : Canonical) =
      cached.arc.2.curve.point 1 * ((⟨0, capStepDiscrepancy cached.chord time⟩ : Canonical) *
        (Step.rotation (capFrozen 2) 0).point time) := by
  have actual := capContinuation_defect quarter cached time numeric
  have scale (factor : Rational) (multiplier first last : Canonical) (original : first = multiplier * last) :
      (⟨factor * first.re, factor * first.im⟩ : Canonical) =
        multiplier * (⟨factor * last.re, factor * last.im⟩ : Canonical) := by
    rewrite [original]
    apply Canonical.ext
    all_goals simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1
  exact (scale _ _ _ _ actual).trans
    (congrArg (fun value : Canonical => cached.arc.2.curve.point 1 * value)
      (capStep_normalized_defect quarter 2 cached.chord time numeric))

/-- The saved unit continuation prefix preserves the actual metric residual square on the same source curve. -/
private theorem capContinuation_defect_quadrance (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) (numeric : CapPointValues cached.chord time) :
    numeric.data.form.quadrance (capContinuationDefect cached time numeric) =
      (capStepDiscrepancy cached.chord time) ^ 2 := by
  have norm := congrArg Canonical.normSq (capContinuation_defect quarter cached time numeric)
  rewrite [Canonical.normSq_mul, capStep_arc_terminal] at norm
  have unit : (⟨0, 1⟩ : Canonical).normSq = 1 := by decide
  rewrite [unit, Fraction.Field.one_mul] at norm
  have oldForm := congrArg (fun form : Metric.Gram Rational => form.quadrance (capStepDefect cached.chord time numeric))
    numeric.data.form_eq
  have currentForm := congrArg (fun form : Metric.Gram Rational =>
    form.quadrance (capContinuationDefect cached time numeric)) numeric.data.form_eq
  have oldRead := capMetric_point_quadrance (cached.chord.1.val.chartPoint time)
    (capStepDefect cached.chord time numeric)
  have currentRead := capMetric_point_quadrance (cached.chord.1.val.chartPoint time)
    (capContinuationDefect cached time numeric)
  have measured := congrArg (fun value : Rational =>
    density.eval (Point.environment (cached.chord.1.val.chartPoint time)) * value) norm
  exact currentForm.trans (currentRead.trans (measured.trans
    (oldRead.symm.trans (oldForm.symm.trans (capStep_defect_quadrance quarter 2 cached.chord time numeric)))))

/-- The discrepancy retains exactly the old physical source coefficient through its saved differential equation. -/
private theorem capStepDiscrepancy_source (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : capStepDiscrepancy step time =
      (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get side)
        ((SideSources.capDifferentials quarter).get side) time).re -
          capFrozen side / ((-capFrozen side * (time - 0) / 2) ^ 2 + 1) := by
  dsimp only [capStepDiscrepancy, Prepared.chartPoint, Prepared.chartTangent, RationalForm.coefficient]
  rewrite [capStep_source quarter side step]
  rfl

/-- The true original arc coefficient cancels its exact retained Cayley generator at every physical time. -/
private theorem capStepDiscrepancy_arc (quarter : Quadrant) (step : CapStep quarter 1) (time : Rational) :
    capStepDiscrepancy step time = 0 := by
  have argument : -capFrozen 1 * (time - 0) / 2 = time := by
    have coefficient : -capFrozen 1 / 2 = (1 : Rational) := by decide
    exact (show -capFrozen 1 * (time - 0) / 2 = (-capFrozen 1 / 2) * time by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1).trans
        ((congrArg (fun value : Rational => value * time) coefficient).trans (Fraction.Field.one_mul time))
  have frozen : capFrozen 1 = (-2 : Rational) := by decide
  rewrite [capStepDiscrepancy_source, cap_arc_connection, argument, frozen]
  change -(2 / (1 + time ^ 2)) - -2 / (time ^ 2 + 1) = 0
  rewrite [show time ^ 2 + 1 = 1 + time ^ 2 by ring1]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The true original descending source keeps its genuine all-time signed rational generator discrepancy. -/
private theorem capStepDiscrepancy_chord (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    capStepDiscrepancy step time = 1 / (1 - time + time * time) -
      1 / ((-1 * (time - 0) / 2) ^ 2 + 1) := by
  have frozen : capFrozen 2 = (1 : Rational) := by decide
  rewrite [capStepDiscrepancy_source, cap_chord_connection, frozen]
  rfl

/-- The same retained descending field has its exact nonzero signed midpoint coefficient defect. -/
private theorem capStepDiscrepancy_midpoint (quarter : Quadrant) (step : CapStep quarter 2) :
    capStepDiscrepancy step (1 / 2) = 20 / 51 :=
  (capStepDiscrepancy_source quarter 2 step (1 / 2)).trans (cap_chord_generator_discrepancy quarter)

/-- The actual descending denominator has its independent positive floor and ceiling on the original unit interval. -/
private theorem cap_chord_denominator_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    3 / 4 ≤ 1 - time + time * time ∧ 1 - time + time * time ≤ 1 := by
  constructor
  · have square := Arithmetic.sq_nonneg_direct (time - 1 / 2)
    have added := Arithmetic.add_le_add_direct (Basic.le_refl (3 / 4 : Rational)) square
    have expansion (value half offset : Rational) (linear : 2 * half = 1)
        (constant : offset + half * half = 1) : offset + (value - half) ^ 2 = 1 - value + value * value := by
      calc
        _ = (offset + half * half) - (2 * half) * value + value * value := by ring1
        _ = _ := by rewrite [linear, constant]; ring1
    exact (show (3 / 4 : Rational) = 3 / 4 + 0 by ring1).trans_le
      (added.trans_eq (expansion time (1 / 2) (3 / 4) (by decide) (by decide)))
  · have square := Arithmetic.mul_le_mul_of_nonneg_right_direct upper lower
    have added := Arithmetic.add_le_add_direct (Basic.le_refl (1 - time)) square
    exact added.trans_eq (by ring1)

/-- The same actual source coefficient stays between one and four thirds without replacing its denominator. -/
private theorem cap_chord_coefficient_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ 1 / (1 - time + time * time) ∧ 1 / (1 - time + time * time) ≤ 4 / 3 := by
  have bounds := cap_chord_denominator_bounds time lower upper
  have positive : 0 < 1 - time + time * time :=
    (by decide : (0 : Rational) < 3 / 4).trans_le bounds.1
  constructor
  · apply (Field.le_div_iff_pos positive).mpr
    exact (show 1 * (1 - time + time * time) = 1 - time + time * time by ring1).trans_le bounds.2
  · apply (Field.div_le_iff_pos positive).mpr
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.1
      (by decide : (0 : Rational) ≤ 4 / 3)
    exact (by decide : (1 : Rational) = (4 / 3) * (3 / 4)).trans_le multiplied

/-- The original generator estimate bounds the true discrepancy square on the retained unit interval.

This is a finite squared-residual envelope for the retained coarse step.
It is not an arbitrary-tolerance request, a replacement programme or a
claim that the field is parallel.
-/
private theorem capStepDiscrepancy_chord_bound (quarter : Quadrant) (step : CapStep quarter 2)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (capStepDiscrepancy step time) ^ 2 ≤ 2 * ((1 / 3 : Rational) ^ 2 + (1 / 2 : Rational) ^ 4) := by
  have coefficient := cap_chord_coefficient_bounds time lower upper
  have nonnegative := Arithmetic.sub_nonneg_direct coefficient.1
  have difference := Arithmetic.sub_le_sub_right_direct coefficient.2 1
  have third : (4 / 3 : Rational) - 1 = 1 / 3 := by decide
  rewrite [third] at difference
  have variation := Arithmetic.pow_le_pow_direct nonnegative difference 2
  have timePower := Arithmetic.pow_le_pow_direct lower upper 4
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct timePower
    (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2) 4)
  have parameter (value : Rational) : (-1 * (value - 0) / 2) ^ 4 = (1 / 2 : Rational) ^ 4 * value ^ 4 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have angle : (-1 * (time - 0) / 2) ^ 4 ≤ (1 / 2 : Rational) ^ 4 :=
    (parameter time).trans_le (scaled.trans_eq (by ring1))
  have actual := Step.generator_error_le 1 (1 / (1 - time + time * time))
    (-1 * (time - 0) / 2) ((1 / 3 : Rational) ^ 2) variation
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl ((1 / 3 : Rational) ^ 2)) angle)
    (by decide : (0 : Rational) ≤ 2)
  rewrite [capStepDiscrepancy_chord]
  exact actual.trans ((show 2 * ((1 / 3 : Rational) ^ 2 + 1 ^ 2 * (-1 * (time - 0) / 2) ^ 4) =
      2 * ((1 / 3 : Rational) ^ 2 + (-1 * (time - 0) / 2) ^ 4) by ring1).trans_le enlarged)

/-- The same original metric and retained chronological W cache satisfy the genuine finite squared-residual bound. -/
private theorem capContinuation_defect_bound (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) (numeric : CapPointValues cached.chord time) (lower : 0 ≤ time) (upper : time ≤ 1) :
    numeric.data.form.quadrance (capContinuationDefect cached time numeric) ≤
      2 * ((1 / 3 : Rational) ^ 2 + (1 / 2 : Rational) ^ 4) :=
  (capContinuation_defect_quadrance quarter cached time numeric).trans_le
    (capStepDiscrepancy_chord_bound quarter cached.chord time lower upper)

/-- The explicit finite squared-residual envelope is strictly below one half in the original metric units. -/
private theorem cap_finite_envelope :
    2 * ((1 / 3 : Rational) ^ 2 + (1 / 2 : Rational) ^ 4) < 1 / 2 := by decide

/-- The original chronological W field satisfies this fixed finite metric bound without an accuracy-family claim. -/
private theorem capContinuation_defect_less_half (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) (numeric : CapPointValues cached.chord time) (lower : 0 ≤ time) (upper : time ≤ 1) :
    numeric.data.form.quadrance (capContinuationDefect cached time numeric) < 1 / 2 :=
  (capContinuation_defect_bound quarter cached time numeric lower upper).trans_lt cap_finite_envelope

/-- The same genuine original metric cache measures the exact signed midpoint discrepancy of the continuing field. -/
private theorem capContinuation_midpoint_quadrance (quarter : Quadrant) (cached : CapContinuation quarter)
    (numeric : CapPointValues cached.chord (1 / 2)) :
    numeric.data.form.quadrance (capContinuationDefect cached (1 / 2) numeric) = (20 / 51 : Rational) ^ 2 :=
  (capContinuation_defect_quadrance quarter cached (1 / 2) numeric).trans
    (congrArg (fun value : Rational => value ^ 2) (capStepDiscrepancy_midpoint quarter cached.chord))

/-- A nonzero scalar can be canceled from both coordinates of a zero scaled vector. -/
private theorem coordinate_eq_zero_of_scaled (factor : Rational) (point : Point Rational)
    (nonzero : factor ≠ 0)
    (scaled : (⟨factor * point.x, factor * point.y⟩ : Canonical) = 0) : point = ⟨0, 0⟩ := by
  have solve (value : Rational) (product : factor * value = 0) : value = 0 :=
    Fraction.Field.mul_right_cancel_of_ne nonzero
      ((show value * factor = factor * value by ring1).trans
        (product.trans (show 0 = 0 * factor by ring1)))
  exact Point.ext (solve point.x (congrArg Canonical.re scaled))
    (solve point.y (congrArg Canonical.im scaled))

/-- The actual original arc step is parallel because its genuine source and generator coefficients cancel. -/
private theorem capStep_arc_parallel (quarter : Quadrant) (step : CapStep quarter 1) (time : Rational)
    (numeric : CapPointValues step time) : capStepDefect step time numeric = ⟨0, 0⟩ := by
  have actual := capStep_normalized_defect quarter 1 step time numeric
  rewrite [capStepDiscrepancy_arc, show (⟨0, 0⟩ : Canonical) = 0 from rfl,
    Gaussian.Basic.zero_mul] at actual
  let point := step.1.val.chartPoint time
  exact coordinate_eq_zero_of_scaled (capLengthScale.eval (Point.environment point))
    (capStepDefect step time numeric) (capLengthScale_positive point).ne' actual

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- The original constant-over-length quotient keeps its genuine constant denominator table. -/
private theorem capNormalizer_denominator :
    (RationalFunction.div (RationalFunction.constant 1) capLengthScale).denominator = Sparse.constant 2 := by
  rfl

/-- The retained sphere length factor is bounded by two at every original source point. -/
private theorem capLengthScale_ceiling (point : Point Rational) :
    capLengthScale.eval (Point.environment point) ≤ 2 := by
  rewrite [capLengthScale_eval]
  have denominatorLower : (1 : Rational) ≤ denominator.eval (Point.environment point) := by
    rewrite [denominator_eval]
    have first := Arithmetic.sq_nonneg_direct point.x
    have second := Arithmetic.sq_nonneg_direct point.y
    have positive := Arithmetic.add_le_add_direct first second
    have zero : (0 : Rational) + 0 = 0 := by ring1
    rewrite [zero] at positive
    exact (show (1 : Rational) = 1 + 0 by ring1).le.trans
      ((Arithmetic.add_le_add_direct (Basic.le_refl 1) positive).trans_eq (by ring1))
  apply (Field.div_le_iff_pos (denominator_positive point)).mpr
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLower
    (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)

/-- All four original cap-source denominators have squared norm at least one without cancellation. -/
private theorem cap_source_denominator_lower (quarter : Quadrant) (side : Fin 4) (time : Rational) :
    (1 : Rational) ≤ (((SideSources.capCurves quarter).get side).denominatorAt time).normSq := by
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · change (1 : Rational) ≤ ((SideSources.axes quarter).denominatorAt time).normSq
    rewrite [show SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter)
      from vectorOfFn_apply _ quarter, Line.segment_denominator]
    decide
  · change (1 : Rational) ≤ ((boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 1).denominatorAt
      time).normSq
    rewrite [boundaries.arc_curve, Circle.circle_denominatorAt]
    change (1 : Rational) ≤ (time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0
    have lower := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct time) (Basic.le_refl 1)
    have zero : (0 : Rational) + 1 = 1 := by ring1
    rewrite [zero] at lower
    have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
    exact squared.trans_eq (by ring1)
  · change (1 : Rational) ≤ ((SideSources.reversedChords quarter).denominatorAt time).normSq
    rewrite [gauge_chord_denominator]
    decide
  · change (1 : Rational) ≤ ((SideSources.axes quarter).denominatorAt time).normSq
    rewrite [show SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter)
      from vectorOfFn_apply _ quarter, Line.segment_denominator]
    decide

/-- The two original source-map coordinate denominators keep the same genuine unit floor. -/
public theorem cap_source_map_denominator_lower (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) (axis : Fin 2) : (1 : Rational) ≤
      (Point.environment (step.1.val.rationalMap 0) axis).denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  rewrite [step.1.val.rationalMap_denominator]
  exact cap_source_denominator_lower quarter side time

/-- Literal original composition retains the normalizer's positive first denominator floor. -/
private theorem cap_normalizer_first_lower (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : (2 : Rational) ≤
      (Step.normalizerMap capLengthScale (step.1.val.rationalMap 0) 1).x.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  let input := RationalFunction.div (RationalFunction.constant 1) capLengthScale
  let environment := Point.environment (⟨time, 0⟩ : Point Rational)
  let coordinates := Point.environment (step.1.val.rationalMap 0)
  have outer : input.denominator.eval (fun axis => (coordinates axis).eval environment) = 2 := by
    rewrite [capNormalizer_denominator, Sparse.eval_constant]
    rfl
  have nonnegative : 0 ≤ input.denominator.eval (fun axis => (coordinates axis).eval environment) :=
    (by decide : (0 : Rational) ≤ 2).trans_eq outer.symm
  have original := input.compose_denominator_lower coordinates environment
    (cap_source_map_denominator_lower quarter side step time) nonnegative
  exact outer.symm.le.trans original

/-- Squared original coordinate floors retain the actual physical normalizer's signs and poles. -/
private theorem cap_normalizer_squared_floors (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) :
    (4 : Rational) ≤ (Step.normalizerMap capLengthScale (step.1.val.rationalMap 0) 1).x.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 ∧
    (1 : Rational) ≤ (Step.normalizerMap capLengthScale (step.1.val.rationalMap 0) 1).y.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
  constructor
  · have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 2)
      (cap_normalizer_first_lower quarter side step time) 2
    exact (by decide : (4 : Rational) = 2 ^ 2).le.trans squared
  · change (1 : Rational) ≤ (Sparse.constant 1).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2
    rewrite [Sparse.eval_constant]
    decide

/-- The retained physical product denominator has a uniform positive floor derived from its original factors. -/
private theorem capStep_denominator_lower (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : (4 : Rational) ≤ (step.2.curve.denominatorAt time).normSq := by
  have floors := cap_normalizer_squared_floors quarter side step time
  have original := step.2.physical_denominator_lower time 4 1 (by decide) (by decide) floors.1 floors.2
  exact (by decide : (4 : Rational) = 4 * 1).le.trans original

/-- The same positive original length ceiling gives a true uniform coordinate norm floor for W. -/
private theorem capStep_point_lower (quarter : Quadrant) (side : Fin 4) (step : CapStep quarter side)
    (time : Rational) : (1 / 4 : Rational) ≤ (step.2.curve.point time).normSq := by
  have original := step.2.physical_point_lower time 2 (by decide) (capStep_map_defined quarter side step time)
    (capLengthScale_defined _) (capLengthScale_positive _) (capLengthScale_ceiling _)
  exact (by decide : (1 / 4 : Rational) = 1 ^ 2 / 2 ^ 2).le.trans original

/-- The genuine continuation retains the same positive descending quotient denominator floor. -/
private theorem capContinuation_denominator_lower (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) : (4 : Rational) ≤ (cached.continued.denominatorAt time).normSq := by
  have denominator : cached.continued.denominatorAt time = cached.chord.2.curve.denominatorAt time :=
    (congrArg (fun curve : RationalCurve => curve.denominatorAt time) cached.continued_eq).trans rfl
  exact (capStep_denominator_lower quarter 2 cached.chord time).trans_eq
    (congrArg Canonical.normSq denominator).symm

/-- The true unit prefix preserves the independently bounded continuing vector norm. -/
private theorem capContinuation_point_lower (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) : (1 / 4 : Rational) ≤ (cached.continued.point time).normSq := by
  rewrite [capContinuation_point, Canonical.normSq_mul, capStep_arc_terminal]
  change (1 / 4 : Rational) ≤ 1 * (cached.chord.2.curve.point time).normSq
  exact (capStep_point_lower quarter 2 cached.chord time).trans_eq (by ring1)

/-- The original arc preparation retains its supplied physical quotient Differential. -/
private def CapArcPreparation (quarter : Quadrant) (cached : CapContinuation quarter) : Type :=
  { prepared : Prepared cached.arc.2.curve 0 1 // prepared.differential = cached.arc.2.differential }

/-- The original continuing preparation retains its supplied physical quotient Differential. -/
private def CapContinuingPreparation (quarter : Quadrant) (cached : CapContinuation quarter) : Type :=
  { prepared : Prepared cached.continued 0 1 // prepared.differential = cached.differential }

set_option genInjectivity false in
/-- Both missing physical preparations retain the same original W Differentials and independent path scans.

The two source and W curves remain the original cap-continuation indices.
No alternative curve, differential, source or observation is constructed.
-/
private structure CapPhysicalScans (quarter : Quadrant) (cached : CapContinuation quarter) : Type where
  /-- The retained physical preparation of the cap arc curve. -/
  arc : CapArcPreparation quarter cached
  /-- The retained physical preparation of the chronologically continued curve. -/
  continued : CapContinuingPreparation quarter cached
  /-- The independent path scan on the cap arc edge. -/
  arcScan : Comparison arc.val.edge 1
  /-- The independent path scan on the chronologically continued edge. -/
  continuedScan : Comparison continued.val.edge 1

/-- Adopt both original physical preparations and their independent completed scans unchanged. -/
private def capPhysicalScansOfCaches (quarter : Quadrant) (cached : CapContinuation quarter)
    (arc : CapArcPreparation quarter cached)
    (continued : CapContinuingPreparation quarter cached)
    (arcScan : Comparison arc.val.edge 1)
    (continuedScan : Comparison continued.val.edge 1) : CapPhysicalScans quarter cached :=
  ⟨arc, continued, arcScan, continuedScan⟩

/-- Prepare only missing physical edges and scan each actual original W path from derived clearance.

A whole supplied cache is returned first. Each supplied preparation is
adopted before its missing preparation branch, preserving both actual saved
Differentials. The original scanner uses true uniform denominator and vector
floors; no numerical budget, proposed count or source output is supplied.
-/
private def prepareCapPhysicalScans (quarter : Quadrant) (cached : CapContinuation quarter)
    (retained : Option (CapPhysicalScans quarter cached) := none)
    (arc : Option (CapArcPreparation quarter cached) := none)
    (continued : Option (CapContinuingPreparation quarter cached) := none) : CapPhysicalScans quarter cached :=
  match retained with
  | some retained => retained
  | none =>
    let arc : CapArcPreparation quarter cached := match arc with
      | some prepared => prepared
      | none => ⟨Prepared.ofDifferential cached.arc.2.differential 0 1,
        Prepared.ofDifferential_differential _ _ _⟩
    let continued : CapContinuingPreparation quarter cached := match continued with
      | some prepared => prepared
      | none => ⟨Prepared.ofDifferential cached.differential 0 1, Prepared.ofDifferential_differential _ _ _⟩
    have arcProper : arc.val.edge.start < arc.val.edge.stop := by
      rewrite [arc.val.edge_start, arc.val.edge_stop]
      decide
    have continuedProper : continued.val.edge.start < continued.val.edge.stop := by
      rewrite [continued.val.edge_start, continued.val.edge_stop]
      decide
    let arcInterval : Interval.Bounds := ⟨arc.val.edge.start, arc.val.edge.stop, arcProper.le⟩
    let continuedInterval : Interval.Bounds := ⟨continued.val.edge.start, continued.val.edge.stop, continuedProper.le⟩
    let arcClearance := cached.arc.2.physicalClearance arc.val arc.property arcInterval 4 1 2
      (by decide) (by decide) (by decide) (by decide)
      (fun time _ => capStep_map_defined quarter 1 cached.arc time)
      (fun _ _ => capLengthScale_defined _) (fun _ _ => capLengthScale_positive _)
      (fun _ _ => capLengthScale_ceiling _)
      (fun time _ => (cap_normalizer_squared_floors quarter 1 cached.arc time).1)
      (fun time _ => (cap_normalizer_squared_floors quarter 1 cached.arc time).2)
    let continuedClearance := continued.val.clearance continuedInterval 4 (1 / 4) (by decide) (by decide)
      (fun time _ => capContinuation_defined quarter cached time)
      (fun time _ => capContinuation_denominator_lower quarter cached time)
      (fun time _ => capContinuation_point_lower quarter cached time)
    let arcScan := Comparison.scan arc.val.edge (by decide) arcProper arcClearance
    let continuedScan := Comparison.scan continued.val.edge (by decide)
      continuedProper continuedClearance
    capPhysicalScansOfCaches quarter cached arc continued arcScan continuedScan

/-- Whole-cache adoption returns the complete original physical path and scan tuple before all missing branches. -/
private theorem prepareCapPhysicalScans_some (quarter : Quadrant) (cached : CapContinuation quarter)
    (retained : CapPhysicalScans quarter cached)
    (arc : Option (CapArcPreparation quarter cached))
    (continued : Option (CapContinuingPreparation quarter cached)) :
    prepareCapPhysicalScans quarter cached (some retained) arc continued = retained := by rfl

/-- The same actual arc W point is the original unit-base circle point at its genuine physical time. -/
private theorem capStep_arc_circle (quarter : Quadrant) (step : CapStep quarter 1) (time : Rational) :
    step.2.curve.point time = (Circle.circle 1).point time := by
  have actual := capStep_point_unit quarter 1 step time (capStep_arc_radius quarter step time)
  have parameter : -capFrozen 1 * (time - 0) / 2 = time := by
    have frozen : capFrozen 1 = -2 := by decide
    rewrite [frozen, Fraction.Field.div_eq_mul_inv_direct]
    have half : 2 * (2 : Rational)⁻¹ = 1 := by decide
    exact (show -(-2) * (time - 0) * (2 : Rational)⁻¹ = time * (2 * (2 : Rational)⁻¹) by ring1).trans
      ((congrArg (fun value : Rational => time * value) half).trans (by ring1))
  exact actual.trans ((Step.rotation_point _ _ _).trans (congrArg (Circle.circle 1).point parameter))

/-- Independent original scanning of the actual arc W curve has its geometrically derived zero cut count. -/
private theorem capPhysical_arc_crossings (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) : scans.arcScan.traversal.crossings = 0 := by
  have actual := Circle.parameter_crossings scans.arc.val (by decide : (0 : Rational) < 1) 1
    (fun time _ _ => capStep_defined quarter 1 cached.arc time)
    (fun time _ _ => (capStep_arc_circle quarter cached.arc time).trans
      (congrArg (Circle.circle 1).point (show time = (1 : Rational) * (time - 0) by ring1))) scans.arcScan
  exact actual.trans (by decide)

/-- The actual continuing point reads its retained positive normalizer times the genuine rotation real part. -/
private theorem capContinuation_imaginary (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) : (cached.continued.point time).im =
      (1 / capLengthScale.eval (Point.environment (cached.chord.1.val.chartPoint time))) *
        ((Step.rotation (capFrozen 2) 0).point time).re := by
  rewrite [capContinuation_point, capStep_arc_terminal, capStep_point]
  change 0 * (_ * _ + 0 * _) + 1 * (_ * _ - 0 * _) = _
  ring1

/-- The actual continuing W curve stays strictly above the cut throughout its original unit interval. -/
private theorem capContinuation_imaginary_pos (quarter : Quadrant) (cached : CapContinuation quarter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 < (cached.continued.point time).im := by
  let halfAngle := -capFrozen 2 * (time - 0) / 2
  have timeSquare := Arithmetic.pow_le_pow_direct lower upper 2
  change time ^ 2 ≤ 1 at timeSquare
  have parameter : halfAngle = (-1 / 2 : Rational) * time := by
    have frozen : capFrozen 2 = 1 := by decide
    dsimp only [halfAngle]
    rewrite [frozen]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have square : halfAngle ^ 2 ≤ (1 / 4 : Rational) := by
    have enlarged := Arithmetic.mul_le_mul_of_nonneg_left_direct timeSquare
      (Arithmetic.sq_nonneg_direct (-1 / 2 : Rational))
    have power (first second : Rational) : (first * second) ^ 2 = first ^ 2 * second ^ 2 := by ring1
    rewrite [parameter, power]
    exact enlarged.trans_eq (by decide : (-1 / 2 : Rational) ^ 2 * 1 = 1 / 4)
  have numeratorPositive : 0 < 1 - halfAngle ^ 2 :=
    (by decide : (0 : Rational) < 1 - 1 / 4).trans_le
      (Arithmetic.sub_le_sub_left_direct square 1)
  have denominatorPositive : 0 < halfAngle ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct _) (by decide)
  have realPositive : 0 < ((Step.rotation (capFrozen 2) 0).point time).re := by
    rewrite [Step.rotation_point]
    exact (Field.div_pos_direct numeratorPositive denominatorPositive).trans_eq
      (Circle.circle_one_coordinates halfAngle).1.symm
  rewrite [capContinuation_imaginary]
  exact Arithmetic.mul_pos_direct
    (Field.div_pos_direct (by decide) (capLengthScale_positive _)) realPositive

/-- The same retained continuing scan derives zero cut crossings from its actual whole-path imaginary sign.

The original scan retains all its strict cells, endpoints and normalizers.
A semantic sign reading is not substituted for a successful conservative
whole-interval sign-check certificate.
-/
private theorem capPhysical_continuation_crossings (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) : scans.continuedScan.traversal.crossings = 0 := by
  let comparison := scans.continuedScan
  have lowerTime : comparison.interval.lower = 0 := comparison.start_eq.trans scans.continued.val.edge_start
  have upperTime : comparison.interval.upper = 1 := comparison.stop_eq.trans scans.continued.val.edge_stop
  have signs (time : Rational) (inside : comparison.interval.Contains time) :
      Sign.ofCoordinate (scans.continued.val.edge.imagPart.eval time) = .positive := by
    have lower : 0 ≤ time := Eq.mp (congrArg (fun bound : Rational => bound ≤ time) lowerTime) inside.1
    have upper : time ≤ 1 := Eq.mp (congrArg (fun bound : Rational => time ≤ bound) upperTime) inside.2
    have pointPositive := capContinuation_imaginary_pos quarter cached time lower upper
    have reading := congrArg Pair.im
      (scans.continued.val.value_eq 1 time (capContinuation_defined quarter cached time))
    change scans.continued.val.edge.imagPart.eval time =
      (cached.continued.denominatorAt time).normSq * (cached.continued.point time).im at reading
    have actualPositive := (Arithmetic.mul_pos_direct
      (scans.continued.val.scale_positive time (capContinuation_defined quarter cached time))
      pointPositive).trans_eq reading.symm
    exact Sign.ofCoordinate_of_pos actualPositive
  exact comparison.traversal.crossings_eq.trans
    (comparison.traversal.cover.crossings_eq_zero_of_imaginary_sign .positive signs)

/-- The retained arc samples keep their actual East initial direction and North terminal coordinate phase. -/
private theorem capPhysical_arc_endpoints (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    scans.arcScan.traversal.initial.direction = Turn.Direction.one ∧
      scans.arcScan.traversal.terminal.direction.value =
        (⟨0, 1⟩ : Pair Rational 1) := by
  constructor
  · exact Circle.parameter_initial_direction scans.arc.val (by decide : (0 : Rational) < 1) 1
      (fun time _ _ => capStep_defined quarter 1 cached.arc time)
      (fun time _ _ => (capStep_arc_circle quarter cached.arc time).trans
        (congrArg (Circle.circle 1).point (show time = (1 : Rational) * (time - 0) by ring1))) scans.arcScan
  · let comparison := scans.arcScan
    have endpoint : comparison.interval.upper = 1 := comparison.stop_eq.trans scans.arc.val.edge_stop
    have point := (congrArg cached.arc.2.curve.point endpoint).trans (capStep_arc_terminal quarter cached.arc)
    have position : scans.arc.val.position 1 comparison.interval.upper =
        (⟨0, 1⟩ : Pair Rational 1) :=
      Pair.ext (congrArg Canonical.re point) (congrArg Canonical.im point)
    have actual := (congrArg Turn.Direction.value comparison.traversal.terminal.direction_eq).symm.trans
      (scans.arc.val.normalized_sample 1 _ comparison.traversal.terminal
        (capStep_defined quarter 1 cached.arc _))
    exact actual.trans ((congrArg Turn.Direction.normalizedPair position).trans (by decide))

/-- The two actual physical W sample directions meet at their genuine retained source seam. -/
private theorem capPhysical_seam (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    scans.arcScan.traversal.terminal.direction = scans.continuedScan.traversal.initial.direction := by
  have firstTime : scans.arcScan.interval.upper = 1 := scans.arcScan.stop_eq.trans scans.arc.val.edge_stop
  have lastTime : scans.continuedScan.interval.lower = 0 :=
    scans.continuedScan.start_eq.trans scans.continued.val.edge_start
  have meeting := (congrArg cached.arc.2.curve.point firstTime).trans
    ((capContinuation_meeting quarter cached).symm.trans
      (congrArg cached.continued.point lastTime).symm)
  exact scans.arc.val.sample_direction_eq_of_point_eq scans.continued.val 1 _ _
    scans.arcScan.traversal.terminal scans.continuedScan.traversal.initial
    (capStep_defined quarter 1 cached.arc _) (capContinuation_defined quarter cached _) meeting

/-- The continuing W sample retains its true open normalized terminal coordinate phase. -/
private theorem capPhysical_terminal_value (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) : scans.continuedScan.traversal.terminal.direction.value =
      (⟨4 / 7, 3 / 7⟩ : Pair Rational 1) := by
  let comparison := scans.continuedScan
  have endpoint : comparison.interval.upper = 1 := comparison.stop_eq.trans scans.continued.val.edge_stop
  have point := (congrArg cached.continued.point endpoint).trans (capContinuation_terminal quarter cached)
  have position : scans.continued.val.position 1 comparison.interval.upper =
      (⟨4 / 5, 3 / 5⟩ : Pair Rational 1) :=
    Pair.ext (congrArg Canonical.re point) (congrArg Canonical.im point)
  have actual := (congrArg Turn.Direction.value comparison.traversal.terminal.direction_eq).symm.trans
    (scans.continued.val.normalized_sample 1 _ comparison.traversal.terminal
      (capContinuation_defined quarter cached _))
  exact actual.trans ((congrArg Turn.Direction.normalizedPair position).trans (by decide))

/-- The physical open endpoint carries stay distinct for the genuine forward arc and continuing descending path. -/
private theorem capPhysical_open_carries (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    Turn.Direction.branchCarry scans.arcScan.traversal.initial.direction
      scans.arcScan.traversal.terminal.direction = 0 ∧
    Turn.Direction.branchCarry scans.continuedScan.traversal.initial.direction
      scans.continuedScan.traversal.terminal.direction = 1 := by
  have arcEndpoints := capPhysical_arc_endpoints quarter cached scans
  have terminal : scans.arcScan.traversal.terminal.direction =
      Turn.Direction.ofPair (⟨0, 1⟩ : Pair Rational 1) (by decide) := by
    apply Turn.Direction.ext
    exact arcEndpoints.2.trans (by decide)
  have final : scans.continuedScan.traversal.terminal.direction =
      Turn.Direction.ofPair (⟨4, 3⟩ : Pair Rational 1) (by decide) := by
    apply Turn.Direction.ext
    exact (capPhysical_terminal_value quarter cached scans).trans (by decide)
  have seam := capPhysical_seam quarter cached scans
  constructor
  · exact (congrArg₂ Turn.Direction.branchCarry arcEndpoints.1 terminal).trans (by decide)
  · exact (congrArg₂ Turn.Direction.branchCarry (seam.symm.trans terminal) final).trans (by decide)

/-- Both independently scanned raw readings retain the true open endpoint phases and factor-four normalization. -/
private theorem capPhysical_raw (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    scans.arc.val.edge.doubledWinding = 1 ∧ scans.continued.val.edge.doubledWinding = 0 := by
  let phase := fun point : Pair Rational 1 =>
    Cut.quarterPhase
      (Sign.ofCoordinate point.re) (Sign.ofCoordinate point.im)
  have arcEndpoints := capPhysical_arc_endpoints quarter cached scans
  have initialValue := congrArg Turn.Direction.value arcEndpoints.1
  have nextValue := (congrArg Turn.Direction.value (capPhysical_seam quarter cached scans)).symm.trans
    arcEndpoints.2
  have firstPhase : Turn.Path.Winding.quarterPhase scans.arc.val.edge scans.arc.val.edge.start = 0 :=
    ((congrArg (Turn.Path.Winding.quarterPhase scans.arc.val.edge) scans.arcScan.start_eq).symm.trans
      scans.arcScan.traversal.initial.quarterPhase_readback).trans
        ((congrArg phase initialValue).trans (by decide))
  have middlePhase : Turn.Path.Winding.quarterPhase scans.arc.val.edge scans.arc.val.edge.stop = 1 :=
    ((congrArg (Turn.Path.Winding.quarterPhase scans.arc.val.edge) scans.arcScan.stop_eq).symm.trans
      scans.arcScan.traversal.terminal.quarterPhase_readback).trans
        ((congrArg phase arcEndpoints.2).trans (by decide))
  have nextPhase : Turn.Path.Winding.quarterPhase scans.continued.val.edge scans.continued.val.edge.start = 1 :=
    ((congrArg (Turn.Path.Winding.quarterPhase scans.continued.val.edge) scans.continuedScan.start_eq).symm.trans
      scans.continuedScan.traversal.initial.quarterPhase_readback).trans
        ((congrArg phase nextValue).trans (by decide))
  have lastPhase : Turn.Path.Winding.quarterPhase scans.continued.val.edge scans.continued.val.edge.stop = 1 :=
    ((congrArg (Turn.Path.Winding.quarterPhase scans.continued.val.edge) scans.continuedScan.stop_eq).symm.trans
      scans.continuedScan.traversal.terminal.quarterPhase_readback).trans
        ((congrArg phase (capPhysical_terminal_value quarter cached scans)).trans (by decide))
  have firstScalar (initial terminal count : Int) (first : initial = 0) (last : terminal = 1)
      (counts : count = 0) : terminal - initial + 4 * count = 1 := by
    rewrite [first, last, counts]
    decide
  have lastScalar (initial terminal count : Int) (first : initial = 1) (last : terminal = 1)
      (counts : count = 0) : terminal - initial + 4 * count = 0 := by
    rewrite [first, last, counts]
    decide
  exact ⟨scans.arcScan.raw_eq.trans (firstScalar _ _ _ firstPhase middlePhase
      (capPhysical_arc_crossings quarter cached scans)),
    scans.continuedScan.raw_eq.trans (lastScalar _ _ _ nextPhase lastPhase
      (capPhysical_continuation_crossings quarter cached scans))⟩

/-- Select the two actual original physical polynomial edges in arc-then-continuation order. -/
private def capPhysical_edge (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) : Bool →
      PolynomialEdge
  | false => scans.arc.val.edge
  | true => scans.continued.val.edge

/-- Read each same retained physical comparison at its original ordered occurrence. -/
private def capPhysical_comparison (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    (side : Bool) → Comparison (capPhysical_edge quarter cached scans side) 1
  | false => scans.arcScan
  | true => scans.continuedScan

/-- The original independently normalized physical scans form a genuine open two-occurrence endpoint path. -/
private theorem capPhysical_path (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    PathEndpoints
      (fun side => (capPhysical_comparison quarter cached scans side).traversal.initial.direction)
      (fun side => (capPhysical_comparison quarter cached scans side).traversal.terminal.direction)
      [false, true] scans.arcScan.traversal.initial.direction scans.continuedScan.traversal.terminal.direction := by
  let comparisons := capPhysical_comparison quarter cached scans
  have tail : PathEndpoints
      (fun side => (comparisons side).traversal.initial.direction)
      (fun side => (comparisons side).traversal.terminal.direction)
      [true] scans.continuedScan.traversal.initial.direction scans.continuedScan.traversal.terminal.direction :=
    .cons (.nil _)
  exact .cons (tail.castStart (capPhysical_seam quarter cached scans).symm)

/-- The two actual cuts and raw readings retain their original chronological folds. -/
private theorem capPhysical_word_folds (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    ([false, true].map (fun side =>
      (capPhysical_comparison quarter cached scans side).traversal.crossings)).foldl Int.add 0 = 0 ∧
    ([false, true].map (fun side => (capPhysical_edge quarter cached scans side).doubledWinding)).foldl
      Int.add 0 = 1 := by
  have raw := capPhysical_raw quarter cached scans
  have cutScalar (first last : Int) (left : first = 0) (right : last = 0) : (0 + first) + last = 0 := by
    rewrite [left, right]
    decide
  have rawScalar (first last : Int) (left : first = 1) (right : last = 0) : (0 + first) + last = 1 := by
    rewrite [left, right]
    decide
  exact ⟨cutScalar _ _ (capPhysical_arc_crossings quarter cached scans)
      (capPhysical_continuation_crossings quarter cached scans), rawScalar _ _ raw.1 raw.2⟩

/-- Actual path incidence telescopes the original raw readings with both outer phases and normalization four.

The physical W path remains open. Its final phase is the actual retained
non-axis vector, not a canonical endpoint substituted from the closed
source or Gauge path.
-/
private theorem capPhysical_word_raw (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    ([false, true].map (fun side => (capPhysical_edge quarter cached scans side).doubledWinding)).foldl
      Int.add 0 =
      Cut.quarterPhase
        (Sign.ofCoordinate scans.continuedScan.traversal.terminal.direction.value.re)
        (Sign.ofCoordinate scans.continuedScan.traversal.terminal.direction.value.im) -
      Cut.quarterPhase
        (Sign.ofCoordinate scans.arcScan.traversal.initial.direction.value.re)
        (Sign.ofCoordinate scans.arcScan.traversal.initial.direction.value.im) +
      4 * ([false, true].map (fun side =>
        (capPhysical_comparison quarter cached scans side).traversal.crossings)).foldl Int.add 0 :=
  Comparison.sum_raw_of_path (capPhysical_comparison quarter cached scans)
    [false, true] (capPhysical_path quarter cached scans)

/-- The same open physical path retains both local endpoint carries and its outer carry in the winding sum. -/
private theorem capPhysical_windings (quarter : Quadrant) (cached : CapContinuation quarter)
    (scans : CapPhysicalScans quarter cached) :
    scans.arcScan.traversal.turn.winding = 0 ∧ scans.continuedScan.traversal.turn.winding = -1 ∧
    (Turn.Lifted.sum (by decide : (0 : Rational) < 1)
      (fun side => (capPhysical_comparison quarter cached scans side).traversal.turn) [false, true]).winding = 0 := by
  have carries := capPhysical_open_carries quarter cached scans
  have firstLaw := scans.arcScan.crossings_eq_winding_add_cut
  have lastLaw := scans.continuedScan.crossings_eq_winding_add_cut
  have firstCount := capPhysical_arc_crossings quarter cached scans
  have lastCount := capPhysical_continuation_crossings quarter cached scans
  have scalar (count winding carry : Int) (law : count = winding + carry) (countZero : count = 0) :
      winding = -carry := by omega0
  have firstWinding := (scalar _ _ _ firstLaw firstCount).trans (congrArg Int.neg carries.1)
  have lastWinding := (scalar _ _ _ lastLaw lastCount).trans (congrArg Int.neg carries.2)
  have initial := (capPhysical_arc_endpoints quarter cached scans).1
  have terminal : scans.continuedScan.traversal.terminal.direction =
      Turn.Direction.ofPair (⟨4, 3⟩ : Pair Rational 1) (by decide) := by
    apply Turn.Direction.ext
    exact (capPhysical_terminal_value quarter cached scans).trans (by decide)
  have outerCarry : Turn.Direction.branchCarry scans.arcScan.traversal.initial.direction
      scans.continuedScan.traversal.terminal.direction = 0 :=
    (congrArg₂ Turn.Direction.branchCarry initial terminal).trans (by decide)
  have wholeLaw := Comparison.sum_winding_of_path
    (capPhysical_comparison quarter cached scans) (by decide : (0 : Rational) < 1) [false, true]
    (capPhysical_path quarter cached scans)
  have whole := wholeLaw.trans (congrArg₂ Int.sub (capPhysical_word_folds quarter cached scans).1 outerCarry)
  exact ⟨firstWinding.trans (by decide), lastWinding, whole.trans (by decide)⟩

/-- The first retained cap owns its genuinely missing physical preparations and independent W scans once. -/
private def firstCapPhysicalScans : CapPhysicalScans 0 firstCapTransport :=
  prepareCapPhysicalScans 0 firstCapTransport

/-- Adopting complete original physical path caches preserves every supplied field. -/
private theorem capPhysicalScansOfCaches_original (quarter : Quadrant) (cached : CapContinuation quarter)
    (arc : CapArcPreparation quarter cached) (continued : CapContinuingPreparation quarter cached)
    (arcScan : Comparison arc.val.edge 1)
    (continuedScan : Comparison continued.val.edge 1) :
    capPhysicalScansOfCaches quarter cached arc continued arcScan continuedScan =
      ⟨arc, continued, arcScan, continuedScan⟩ := by rfl

/-- Supplied physical preparations remain the exact original two outer cache fields. -/
private theorem prepareCapPhysicalScans_preparations (quarter : Quadrant) (cached : CapContinuation quarter)
    (arc : CapArcPreparation quarter cached) (continued : CapContinuingPreparation quarter cached) :
    (prepareCapPhysicalScans quarter cached none (some arc) (some continued)).arc = arc ∧
      (prepareCapPhysicalScans quarter cached none (some arc) (some continued)).continued = continued :=
  ⟨by rfl, by rfl⟩

/-- The physical-scan constructor retains its complete original optional-cache and missing-data branches. -/
private theorem prepareCapPhysicalScans_original (quarter : Quadrant) (cached : CapContinuation quarter)
    (retained : Option (CapPhysicalScans quarter cached))
    (arc : Option (CapArcPreparation quarter cached))
    (continued : Option (CapContinuingPreparation quarter cached)) :
    prepareCapPhysicalScans quarter cached retained arc continued =
  match retained with
  | some retained => retained
  | none =>
    let arc : CapArcPreparation quarter cached := match arc with
      | some prepared => prepared
      | none => ⟨Prepared.ofDifferential cached.arc.2.differential 0 1,
        Prepared.ofDifferential_differential _ _ _⟩
    let continued : CapContinuingPreparation quarter cached := match continued with
      | some prepared => prepared
      | none => ⟨Prepared.ofDifferential cached.differential 0 1, Prepared.ofDifferential_differential _ _ _⟩
    have arcProper : arc.val.edge.start < arc.val.edge.stop := by
      rewrite [arc.val.edge_start, arc.val.edge_stop]
      decide
    have continuedProper : continued.val.edge.start < continued.val.edge.stop := by
      rewrite [continued.val.edge_start, continued.val.edge_stop]
      decide
    let arcInterval : Interval.Bounds := ⟨arc.val.edge.start, arc.val.edge.stop, arcProper.le⟩
    let continuedInterval : Interval.Bounds := ⟨continued.val.edge.start, continued.val.edge.stop, continuedProper.le⟩
    let arcClearance := cached.arc.2.physicalClearance arc.val arc.property arcInterval 4 1 2
      (by decide) (by decide) (by decide) (by decide)
      (fun time _ => capStep_map_defined quarter 1 cached.arc time)
      (fun _ _ => capLengthScale_defined _) (fun _ _ => capLengthScale_positive _)
      (fun _ _ => capLengthScale_ceiling _)
      (fun time _ => (cap_normalizer_squared_floors quarter 1 cached.arc time).1)
      (fun time _ => (cap_normalizer_squared_floors quarter 1 cached.arc time).2)
    let continuedClearance := continued.val.clearance continuedInterval 4 (1 / 4) (by decide) (by decide)
      (fun time _ => capContinuation_defined quarter cached time)
      (fun time _ => capContinuation_denominator_lower quarter cached time)
      (fun time _ => capContinuation_point_lower quarter cached time)
    let arcScan := Comparison.scan arc.val.edge (by decide) arcProper arcClearance
    let continuedScan := Comparison.scan continued.val.edge (by decide)
      continuedProper continuedClearance
    capPhysicalScansOfCaches quarter cached arc continued arcScan continuedScan := by rfl

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The retained varying-arc composition supplies the same original physical source-bank operand.

The actual composition, source and target Differentials, native reflected
curve admission and kernel programme keep their original owners. The old
chart transition and genuine physical overlap derive the target membership
and point, while the shared cached-composition law supplies the pulled and
numeric admissions and every signed coefficient reading.
-/
private theorem image_composition_assignment :
    (∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      InDisk (⟨(Equator.arcImage.target.curve.point time).re,
        (Equator.arcImage.target.curve.point time).im⟩ : Point Rational) ∧
      Opposite.position (⟨(Equator.arcImage.target.curve.point time).re,
        (Equator.arcImage.target.curve.point time).im⟩ : Point Rational) =
        position ((preparations.get 0).chartPoint time)) ∧
    Circle.Source.program.Admits (coefficient 0) ∧
    Circle.Source.program.Admits (fun time =>
      (⟨RationalForm.value scaled.forms (data 0 time).image
        (Point.Vector.transform (data 0 time).jacobian ((preparations.get 0).chartTangent time)), 0⟩ :
          Canonical)) ∧
    (∀ (orientation time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      RationalForm.coefficient scaled.forms Equator.arcImage.target.curve Equator.arcImage.differential time *
        (⟨orientation, 0⟩ : Canonical) =
      (⟨orientation * RationalForm.value scaled.forms (data 0 time).image
        (Point.Vector.transform (data 0 time).jacobian ((preparations.get 0).chartTangent time)), 0⟩ :
          Canonical)) := by
  have actual := Metric.Connection.Scaled.FrameChange.Source.Bank.target_of_composition
    Equator.arcImage chart_transition Opposite.chart
    (fun time _ _ => inside 0 time) (fun time _ _ => overlap 0 time)
    Equator.arcSourceFirst.val Equator.arcSourceFirst.property
    Equator.arcTargetFirst.val Equator.arcTargetFirst.property
    Transition.expressions scaled.forms (composed Transition.map scaled.forms)
    (composed_original Transition.map scaled.forms)
    (fun time _ _ => curve_defined 0 time)
    (fun point _ component => scaled.forms_defined point (metric_admitted point)
      (densityFactor.density_defined point (metric_admitted point)) component)
    (fun time _ _ => Transition.admitted _ (boundaries.arc_overlap 0 time))
    (fun time _ _ => data 0 time) Circle.Source.program image_composition_admitted
  refine ⟨actual.1, actual.2.1, ?_, actual.2.2.2⟩
  apply actual.2.2.1.congr
  intro time _ _
  rewrite [(data 0 time).image_eq, (data 0 time).jacobian_eq]
  rfl

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic (IrreducibleCertificate)
open Purelib.NumberTheory.SquareClass.Rational

/-- The existing parameter-three midpoint rotation retains the actual chord denominator and its exact factor. -/
private theorem cap_quadratic_denominator (time : Rational) :
    1 + 3 * (-(4 / 3 : Rational) * (time - 1 / 2) / 2) ^ 2 =
      (4 / 3 : Rational) * (time ^ 2 - time + 1) := by
  have parameter : -(4 / 3 : Rational) * (time - 1 / 2) / 2 =
      (1 / 3 : Rational) + (-2 / 3 : Rational) * time := by
    have expand (rate start time : Rational) : -rate * (time - start) / 2 =
        (-rate / 2) * time - (-rate / 2) * start := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rewrite [expand, show -(4 / 3 : Rational) / 2 = -2 / 3 by decide,
      show (-2 / 3 : Rational) * (1 / 2) = -((1 / 3 : Rational)) by decide]
    ring1
  have expand (first last time : Rational) :
      1 + 3 * (first + last * time) ^ 2 =
        (1 + 3 * first ^ 2) + (6 * first * last) * time + (3 * last ^ 2) * time ^ 2 := by ring1
  rewrite [parameter, expand,
    show (1 : Rational) + 3 * (1 / 3) ^ 2 = 4 / 3 by decide,
    show (6 : Rational) * (1 / 3) * (-2 / 3) = -(4 / 3) by decide,
    show (3 : Rational) * (-2 / 3) ^ 2 = 4 / 3 by decide]
  ring1

/-- The original parameter-three quadratic generator reads the same rational scalar as the actual chord connection. -/
private theorem cap_quadratic_rate (time : Rational) :
    (4 / 3 : Rational) / (1 + 3 * (-(4 / 3 : Rational) * (time - 1 / 2) / 2) ^ 2) =
      1 / (time ^ 2 - time + 1) := by
  have target : (1 : Rational) / (time ^ 2 - time + 1) = (time ^ 2 - time + 1)⁻¹ := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.one_mul _
  rewrite [cap_quadratic_denominator, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  have cancel := Fraction.Field.mul_inv_cancel (4 / 3 : Rational) (by decide)
  exact (show (4 / 3 : Rational) * ((4 / 3 : Rational)⁻¹ * (time ^ 2 - time + 1)⁻¹) =
    ((4 / 3 : Rational) * (4 / 3 : Rational)⁻¹) * (time ^ 2 - time + 1)⁻¹ by ring1).trans
      ((congrArg (fun factor : Rational => factor * (time ^ 2 - time + 1)⁻¹) cancel).trans
        ((Fraction.Field.one_mul _).trans target.symm))

/-- The supplied original quadratic jet solves the parameter-three equation with the actual chord coefficient.

This is an equation in the original parameter-three pair ring. Its norm,
jet and scalar coefficient remain separate from the physical Euclidean
parameter-one field and its original transport curves.
-/
private theorem cap_chord_quadratic_generator (quarter : Quadrant)
    (circle : (Circle.quadratic 3).Differential)
    (reference : (Step.Gram.rotation 3 (4 / 3) (1 / 2)).Differential) (time : Rational) :
    (⟨(reference.tangent time).re, (reference.tangent time).im⟩ : Pair Rational 3) =
      (⟨0, -(RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
        ((SideSources.capDifferentials quarter).get 2) time).re⟩ : Pair Rational 3) *
      ⟨((Step.Gram.rotation 3 (4 / 3) (1 / 2)).point time).re,
        ((Step.Gram.rotation 3 (4 / 3) (1 / 2)).point time).im⟩ := by
  have original := Step.Gram.rotation_tangent (by decide : (0 : Rational) < 3) circle
    (4 / 3) (1 / 2) reference time
  have coefficient := congrArg Canonical.re (cap_chord_connection quarter time)
  have denominator : (1 - time + time * time : Rational) = time ^ 2 - time + 1 := by ring1
  have coefficientValue : (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
      ((SideSources.capDifferentials quarter).get 2) time).re = 1 / (time ^ 2 - time + 1) :=
    coefficient.trans (congrArg (fun value : Rational => 1 / value) denominator)
  have negative : -(4 / 3 : Rational) / (1 + 3 * (-(4 / 3 : Rational) * (time - 1 / 2) / 2) ^ 2) =
      -(RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
        ((SideSources.capDifferentials quarter).get 2) time).re := by
    have move (rate denominator : Rational) : -rate / denominator = -(rate / denominator) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact (move _ _).trans ((congrArg Neg.neg (cap_quadratic_rate time)).trans
      (congrArg Neg.neg coefficientValue).symm)
  have realReading := congrArg Pair.re original
  have imaginaryReading := congrArg Pair.im original
  apply Pair.ext
  · exact realReading.trans (congrArg (fun rate : Rational =>
      0 * ((Step.Gram.rotation 3 (4 / 3) (1 / 2)).point time).re -
        3 * rate * ((Step.Gram.rotation 3 (4 / 3) (1 / 2)).point time).im) negative)
  · exact imaginaryReading.trans (congrArg (fun rate : Rational =>
      0 * ((Step.Gram.rotation 3 (4 / 3) (1 / 2)).point time).im +
        rate * ((Step.Gram.rotation 3 (4 / 3) (1 / 2)).point time).re) negative)

/-- The true descending connection denominator has this retained finite Gaussian coefficient table. -/
@[expose] public def capConnectionPolynomial : DensePolynomial Canonical :=
  ⟨[1, -1, 1]⟩

/-- Its original finite table evaluates at every Gaussian point without choosing a root or cancelling a pole. -/
private theorem capConnectionPolynomial_eval (point : Canonical) :
    capConnectionPolynomial.eval point = point * point - point + 1 := by
  change DensePolynomial.evalCoeffs point [1, -1, 1] = _
  dsimp only [DensePolynomial.evalCoeffs, List.foldl]
  ring1

/-- The same denominator table reads the unchanged original cap source connection coefficient. -/
private theorem capConnectionPolynomial_source (quarter : Quadrant) (time : Rational) :
    (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
      ((SideSources.capDifferentials quarter).get 2) time).re =
      1 / (capConnectionPolynomial.eval (⟨time, 0⟩ : Canonical)).re := by
  have coefficient := congrArg Canonical.re (cap_chord_connection quarter time)
  have table := congrArg Canonical.re (capConnectionPolynomial_eval (⟨time, 0⟩ : Canonical))
  have scalar : (1 - time + time * time : Rational) =
      (((⟨time, 0⟩ : Canonical) * ⟨time, 0⟩ - ⟨time, 0⟩ + 1).re) := by
    change 1 - time + time * time = time * time - 0 * 0 - time + 1
    ring1
  exact coefficient.trans (congrArg (fun denominator : Rational => 1 / denominator) (scalar.trans table.symm))

/-- A Gaussian root of the actual chord denominator would supply a forbidden rational square root of three.

The exact imaginary equation forces either a real root, excluded by the
positive completed-square identity, or real coordinate one half. The latter
case makes twice the imaginary coordinate square to three.
-/
private theorem capConnectionPolynomial_no_root (point : Canonical) :
    capConnectionPolynomial.eval point ≠ 0 := by
  have threeNotSquare := Nonsquare.square_ne_three
  intro root
  have value := (capConnectionPolynomial_eval point).symm.trans root
  have realEquation : point.re * point.re - point.im * point.im - point.re + 1 = 0 :=
    congrArg Canonical.re value
  have imaginaryEquation : point.re * point.im + point.im * point.re - point.im + 0 = 0 :=
    congrArg Canonical.im value
  by_cases imaginaryZero : point.im = 0
  · have realZero : point.re ^ 2 - point.re + 1 = 0 :=
      (show point.re ^ 2 - point.re + 1 =
        point.re * point.re - point.im * point.im - point.re + 1 by
          rewrite [imaginaryZero]
          ring1).trans realEquation
    have positive : 0 < (2 * point.re - 1) ^ 2 + 3 :=
      Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct _) (by decide)
    have zero : (2 * point.re - 1) ^ 2 + 3 = 0 :=
      (show (2 * point.re - 1) ^ 2 + 3 = 4 * (point.re ^ 2 - point.re + 1) by ring1).trans
        ((congrArg (fun value : Rational => 4 * value) realZero).trans (by decide))
    exact positive.ne zero.symm
  · have product : (2 * point.re - 1) * point.im = 0 :=
      (show (2 * point.re - 1) * point.im =
        point.re * point.im + point.im * point.re - point.im + 0 by ring1).trans imaginaryEquation
    have realLinear : 2 * point.re - 1 = 0 :=
      Fraction.Field.mul_right_cancel_of_ne imaginaryZero
        (product.trans (show (0 : Rational) = 0 * point.im by ring1))
    have square : (2 * point.im) ^ 2 = 3 := by
      calc
        _ = (2 * point.re - 1) ^ 2 -
            4 * (point.re * point.re - point.im * point.im - point.re + 1) + 3 := by ring1
        _ = 3 := by
          rewrite [realLinear, realEquation]
          ring1
    exact threeNotSquare _ square

/-- The original rational parameter-change constructor cannot identify this parameter-three norm with Euclidean one. -/
private theorem cap_parameter_three_one (change : Pair.ParameterMap Rational 3 1) : False := by
  have square : change.factor ^ 2 = (3 : Rational) :=
    (show change.factor ^ 2 = change.factor * change.factor * 1 by ring1).trans change.parameter_eq.symm
  exact Nonsquare.square_ne_three _ square

/-- The same actual source denominator has the existing finite proper-divisor irreducibility certificate. -/
private theorem capConnectionPolynomial_irreducible :
    IrreducibleCertificate capConnectionPolynomial :=
  IrreducibleCertificate.ofQuadraticNoRoot
    capConnectionPolynomial (by decide) capConnectionPolynomial_no_root

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The saved chart-composition point is the original opposite native arc at its genuine nonlinear time. -/
private theorem image_composition_point (time : Rational) (lower : 0 ≤ time) :
    Equator.arcImage.target.curve.point time =
      (boundaries.curve (Quadrant.reflected 0) 1).point (Circle.reverseQuarter time) := by
  have reading := Equator.arcImage.target.point time
    (Equator.arcImage.result_defined time (curve_defined 0 time) (chart_domain 0 time))
  rewrite [Equator.arcImage.result_eval time (curve_defined 0 time) (chart_domain 0 time),
    (point_tangent 0 time lower).1] at reading
  exact reading

/-- Both independently retained arc Differentials satisfy the true signed nonlinear seam jet.

The actual guarded composition and its original first banks derive the
target jet. The existing formal chart/parameter identity reads it against
the original reflected native arc; no scalar source identity is used.
-/
private theorem image_composition_tangent (time : Rational) (lower : 0 ≤ time) :
    Equator.arcImage.differential.tangent time =
      (preparations.get (Quadrant.reflected 0)).differential.tangent (Circle.reverseQuarter time) *
        (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) := by
  have jet := Equator.arcImage.tangent Transition.expressions.first Transition.expressions.first_eq
    Equator.arcSourceFirst.val Equator.arcSourceFirst.property
    Equator.arcTargetFirst.val Equator.arcTargetFirst.property
    time (curve_defined 0 time) (chart_domain 0 time)
  have native := (point_tangent 0 time lower).2
  rewrite [Transition.expressions.jacobian_eq] at native
  have actual := jet.trans native
  have real (factor first second : Rational) : factor * first = first * factor - second * 0 := by ring1
  have imag (factor first second : Rational) : factor * second = first * 0 + second * factor := by ring1
  apply Canonical.ext
  · apply (congrArg Point.x actual).trans
    rewrite [Basic.mul_re]
    exact real _ _ _
  · apply (congrArg Point.y actual).trans
    rewrite [Basic.mul_im]
    exact imag _ _ _

/-- The same native and saved composition observations cancel through their actual nonlinear curve geometry.

Both original observation tuples and their independent controllers remain
unchanged. The shared source operation derives its coefficient chain from
the real point and signed-jet laws, with the old finite parameter bounds.
The original nonzero frame-window correction is a separate retained source.
-/
private def image_composition_cancellation :
    Equivalence.NamedEquivalent (CoherentNamed.add SideSources.arcHead Phase.Readings.kernelHead).name
      (CoherentNamed.Coherence.exact 0).name := by
  have actual := Metric.Connection.Scaled.FrameChange.Source.reparameterized_output_zero
    (forms := scaled.forms)
    (firstDifferential := (preparations.get (Quadrant.reflected 0)).differential)
    (lastDifferential := Equator.arcImage.differential)
    (source := SideSources.arcProgram) (target := Phase.Readings.kernelProgram)
    (sourceAdmitted := PhysicalSources.face_arc_admitted (Cells.oppositeFace (Quadrant.reflected 0)))
    (targetAdmitted := image_composition_admitted)
    (map := Circle.reverseQuarter) (tangent := fun time => -2 / (1 + time) ^ 2)
    (initial := Circle.reverseQuarter_endpoints.1) (terminal := Circle.reverseQuarter_endpoints.2)
    (inside := fun time lower upper => Circle.reverseQuarter_bounds time lower upper)
    (_firstDefined := fun time _ _ => curve_defined _ _)
    (_lastDefined := fun time _ _ => Equator.arcImage.defined time (curve_defined 0 time) (chart_domain 0 time))
    (_formsDefined := fun time _ _ component => scaled.forms_defined _ (metric_admitted _)
      (densityFactor.density_defined _ (metric_admitted _)) component)
    (point := fun time lower _ => image_composition_point time lower)
    (velocity := fun time lower _ => image_composition_tangent time lower)
    (tangentBound := 4) (displacementBound := 4) (remainderBound := 4)
    (tangentNonnegative := by decide) (remainderNonnegative := by decide)
    (tangent_le := Circle.reverseQuarter_tangent_bound) (displacement := Circle.reverseQuarter_displacement_bound)
    (remainder := Circle.reverseQuarter_remainder_bound)
    (sourceObservation := Descending.arcObservation) (targetObservation := Descending.kernelObservation)
  rewrite [Descending.observations_original.1,
    Descending.observations_original.2.2.2.1] at actual
  exact actual

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Every nonzero Gaussian rational quotient has a nonzero exact residual for the original cap chord equation.

The original completed Euclidean result reduces the supplied numerator and
denominator. Finite irreducible multiplicity descent would force the nonzero
imaginary generator to be a real integer multiple of the same real quadratic
derivative, which is impossible. No root extension or parallel field is assumed.
-/
private theorem cap_rational_residual_nonzero
    (numerator denominator : CoefficientPolynomial)
    (numeratorNonzero : numerator.isZero = false) (denominatorNonzero : denominator.isZero = false)
    (result : Dense.GCD.BezoutResult numerator denominator) :
    (capConnectionPolynomial * (GCD.derivative numerator * denominator - numerator * GCD.derivative denominator) -
      DensePolynomial.scale (⟨0, -1⟩ : Canonical) (numerator * denominator)).isZero = false := by
  let residual := capConnectionPolynomial *
    (GCD.derivative numerator * denominator - numerator * GCD.derivative denominator) -
      DensePolynomial.scale (⟨0, -1⟩ : Canonical) (numerator * denominator)
  have nonzero (residual : CoefficientPolynomial)
      (impossible : residual.isZero = true → False) : residual.isZero = false := by
    cases observed : residual.isZero with
    | false => rfl
    | true => exact False.elim (impossible observed)
  apply nonzero residual
  intro zero
  obtain ⟨first, last, identity⟩ := capConnectionPolynomial_irreducible.quotient_logarithmic_difference_of_gcd
    (by decide) capConnectionPolynomial_no_root numerator denominator numeratorNonzero denominatorNonzero
      result (⟨0, -1⟩ : Canonical) zero
  have slope : (GCD.derivative capConnectionPolynomial).eval (0 : Canonical) = -1 := by decide
  have value := DensePolynomial.eval_eq_zero_of_isZero identity (0 : Canonical)
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_constant, DensePolynomial.eval_sub,
    DensePolynomial.eval_scale, DensePolynomial.eval_scale, slope] at value
  have naturalImaginary (number : Nat) : (((number : Canonical) * (-1 : Canonical)).im) = 0 := by
    rewrite [Data.Gaussian.Basic.mul_im, Cast.natCast_im]
    change (number : Canonical).re * 0 + 0 * (-1 : Rational) = 0
    ring1
  have imaginary := congrArg Canonical.im value
  rewrite [Data.Gaussian.Basic.sub_im, Data.Gaussian.Basic.sub_im,
    naturalImaginary, naturalImaginary] at imaginary
  have contradiction : (-1 : Rational) ≠ 0 := by decide
  apply contradiction
  exact (show (-1 : Rational) = -1 - (0 - 0) by ring1).trans imaginary

/-- A cap equation failure retains the same curve, formal derivative and both actual saved readings. -/
private def CapRationalCounterexample {curve : RationalCurve} (data : curve.Differential) (a b : Rational) :=
  Σ time : { time : Rational // a < time ∧ time < b ∧ curve.denominatorAt time ≠ 0 },
    { readings : Canonical × Canonical // readings.1 = curve.point time.val ∧
      readings.2 = data.tangent time.val ∧
      readings.2 ≠ ((⟨0, -1⟩ : Canonical) /
        capConnectionPolynomial.eval (Cast.Path.ofCoordinate time.val)) * readings.1 }

/-- A finite original interval scan certifies a denominator-safe failure of the same cap rational equation.

A supplied complete counterexample is adopted before any construction. The
missing branch retains its original residual and denominator product, scans
that finite polynomial once and saves the actual point and supplied formal
jet at the resulting strict interior parameter. It computes no new derivative.
-/
private def cap_rational_counterexample {curve : RationalCurve} (data : curve.Differential)
    (a b : Rational) (less : a < b)
    (numeratorNonzero : curve.numerator.isZero = false) (denominatorNonzero : curve.denominator.isZero = false)
    (result : Dense.GCD.BezoutResult curve.numerator curve.denominator)
    (cached : Option (CapRationalCounterexample data a b)) : CapRationalCounterexample data a b :=
  match cached with
  | some saved => saved
  | none =>
    let residual := capConnectionPolynomial *
      (data.numeratorDerivative * curve.denominator - curve.numerator * data.denominatorDerivative) -
        DensePolynomial.scale (⟨0, -1⟩ : Canonical) (curve.numerator * curve.denominator)
    have residualNonzero : residual.isZero = false := by
      have numeratorOriginal : data.numeratorDerivative = GCD.derivative curve.numerator :=
        data.numeratorDerivative_eq
      have denominatorOriginal : data.denominatorDerivative = GCD.derivative curve.denominator :=
        data.denominatorDerivative_eq
      dsimp only [residual]
      rewrite [numeratorOriginal, denominatorOriginal]
      exact cap_rational_residual_nonzero curve.numerator curve.denominator numeratorNonzero denominatorNonzero result
    let testPolynomial := curve.denominator * residual
    have testNonzero := DensePolynomial.isZero_mul_eq_false denominatorNonzero residualNonzero
    let time := NonzeroEvaluation.Interval.parameter testPolynomial testNonzero less
    have selected := NonzeroEvaluation.Interval.parameter_spec testPolynomial testNonzero less
    have testValue : curve.denominatorAt time * residual.eval (Cast.Path.ofCoordinate time) ≠ 0 := by
      change curve.denominator.eval (Cast.Path.ofCoordinate time) * residual.eval _ ≠ 0
      rewrite [← DensePolynomial.eval_mul]
      exact selected.1
    have defined : curve.denominatorAt time ≠ 0 := by
      intro zero
      apply testValue
      rewrite [zero, Basic.zero_mul]
      rfl
    have residualValue : residual.eval (Cast.Path.ofCoordinate time) ≠ 0 := by
      intro zero
      apply testValue
      rewrite [zero, Basic.mul_zero]
      rfl
    have reading : residual.eval (Cast.Path.ofCoordinate time) =
        (capConnectionPolynomial.eval (Cast.Path.ofCoordinate time) * data.tangent time -
          (⟨0, -1⟩ : Canonical) * curve.point time) *
            (curve.denominatorAt time * curve.denominatorAt time) := by
      have jet := data.tangent_mul_denominator time defined
      have point := curve.numeratorAt_eq_point_mul_denominatorAt time defined
      dsimp only [residual]
      rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_scale,
        DensePolynomial.eval_mul]
      have scalar (base c n d dn dd value tangent : Canonical)
          (point : n = value * d) (jet : tangent * d = dn - value * dd) :
          base * (dn * d - n * dd) - c * (n * d) = (base * tangent - c * value) * (d * d) := by
        rewrite [point]
        calc
          _ = base * ((dn - value * dd) * d) - c * value * (d * d) := by ring1
          _ = base * ((tangent * d) * d) - c * value * (d * d) :=
            congrArg (fun coefficient : Canonical => base * (coefficient * d) - c * value * (d * d)) jet.symm
          _ = _ := by ring1
      exact scalar _ _ _ _ _ _ _ _ point jet
    have failure : data.tangent time ≠
        ((⟨0, -1⟩ : Canonical) / capConnectionPolynomial.eval (Cast.Path.ofCoordinate time)) * curve.point time := by
      intro equation
      apply residualValue
      have cancel := ExplicitField.div_mul_cancel (⟨0, -1⟩ : Canonical) (capConnectionPolynomial_no_root
        (Cast.Path.ofCoordinate time))
      have defect : capConnectionPolynomial.eval (Cast.Path.ofCoordinate time) * data.tangent time -
          (⟨0, -1⟩ : Canonical) * curve.point time = 0 := by
        rewrite [equation]
        calc
          _ = (((⟨0, -1⟩ : Canonical) / capConnectionPolynomial.eval (Cast.Path.ofCoordinate time)) *
              capConnectionPolynomial.eval (Cast.Path.ofCoordinate time)) * curve.point time -
                (⟨0, -1⟩ : Canonical) * curve.point time := by ring1
          _ = 0 := by rewrite [cancel]; ring1
      exact reading.trans ((congrArg (fun value : Canonical => value *
        (curve.denominatorAt time * curve.denominatorAt time)) defect).trans (Basic.zero_mul _))
    let value := curve.point time
    let tangent := data.tangent time
    ⟨⟨time, selected.2.1, selected.2.2, defined⟩, ⟨⟨value, tangent⟩, rfl, rfl, failure⟩⟩

/-- A supplied complete cap counterexample returns unchanged before the finite failure factory. -/
private theorem cap_rational_counterexample_saved {curve : RationalCurve} (data : curve.Differential)
    (a b : Rational) (less : a < b)
    (numeratorNonzero : curve.numerator.isZero = false) (denominatorNonzero : curve.denominator.isZero = false)
    (result : Dense.GCD.BezoutResult curve.numerator curve.denominator)
    (saved : CapRationalCounterexample data a b) :
    cap_rational_counterexample data a b less numeratorNonzero denominatorNonzero result (some saved) = saved := by rfl

/-- The same saved cap rotation and formal jet supply an actual finite rational-equation counterexample.

Its original initial reading and true denominator domain establish both
nonzero polynomial inputs. The supplied completed Euclidean result and any
complete saved counterexample remain operands; no physical field, rotation,
derivative, programme or observation is rebuilt.
-/
private def cap_step_rational_counterexample (quarter : Quadrant) (step : CapStep quarter 2)
    (a b : Rational) (less : a < b)
    (result : Dense.GCD.BezoutResult step.2.rotation.numerator step.2.rotation.denominator)
    (cached : Option (CapRationalCounterexample step.2.rotationDifferential a b)) :
    CapRationalCounterexample step.2.rotationDifferential a b :=
  match cached with
  | some saved => saved
  | none => by
    have defined : step.2.rotation.denominatorAt 0 ≠ 0 := by
      have original := congrArg (fun curve : RationalCurve => curve.denominatorAt 0) step.2.rotation_eq
      exact Eq.mpr (congrArg (fun value : Canonical => value ≠ 0) original) (Step.rotation_defined _ _ _)
    have initial : step.2.rotation.point 0 = 1 :=
      (congrArg (fun curve : RationalCurve => curve.point 0) step.2.rotation_eq).trans (Step.rotation_initial _ _)
    have numeratorReading := (step.2.rotation.numeratorAt_eq_point_mul_denominatorAt 0 defined).trans
      ((congrArg (fun value : Canonical => value * step.2.rotation.denominatorAt 0) initial).trans
        (Data.Gaussian.Basic.one_mul _))
    have numeratorNonzero : step.2.rotation.numeratorAt 0 ≠ 0 :=
      Eq.mpr (congrArg (fun value : Canonical => value ≠ 0) numeratorReading) defined
    exact cap_rational_counterexample step.2.rotationDifferential a b less
      (DensePolynomial.isZero_false_of_eval_ne numeratorNonzero) (DensePolynomial.isZero_false_of_eval_ne defined)
        result none

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (Composition)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.Reference.Curved
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

attribute [local irreducible] curveMaps imageSources imageMaps curvePartials imagePartials imageFirst imageSecond
attribute [local irreducible] preparations boundaries

/-- One original quarter retains its actual chart-composition and both independent first-bank caches. -/
private def ArcImage (quarter : Quadrant) : Type :=
  Σ image : Composition (preparations.get quarter) Transition.map,
    Gates.Partials image.coordinates.val × Gates.Partials image.actual.1

/-- Adopt the old map, clearing and realization with the two supplied quotient-view caches. -/
private def arcImageOfCaches (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    Composition (preparations.get quarter) Transition.map :=
  Composition.ofCaches (preparations.get quarter) Transition.map
    ⟨curveMaps quarter, curve_original quarter⟩ (imageSources.get quarter)
    ⟨imageMaps quarter, MapRealization.ofCaches Transition.map (curveMaps quarter) (imageSources.get quarter)
      (imageMaps quarter) (image_realization quarter 0) (image_realization quarter 1)⟩ horizontal differential

/-- The whole adopted composition retains every original source, clearing, map and supplied curve-view operand. -/
private theorem arcImageOfCaches_original (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    arcImageOfCaches quarter horizontal differential =
      (⟨⟨curveMaps quarter, curve_original quarter⟩, imageSources.get quarter,
        ⟨imageMaps quarter, MapRealization.ofCaches Transition.map (curveMaps quarter) (imageSources.get quarter)
          (imageMaps quarter) (image_realization quarter 0) (image_realization quarter 1)⟩,
        horizontal, differential⟩ : Composition (preparations.get quarter) Transition.map) :=
  Composition.ofCaches_original _ _ _ _ _ _ _

/-- The adopted composition keeps the complete original source-map operand. -/
private theorem arcImageOfCaches_source (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    (arcImageOfCaches quarter horizontal differential).coordinates.val = curveMaps quarter := by
  have original := arcImageOfCaches_original quarter horizontal differential
  exact congrArg (fun value : Composition (preparations.get quarter) Transition.map => value.coordinates.val) original

/-- The adopted composition keeps the complete original guarded image-map operand. -/
private theorem arcImageOfCaches_target (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    (arcImageOfCaches quarter horizontal differential).actual.1 = imageMaps quarter := by
  have original := arcImageOfCaches_original quarter horizontal differential
  exact congrArg (fun value : Composition (preparations.get quarter) Transition.map => value.actual.1) original

/-- The original clearing and both supplied quotient-view caches are retained as whole fields. -/
private theorem arcImageOfCaches_fields (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    HEq (arcImageOfCaches quarter horizontal differential).clearing (imageSources.get quarter) ∧
      HEq (arcImageOfCaches quarter horizontal differential).target horizontal ∧
      HEq (arcImageOfCaches quarter horizontal differential).differential differential := by
  have original := arcImageOfCaches_original quarter horizontal differential
  have fields := congrArg (fun value : Composition (preparations.get quarter) Transition.map =>
    HEq value.clearing (imageSources.get quarter) ∧ HEq value.target horizontal ∧
      HEq value.differential differential) original
  exact Eq.mpr fields ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The original cached source first bank differentiates the same adopted source-map owner. -/
private theorem arcImageOfCaches_sourceFirst (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    RationalMap.FirstDerivatives.Equations
      (arcImageOfCaches quarter horizontal differential).coordinates.val (curvePartials quarter) :=
  Eq.mpr (congrArg (fun map : RationalMap =>
    RationalMap.FirstDerivatives.Equations map (curvePartials quarter))
      (arcImageOfCaches_source quarter horizontal differential)) (curve_partial_equations quarter)

/-- The original cached image first bank differentiates the same adopted guarded map owner. -/
private theorem arcImageOfCaches_targetFirst (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential) :
    RationalMap.FirstDerivatives.Equations
      (arcImageOfCaches quarter horizontal differential).actual.1 (imagePartials quarter) :=
  Eq.mpr (congrArg (fun map : RationalMap =>
    RationalMap.FirstDerivatives.Equations map (imagePartials quarter))
      (arcImageOfCaches_target quarter horizontal differential)) (image_partial_equations quarter)

/-- Adopt the two supplied curve-view caches and the two independently certified original first tables. -/
private def arcImageWithFirst (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential)
    (sourceFirst : RationalMap.FirstDerivatives.Equations
      (arcImageOfCaches quarter horizontal differential).coordinates.val (curvePartials quarter))
    (targetFirst : RationalMap.FirstDerivatives.Equations
      (arcImageOfCaches quarter horizontal differential).actual.1 (imagePartials quarter)) : ArcImage quarter :=
  ⟨arcImageOfCaches quarter horizontal differential,
    ⟨curvePartials quarter, sourceFirst⟩, ⟨imagePartials quarter, targetFirst⟩⟩

/-- The coupled-cache adopter returns the exact supplied image and both whole original first-bank views. -/
private theorem arcImageWithFirst_original (quarter : Quadrant)
    (horizontal : RationalMap.Horizontal (imageMaps quarter) 0) (differential : horizontal.curve.Differential)
    (sourceFirst : RationalMap.FirstDerivatives.Equations
      (arcImageOfCaches quarter horizontal differential).coordinates.val (curvePartials quarter))
    (targetFirst : RationalMap.FirstDerivatives.Equations
      (arcImageOfCaches quarter horizontal differential).actual.1 (imagePartials quarter)) :
    arcImageWithFirst quarter horizontal differential sourceFirst targetFirst =
      (⟨arcImageOfCaches quarter horizontal differential,
        ⟨curvePartials quarter, sourceFirst⟩, ⟨imagePartials quarter, targetFirst⟩⟩ : ArcImage quarter) := by rfl

/-- Construct only the missing quotient view and Differential of one original nonzero-quarter guarded map. -/
private def otherArcImage (index : Fin 3) : ArcImage index.succ :=
  let horizontal := RationalMap.Horizontal.ofMap (imageMaps index.succ) 0
  let differential := Differential.ofCurve horizontal.curve
  arcImageWithFirst index.succ horizontal differential
    (arcImageOfCaches_sourceFirst index.succ horizontal differential)
    (arcImageOfCaches_targetFirst index.succ horizontal differential)

/-- The missing-view factory retains its sole Horizontal/Differential construction and saved first equations. -/
private theorem otherArcImage_original (index : Fin 3) :
    otherArcImage index =
      let horizontal := RationalMap.Horizontal.ofMap (imageMaps index.succ) 0
      let differential := Differential.ofCurve horizontal.curve
      arcImageWithFirst index.succ horizontal differential
        (arcImageOfCaches_sourceFirst index.succ horizontal differential)
        (arcImageOfCaches_targetFirst index.succ horizontal differential) := by rfl

/-- Both original derivative tables remain the exact supplied data of every missing-view entry. -/
private theorem otherArcImage_firsts (index : Fin 3) :
    (otherArcImage index).2.1.val = curvePartials index.succ ∧
      (otherArcImage index).2.2.val = imagePartials index.succ := ⟨rfl, rfl⟩

/-- The three genuinely missing curve views are retained in their original nonzero-quarter order. -/
private def otherArcImages : DependentVector (fun index : Fin 3 => ArcImage index.succ) :=
  .ofFn otherArcImage

/-- The complete four-quarter family adopts the old initial image and reads the three saved missing views. -/
private def arcImages : DependentVector ArcImage :=
  .ofFn fun quarter => Fin.cases
    (⟨Equator.arcImage, Equator.arcSourceFirst, Equator.arcTargetFirst⟩ : ArcImage 0)
    (fun index => otherArcImages.get index) quarter

/-- The initial occurrence adopts the complete original composition and both original first-bank values. -/
private theorem arcImages_zero : arcImages.get 0 =
    (⟨Equator.arcImage, Equator.arcSourceFirst, Equator.arcTargetFirst⟩ : ArcImage 0) :=
  DependentVector.ofFn_get _ _

/-- Every nonzero occurrence reads the same already retained missing view without running its builder again. -/
private theorem arcImages_succ (index : Fin 3) : arcImages.get index.succ = otherArcImages.get index :=
  DependentVector.ofFn_get _ _

/-- Each missing-view family entry retains its complete original constructor value. -/
private theorem otherArcImages_original (index : Fin 3) : otherArcImages.get index = otherArcImage index :=
  DependentVector.ofFn_get _ _

/-- Every actual saved image retains its genuine guarded quotient domain on the original arc. -/
private theorem arcImages_defined (quarter : Quadrant) (time : Rational) :
    (arcImages.get quarter).1.target.curve.denominatorAt time ≠ 0 :=
  (arcImages.get quarter).1.defined time (curve_defined quarter time) (chart_domain quarter time)

/-- All original quarters read the genuine opposite native arc point through their own saved chart composition. -/
private theorem arcImages_point (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (arcImages.get quarter).1.target.curve.point time =
      (boundaries.curve (Quadrant.reflected quarter) 1).point (Circle.reverseQuarter time) := by
  let image := (arcImages.get quarter).1
  have reading := image.target.point time
    (image.result_defined time (curve_defined quarter time) (chart_domain quarter time))
  rewrite [image.result_eval time (curve_defined quarter time) (chart_domain quarter time),
    (point_tangent quarter time lower).1] at reading
  exact reading

/-- The saved image lies in the original opposite disk chart and has the original source's physical position. -/
private theorem arcImages_physical (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    InDisk (⟨((arcImages.get quarter).1.target.curve.point time).re,
      ((arcImages.get quarter).1.target.curve.point time).im⟩ : Point Rational) ∧
      Opposite.position (⟨((arcImages.get quarter).1.target.curve.point time).re,
        ((arcImages.get quarter).1.target.curve.point time).im⟩ : Point Rational) =
        position ((preparations.get quarter).chartPoint time) := by
  rewrite [arcImages_point quarter time lower]
  exact (target_assignment quarter).1 time lower upper

/-- Every retained quarter has the original signed nonlinear native-arc jet through its own actual first banks. -/
private theorem arcImages_tangent (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (arcImages.get quarter).1.differential.tangent time =
      (preparations.get (Quadrant.reflected quarter)).differential.tangent (Circle.reverseQuarter time) *
        (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) := by
  let retained := arcImages.get quarter
  have jet := retained.1.tangent Transition.expressions.first Transition.expressions.first_eq
    retained.2.1.val retained.2.1.property retained.2.2.val retained.2.2.property
    time (curve_defined quarter time) (chart_domain quarter time)
  have native := (point_tangent quarter time lower).2
  rewrite [Transition.expressions.jacobian_eq] at native
  have actual := jet.trans native
  have real (factor first second : Rational) : factor * first = first * factor - second * 0 := by ring1
  have imag (factor first second : Rational) : factor * second = first * 0 + second * factor := by ring1
  apply Canonical.ext
  · apply (congrArg Point.x actual).trans
    rewrite [Basic.mul_re]
    exact real _ _ _
  · apply (congrArg Point.y actual).trans
    rewrite [Basic.mul_im]
    exact imag _ _ _

/-- Each retained image reads the same original pulled connection coefficient on its own source quarter. -/
private theorem arcImages_coefficient (quarter : Quadrant) (time : Rational) :
    RationalForm.coefficient scaled.forms (arcImages.get quarter).1.target.curve
      (arcImages.get quarter).1.differential time = coefficient quarter time :=
  RationalMap.pullbackForm_compositionCoefficient (arcImages.get quarter).1 Transition.expressions
    (arcImages.get quarter).2.1.val (arcImages.get quarter).2.1.property
    (arcImages.get quarter).2.2.val (arcImages.get quarter).2.2.property
    scaled.forms (composed Transition.map scaled.forms) (composed_original Transition.map scaled.forms)
    time (curve_defined quarter time)
    (chart_domain quarter time) (forms_defined quarter time)

/-- The same original kernel programme admits each quarter's own saved chart-image curve and Differential. -/
private theorem arcImages_admitted (quarter : Quadrant) : Circle.Source.program.Admits (fun time =>
    RationalForm.coefficient scaled.forms (arcImages.get quarter).1.target.curve
      (arcImages.get quarter).1.differential time) :=
  (admitted quarter).congr (fun time _ _ => (arcImages_coefficient quarter time).symm)

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- Every original physical source arc retains its actual image coefficient and original nonzero frame correction.

The nominal and constructed metric/connection chains already derive the
original chart-source addition. The saved image's genuine composition
coefficient identifies its same retained target operand. All quarters use
their own curve/Differential cache; no source balance, replacement programme
or cancellation of the frame correction is assumed.
-/
private theorem arcImages_source_addition (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    PhysicalSources.faceCoefficient (Cells.primaryFace quarter) time =
      RationalForm.coefficient scaled.forms (arcImages.get quarter).1.target.curve
        (arcImages.get quarter).1.differential time + Windows.coefficient quarter time :=
  (addition quarter time lower upper).trans
    (congrArg (fun target => target + Windows.coefficient quarter time)
      (arcImages_coefficient quarter time).symm)

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Factorization
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Connection.Transport
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The same retained cap quadratic supplies the actual reciprocal length curve. -/
@[expose] public def capLambdaCurve : RationalCurve :=
  ⟨DensePolynomial.constant 1, capConnectionPolynomial⟩

/-- Adopt a supplied length-curve formal jet before computing its genuinely missing derivative cache. -/
private def prepareCapLambdaDifferential (cached : Option capLambdaCurve.Differential) :
    capLambdaCurve.Differential :=
  match cached with
  | some original => original
  | none => RationalCurve.Differential.ofCurve capLambdaCurve

/-- The same cap polynomial has its real coefficient reading at the original physical time. -/
private theorem cap_polynomial_real (time : Rational) :
    capConnectionPolynomial.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨1 - time + time * time, 0⟩ : Canonical) := by
  rewrite [capConnectionPolynomial_eval]
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- The original real cap denominator never vanishes. -/
private theorem cap_polynomial_real_nonzero (time : Rational) : (1 - time + time * time) ≠ 0 := by
  intro zero
  apply capConnectionPolynomial_no_root (Gaussian.Cast.Path.ofCoordinate time)
  exact (cap_polynomial_real time).trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) zero)

/-- The retained reciprocal length curve preserves its actual original denominator domain. -/
private theorem capLambda_defined (time : Rational) : capLambdaCurve.denominatorAt time ≠ 0 :=
  capConnectionPolynomial_no_root _

/-- The reciprocal curve's value retains the same positive-signed real denominator without cancelling its domain. -/
private theorem capLambda_point (time : Rational) :
    capLambdaCurve.point time = (⟨1 / (1 - time + time * time), 0⟩ : Canonical) := by
  have original := capLambdaCurve.numeratorAt_eq_point_mul_denominatorAt time (capLambda_defined time)
  have numerator : capLambdaCurve.numeratorAt time = 1 := DensePolynomial.eval_constant _ _
  have denominator : capLambdaCurve.denominatorAt time = (⟨1 - time + time * time, 0⟩ : Canonical) :=
    cap_polynomial_real time
  rewrite [numerator] at original
  apply Gaussian.Field.mul_right_cancel_of_ne (capLambda_defined time)
  apply original.symm.trans
  rewrite [denominator]
  apply Canonical.ext
  · change (1 : Rational) = (1 / (1 - time + time * time)) * (1 - time + time * time) - 0 * 0
    exact (ExplicitField.div_mul_cancel 1 (cap_polynomial_real_nonzero time)).symm.trans
      (by ring1)
  · change (0 : Rational) = (1 / (1 - time + time * time)) * 0 + 0 * (1 - time + time * time)
    ring1

/-- The same literal quadratic has its original finite derivative table. -/
private theorem cap_polynomial_derivative : Derivative.derivative capConnectionPolynomial =
    (⟨[2, -1]⟩ : DensePolynomial Canonical) := by decide

/-- The actual supplied length Differential has the true quotient first jet of that same polynomial. -/
private theorem capLambda_tangent (data : capLambdaCurve.Differential) (time : Rational) :
    data.tangent time =
      (⟨-(2 * time - 1) / ((1 - time + time * time) * (1 - time + time * time)), 0⟩ : Canonical) := by
  have numeratorJet : data.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
    rewrite [data.numeratorDerivative_eq]
    rfl
  have denominatorJet : data.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨2 * time - 1, 0⟩ : Canonical) := by
    rewrite [data.denominatorDerivative_eq,
      show capLambdaCurve.denominator = capConnectionPolynomial from rfl, cap_polynomial_derivative]
    change DensePolynomial.evalCoeffs (Gaussian.Cast.Path.ofCoordinate time) [2, -1] = _
    dsimp only [DensePolynomial.evalCoeffs, List.foldl]
    apply Canonical.ext
    all_goals
      simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im,
        show (2 : Canonical).re = (2 : Rational) by decide, show (2 : Canonical).im = 0 by decide,
        show (-1 : Canonical).re = (-1 : Rational) by decide, show (-1 : Canonical).im = 0 by decide]
      ring1
  have jet := data.tangent_mul_denominator time (capLambda_defined time)
  rewrite [numeratorJet, denominatorJet, capLambda_point] at jet
  apply Gaussian.Field.mul_right_cancel_of_ne (capLambda_defined time)
  apply jet.trans
  have denominator : capLambdaCurve.denominatorAt time = (⟨1 - time + time * time, 0⟩ : Canonical) :=
    cap_polynomial_real time
  rewrite [denominator]
  have scalar (a b : Rational) (nonzero : a ≠ 0) :
      -(1 / a) * b = (-(b) / (a * a)) * a := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = -b * ((1 / a) * a) := by ring1
      _ = -b := by rewrite [ExplicitField.div_mul_cancel 1 nonzero]; ring1
      _ = _ := (ExplicitField.div_mul_cancel (-b) (Fraction.Field.mul_ne_zero_direct nonzero nonzero)).symm.trans
        (by ring1)
  apply Canonical.ext
  · change 0 - ((1 / (1 - time + time * time)) * (2 * time - 1) - 0 * 0) =
      (-(2 * time - 1) / ((1 - time + time * time) * (1 - time + time * time))) * (1 - time + time * time) - 0 * 0
    exact (show (0 - ((1 / (1 - time + time * time)) * (2 * time - 1) - 0 * 0) : Rational) =
      -(1 / (1 - time + time * time)) * (2 * time - 1) by ring1).trans
        ((scalar _ _ (cap_polynomial_real_nonzero time)).trans (by ring1))
  · change 0 - ((1 / (1 - time + time * time)) * 0 + 0 * (2 * time - 1)) =
      (-(2 * time - 1) / ((1 - time + time * time) * (1 - time + time * time))) * 0 + 0 * (1 - time + time * time)
    ring1

/-- The same original descending cap source retains its true signed affine velocity.

Both the reflected source Differential and the original chord derivative
remain the same cached operands. The genuine reversal gives the displayed
negative diagonal in its original quadrant frame.
-/
public theorem capStep_chord_velocity (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    (⟨(step.1.val.chartTangent time).x, (step.1.val.chartTangent time).y⟩ : Canonical) =
      Sector.base quarter * (⟨1, -1⟩ : Canonical) := by
  have source := congrArg (fun data => data.tangent time) (capStep_source quarter 2 step)
  have original := source.trans (SideSources.reversed_tangent quarter time)
  rewrite [chord_tangent] at original
  have negative : (⟨-1, 1⟩ : Canonical) = -(⟨1, -1⟩ : Canonical) := by decide
  exact original.trans (by rewrite [negative]; ring1)

/-- The same original source point is the actual retained quadrant times the directed diagonal. -/
public theorem capStep_chord_complex (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    (⟨(step.1.val.chartPoint time).x, (step.1.val.chartPoint time).y⟩ : Canonical) =
      Sector.base quarter * (⟨time, 1 - time⟩ : Canonical) := by
  have original := SideSources.reversed_point quarter time
  rewrite [chord_original, Line.segment_point, next_base] at original
  have scalar (base : Canonical) (time : Rational) :
      (⟨base.re + (1 - time) * ((base * (⟨0, 1⟩ : Canonical)).re - base.re),
        base.im + (1 - time) * ((base * (⟨0, 1⟩ : Canonical)).im - base.im)⟩ : Canonical) =
          base * (⟨time, 1 - time⟩ : Canonical) := by
    apply Canonical.ext
    all_goals simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1
  exact original.trans (scalar _ _)

/-- The actual source point and signed velocity have their original radial contraction. -/
private theorem capStep_chord_radial (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    (step.1.val.chartPoint time).x * (step.1.val.chartTangent time).x +
      (step.1.val.chartPoint time).y * (step.1.val.chartTangent time).y = 2 * time - 1 := by
  have point := capStep_chord_complex quarter step time
  have velocity := capStep_chord_velocity quarter step time
  have first := congrArg Canonical.re point
  have last := congrArg Canonical.im point
  have firstJet := congrArg Canonical.re velocity
  have lastJet := congrArg Canonical.im velocity
  have dot := congrArg₂ (fun first last : Rational => first + last)
    (congrArg₂ (fun first last : Rational => first * last) first firstJet)
    (congrArg₂ (fun first last : Rational => first * last) last lastJet)
  have unit : (Sector.base quarter).re * (Sector.base quarter).re +
      (Sector.base quarter).im * (Sector.base quarter).im = 1 := Quadrant.axis_radius quarter
  have scalar (a b t : Rational) (unit : a * a + b * b = 1) :
      (a * t - b * (1 - t)) * (a * 1 - b * (-1)) +
        (a * (1 - t) + b * t) * (a * (-1) + b * 1) = 2 * t - 1 := by
    calc
      _ = (a * a + b * b) * (2 * t - 1) := by ring1
      _ = _ := by rewrite [unit]; ring1
  have readback := scalar (Sector.base quarter).re (Sector.base quarter).im time unit
  exact dot.trans (by
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    exact readback)

/-- The original stereographic denominator retains its exact factor two on the same descending chord. -/
public theorem capStep_chord_denominator (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    denominator.eval (Point.environment (step.1.val.chartPoint time)) = 2 * (1 - time + time * time) := by
  rewrite [denominator_eval, capStep_chord_position]
  have radius := Quadrant.rotate_radius quarter (⟨time, 1 - time⟩ : Point Rational)
  calc
    _ = 1 + ((Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).x *
        (Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).x +
      (Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).y *
        (Quadrant.rotate quarter (⟨time, 1 - time⟩ : Point Rational)).y) := by ring1
    _ = 1 + (time * time + (1 - time) * (1 - time)) :=
      congrArg (fun value : Rational => 1 + value) radius
    _ = _ := by ring1

/-- The actual original positive metric length equals the same cached reciprocal curve. -/
public theorem capStep_chord_length (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) = 1 / (1 - time + time * time) := by
  rewrite [capLengthScale_eval, capStep_chord_denominator, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct]
  have scalar (a inverseTwo : Rational) (cancel : 2 * inverseTwo = (1 : Rational)) :
      2 * (inverseTwo * a) = 1 * a := by
    calc
      _ = (2 * inverseTwo) * a := by ring1
      _ = _ := congrArg (fun value : Rational => value * a) cancel
  exact scalar _ _ (Fraction.Field.mul_inv_cancel _ (by decide))

/-- The actual original metric-scale variation has the same true signed quotient derivative. -/
private theorem capStep_chord_variation (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational) :
    Conformal.Square.variation capLengthScale (step.1.val.chartPoint time) (step.1.val.chartTangent time) =
      -(2 * time - 1) / ((1 - time + time * time) * (1 - time + time * time)) := by
  dsimp only [Conformal.Square.variation]
  rewrite [capLengthScale_derivative, capLengthScale_derivative, capStep_chord_denominator,
    Fraction.Field.inv_mul_direct]
  change -4 * (step.1.val.chartPoint time).x *
      ((2 : Rational)⁻¹ * (1 - time + time * time)⁻¹) *
      ((2 : Rational)⁻¹ * (1 - time + time * time)⁻¹) * (step.1.val.chartTangent time).x +
    -4 * (step.1.val.chartPoint time).y *
      ((2 : Rational)⁻¹ * (1 - time + time * time)⁻¹) *
      ((2 : Rational)⁻¹ * (1 - time + time * time)⁻¹) * (step.1.val.chartTangent time).y = _
  have scalar (x y vx vy invA invTwo b : Rational) (coefficient : -4 * invTwo * invTwo = (-1 : Rational))
      (dot : x * vx + y * vy = b) :
      -4 * x * (invTwo * invA) * (invTwo * invA) * vx +
        -4 * y * (invTwo * invA) * (invTwo * invA) * vy = -b * invA * invA := by
    calc
      _ = (-4 * invTwo * invTwo) * (x * vx + y * vy) * invA * invA := by ring1
      _ = _ := by rewrite [coefficient, dot]; ring1
  have original := scalar (step.1.val.chartPoint time).x (step.1.val.chartPoint time).y
    (step.1.val.chartTangent time).x (step.1.val.chartTangent time).y
    (1 - time + time * time)⁻¹ (2 : Rational)⁻¹ (2 * time - 1)
    (by decide : (-4 : Rational) * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = -1)
    (capStep_chord_radial quarter step time)
  exact original.trans (by rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]; ring1)

/-- The same descending source form and saved connection retain the actual positive angular coefficient. -/
public theorem capStep_chord_angular (quarter : Quadrant) (step : CapStep quarter 2) (time : Rational)
    (numeric : CapPointValues step time) :
    (numeric.connection.along (step.1.val.chartTangent time)).c = 1 / (1 - time + time * time) := by
  have original := (cap_connection_value (step.1.val.chartPoint time) (step.1.val.chartTangent time) numeric).symm
  have coefficient : RationalForm.value scaled.forms (step.1.val.chartPoint time) (step.1.val.chartTangent time) =
      (RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 2)
        ((SideSources.capDifferentials quarter).get 2) time).re := by
    dsimp only [Prepared.chartPoint, Prepared.chartTangent, RationalForm.coefficient]
    rewrite [capStep_source quarter 2 step]
    rfl
  exact original.trans (coefficient.trans (congrArg Canonical.re (cap_chord_connection quarter time)))

/-- The same descending source and original density connection normalize an arbitrary saved physical quotient jet.

The source velocity is the genuine retained descending Differential. Both
scalar and physical domains remain explicit, and the supplied product cache
is transported only through its actual factory equation. The angular sign
is the original positive descending connection coefficient.
-/
private theorem cap_chord_normalized_jet (quarter : Quadrant) (step : CapStep quarter 2)
    (scalarDifferential : capLambdaCurve.Differential)
    (field : RationalCurve) (fieldDifferential : field.Differential)
    (product : RationalCurve) (productDifferential : product.Differential)
    (productOriginal : product = capLambdaCurve.mul field)
    (time : Rational) (fieldDefined : field.denominatorAt time ≠ 0) (numeric : CapPointValues step time) :
    let actual := numeric.connection.covariantDerivative (step.1.val.chartTangent time)
      ⟨(field.point time).re, (field.point time).im⟩
      ⟨(fieldDifferential.tangent time).re, (fieldDifferential.tangent time).im⟩
    (⟨capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) * actual.x,
      capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) * actual.y⟩ : Canonical) =
      productDifferential.tangent time +
        (⟨0, 1 / (1 - time + time * time)⟩ : Canonical) * product.point time := by
  have scalarValue := (capLambda_point time).trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (capStep_chord_length quarter step time).symm)
  have scalarJet := (capLambda_tangent scalarDifferential time).trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (capStep_chord_variation quarter step time).symm)
  have actual := Conformal.normalized_product_tangent numeric.connection (step.1.val.chartTangent time)
    capLambdaCurve field scalarDifferential fieldDifferential (productDifferential.cast productOriginal)
      time (capLambda_defined time) fieldDefined
      (capLengthScale.eval (Point.environment (step.1.val.chartPoint time)))
      (Conformal.Square.variation capLengthScale (step.1.val.chartPoint time) (step.1.val.chartTangent time))
      scalarValue scalarJet (capLengthScale_variation _ _)
  have productPoint := congrArg (fun curve : RationalCurve => curve.point time) productOriginal.symm
  rewrite [RationalCurve.Differential.cast_tangent, productPoint] at actual
  have angular := capStep_chord_angular quarter step time numeric
  exact actual.trans (congrArg (fun coefficient : Rational =>
    productDifferential.tangent time + (⟨0, coefficient⟩ : Canonical) * product.point time) angular)

/-- A genuine zero physical covariant derivative has the negative-imaginary normalized chord generator.

This is a consequence of the actual physical parallel equation at the
same retained point and first jet. It does not assert that a particular
coarse Cayley field is parallel or that either physical endpoint closes.
-/
private theorem cap_chord_parallel_normalized (quarter : Quadrant) (step : CapStep quarter 2)
    (scalarDifferential : capLambdaCurve.Differential)
    (field : RationalCurve) (fieldDifferential : field.Differential)
    (product : RationalCurve) (productDifferential : product.Differential)
    (productOriginal : product = capLambdaCurve.mul field)
    (time : Rational) (fieldDefined : field.denominatorAt time ≠ 0) (numeric : CapPointValues step time)
    (parallel : numeric.connection.covariantDerivative (step.1.val.chartTangent time)
      ⟨(field.point time).re, (field.point time).im⟩
      ⟨(fieldDifferential.tangent time).re, (fieldDifferential.tangent time).im⟩ = (⟨0, 0⟩ : Point _)) :
    productDifferential.tangent time = (⟨0, -(1 / (1 - time + time * time))⟩ : Canonical) * product.point time := by
  have actual := cap_chord_normalized_jet quarter step scalarDifferential field fieldDifferential
    product productDifferential productOriginal time fieldDefined numeric
  dsimp only at actual
  have zeroActual := congrArg (fun value : Point Rational =>
    (⟨capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) * value.x,
      capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) * value.y⟩ : Canonical)) parallel
  have zeroLeft : (⟨capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) * 0,
      capLengthScale.eval (Point.environment (step.1.val.chartPoint time)) * 0⟩ : Canonical) = 0 := by
    apply Canonical.ext
    all_goals change _ * (0 : Rational) = 0; ring1
  have sum := (zeroActual.trans zeroLeft).symm.trans actual
  have scalar (derivative value generator : Canonical) (zero : (0 : Canonical) = derivative + generator * value) :
      derivative = (-generator) * value := by
    calc
      _ = (derivative + generator * value) - generator * value := by ring1
      _ = 0 - generator * value := congrArg (fun total : Canonical => total - generator * value) zero.symm
      _ = _ := by ring1
  exact (scalar _ _ _ sum).trans (congrArg (fun generator : Canonical => generator * product.point time)
    (by apply Canonical.ext <;> rfl))

/-- The supplied normalization product retains the two genuine original denominator domains. -/
private theorem cap_normalized_defined (field product : RationalCurve)
    (productOriginal : product = capLambdaCurve.mul field) (time : Rational)
    (defined : field.denominatorAt time ≠ 0) : product.denominatorAt time ≠ 0 :=
  Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0) productOriginal)
    (RationalCurve.denominatorAt_mul_ne capLambdaCurve field time (capLambda_defined time) defined)

/-- Normalization preserves either actual unit-radius directed source endpoint without changing the field value. -/
private theorem cap_normalized_endpoint (field product : RationalCurve)
    (productOriginal : product = capLambdaCurve.mul field) (time : Rational)
    (defined : field.denominatorAt time ≠ 0) (endpoint : time = 0 ∨ time = 1) :
    product.point time = field.point time := by
  have factor : (1 / (1 - time + time * time) : Rational) = 1 := by
    rcases endpoint with rfl | rfl <;> decide
  have scalar : capLambdaCurve.point time = 1 := (capLambda_point time).trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) factor)
  have original := congrArg (fun curve : RationalCurve => curve.point time) productOriginal
  exact original.trans ((RationalCurve.point_mul capLambdaCurve field time (capLambda_defined time) defined).trans
    ((congrArg (fun value : Canonical => value * field.point time) scalar).trans (Gaussian.Basic.one_mul _)))

/-- Normalization preserves the same original initial value at the actual unit-radius source endpoint. -/
private theorem cap_normalized_initial (field product : RationalCurve)
    (productOriginal : product = capLambdaCurve.mul field) (defined : field.denominatorAt 0 ≠ 0) :
    product.point 0 = field.point 0 :=
  cap_normalized_endpoint field product productOriginal 0 defined (Or.inl rfl)

/-- The actual continued physical cap field keeps its original nontrivial initial prefix through normalization. -/
private theorem cap_continuation_normalized_initial (quarter : Quadrant) (cached : CapContinuation quarter)
    (product : RationalCurve) (productOriginal : product = capLambdaCurve.mul cached.continued) :
    product.point 0 = (⟨0, 1⟩ : Canonical) :=
  (cap_normalized_initial cached.continued product productOriginal (capContinuation_defined quarter cached 0)).trans
    ((capContinuation_meeting quarter cached).trans (capStep_arc_terminal quarter cached.arc))

/-- Both actual normalized continuation endpoints keep their original open physical field readings. -/
private theorem cap_continuation_normalized_endpoints (quarter : Quadrant) (cached : CapContinuation quarter)
    (product : RationalCurve) (productOriginal : product = capLambdaCurve.mul cached.continued) :
    product.point 0 = (⟨0, 1⟩ : Canonical) ∧ product.point 1 = (⟨4 / 5, 3 / 5⟩ : Canonical) := by
  constructor
  · exact cap_continuation_normalized_initial quarter cached product productOriginal
  · exact (cap_normalized_endpoint cached.continued product productOriginal 1
      (capContinuation_defined quarter cached 1) (Or.inr rfl)).trans (capContinuation_terminal quarter cached)

/-- A complete supplied reciprocal-length Differential is returned unchanged. -/
private theorem prepareCapLambdaDifferential_saved (saved : capLambdaCurve.Differential) :
    prepareCapLambdaDifferential (some saved) = saved := by rfl

/-- The reciprocal-length factory computes only its missing original quotient Differential. -/
private theorem prepareCapLambdaDifferential_original (cached : Option capLambdaCurve.Differential) :
    prepareCapLambdaDifferential cached =
      match cached with
      | some original => original
      | none => RationalCurve.Differential.ofCurve capLambdaCurve := by rfl

/-- Retain the genuinely missing scalar quotient Differential once for the actual cap normalization. -/
private def capLambdaDifferential : capLambdaCurve.Differential := prepareCapLambdaDifferential none

/-- The retained scalar jet comes from the same original optional-cache factory. -/
private theorem capLambdaDifferential_original : capLambdaDifferential = prepareCapLambdaDifferential none := by rfl

/-- Retain the actual normalized product of the same original continued physical cap field. -/
private def firstCapNormalizedCurve : RationalCurve := capLambdaCurve.mul firstCapTransport.continued

/-- The saved normalization product retains both original curve factors and their original order. -/
private theorem firstCapNormalizedCurve_original :
    firstCapNormalizedCurve = capLambdaCurve.mul firstCapTransport.continued := by rfl

/-- Multiplication by the exact scalar numerator preserves the original stored numerator derivative. -/
private theorem firstCapNormalizedNumerator_original : firstCapTransport.differential.numeratorDerivative =
    Derivative.derivative firstCapNormalizedCurve.numerator := by
  have identity : Identity.ProductIdentity firstCapTransport.continued.numerator
      (DensePolynomial.constant 1) firstCapTransport.continued.numerator := by
    apply Identity.factorizationOfCandidateEvals
    intro point _
    exact ((Gaussian.Basic.one_mul _).symm.trans
      (congrArg (fun value : Canonical => value * firstCapTransport.continued.numerator.eval point)
        (DensePolynomial.eval_constant 1 point).symm))
  have product : firstCapNormalizedCurve.numerator = firstCapTransport.continued.numerator.normalize :=
    (show firstCapNormalizedCurve.numerator =
      DensePolynomial.constant 1 * firstCapTransport.continued.numerator from rfl).trans
        (Identity.normalized_product identity).symm
  have derivative := congrArg Derivative.derivative product
  have normalized : Derivative.derivative firstCapTransport.continued.numerator.normalize =
      Derivative.derivative firstCapTransport.continued.numerator :=
    Dense.Derivative.derivative_normalize _
  exact firstCapTransport.differential.numeratorDerivative_eq.trans (derivative.trans normalized).symm

/-- Adopt the old numerator jet and compute only the new product's denominator derivative once. -/
private def firstCapNormalizedDifferential : firstCapNormalizedCurve.Differential :=
  ⟨firstCapTransport.differential.numeratorDerivative, firstCapNormalizedNumerator_original,
    Derivative.derivative firstCapNormalizedCurve.denominator, rfl⟩

/-- The retained product jet keeps its exact old numerator pointer and genuinely missing denominator factory. -/
private theorem firstCapNormalizedDifferential_original : firstCapNormalizedDifferential =
    (⟨firstCapTransport.differential.numeratorDerivative, firstCapNormalizedNumerator_original,
      Derivative.derivative firstCapNormalizedCurve.denominator, rfl⟩ :
        firstCapNormalizedCurve.Differential) := by rfl

/-- The actual retained normalized cap product reads the same old density connection and physical first jet. -/
private def FirstCapNormalizedJet (time : Rational) (numeric : CapPointValues firstCapTransport.chord time) : Prop :=
  let actual := numeric.connection.covariantDerivative (firstCapTransport.chord.1.val.chartTangent time)
    ⟨(firstCapTransport.continued.point time).re, (firstCapTransport.continued.point time).im⟩
    ⟨(firstCapTransport.differential.tangent time).re, (firstCapTransport.differential.tangent time).im⟩
  (⟨capLengthScale.eval (Point.environment (firstCapTransport.chord.1.val.chartPoint time)) * actual.x,
    capLengthScale.eval (Point.environment (firstCapTransport.chord.1.val.chartPoint time)) * actual.y⟩ : Canonical) =
      firstCapNormalizedDifferential.tangent time +
        (⟨0, 1 / (1 - time + time * time)⟩ : Canonical) * firstCapNormalizedCurve.point time

/-- The actual saved scalar and continued-field caches instantiate the same-source normalization identity. -/
private theorem firstCapNormalizedJet (time : Rational) (numeric : CapPointValues firstCapTransport.chord time) :
    FirstCapNormalizedJet time numeric :=
  cap_chord_normalized_jet 0 firstCapTransport.chord capLambdaDifferential
    firstCapTransport.continued firstCapTransport.differential
    firstCapNormalizedCurve firstCapNormalizedDifferential firstCapNormalizedCurve_original time
      (capContinuation_defined 0 firstCapTransport time) numeric

/-- The actual normalized product keeps both open original continuation endpoints. -/
private theorem firstCapNormalizedEndpoints :
    firstCapNormalizedCurve.point 0 = (⟨0, 1⟩ : Canonical) ∧
      firstCapNormalizedCurve.point 1 = (⟨4 / 5, 3 / 5⟩ : Canonical) :=
  cap_continuation_normalized_endpoints 0 firstCapTransport firstCapNormalizedCurve firstCapNormalizedCurve_original
end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection

/-- The normalized chord generator has the actual negative-imaginary quotient sign on its original domain. -/
private theorem cap_normalized_generator (time : Rational) :
    (⟨0, -1⟩ : Canonical) / capConnectionPolynomial.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨0, -(1 / (1 - time + time * time))⟩ : Canonical) := by
  apply Gaussian.Field.mul_right_cancel_of_ne (capConnectionPolynomial_no_root _)
  apply (ExplicitField.div_mul_cancel (⟨0, -1⟩ : Canonical) (capConnectionPolynomial_no_root _)).trans
  rewrite [cap_polynomial_real]
  apply Canonical.ext
  · change (0 : Rational) = 0 * (1 - time + time * time) - (-(1 / (1 - time + time * time))) * 0
    ring1
  · change (-1 : Rational) = 0 * 0 + (-(1 / (1 - time + time * time))) * (1 - time + time * time)
    have cancel := ExplicitField.div_mul_cancel (1 : Rational) (cap_polynomial_real_nonzero time)
    exact (congrArg (fun value : Rational => -value) cancel.symm).trans (by ring1)

/-- A genuine normalization-product denominator witness retains the original physical denominator witness. -/
private theorem cap_field_defined_of_normalized (field product : RationalCurve)
    (productOriginal : product = capLambdaCurve.mul field) (time : Rational)
    (defined : product.denominatorAt time ≠ 0) : field.denominatorAt time ≠ 0 := by
  intro zero
  apply defined
  exact (congrArg (fun curve : RationalCurve => curve.denominatorAt time) productOriginal).trans
    ((RationalCurve.denominatorAt_mul capLambdaCurve field time).trans
      ((congrArg (fun value : Canonical => capLambdaCurve.denominatorAt time * value) zero).trans
        (Gaussian.Basic.mul_zero _)))

/-- Nonzero original initial data and its actual domain certify both normalized coefficient tables as nonzero.

The same product curve retains the original physical initial value because
its scalar factor equals one at that genuine directed endpoint. No initial
phase, field normalization or physical parallel equation is imposed.
-/
private theorem cap_normalized_polynomials_nonzero (field product : RationalCurve)
    (productOriginal : product = capLambdaCurve.mul field)
    (defined : field.denominatorAt 0 ≠ 0) (initialNonzero : field.point 0 ≠ 0) :
    product.numerator.isZero = false ∧ product.denominator.isZero = false := by
  have productDefined := cap_normalized_defined field product productOriginal 0 defined
  have productInitial := cap_normalized_initial field product productOriginal defined
  have valueNonzero : product.point 0 ≠ 0 := by
    intro zero
    exact initialNonzero (productInitial.symm.trans zero)
  have numerator := product.numeratorAt_eq_point_mul_denominatorAt 0 productDefined
  have numeratorNonzero : product.numeratorAt 0 ≠ 0 := by
    intro zero
    exact Gaussian.Field.mul_ne_zero_direct valueNonzero productDefined (numerator.symm.trans zero)
  exact ⟨DensePolynomial.isZero_false_of_eval_ne numeratorNonzero,
    DensePolynomial.isZero_false_of_eval_ne productDefined⟩

/-- The saved normalized failure is a genuine nonzero physical covariant derivative on the same descending source.

The original source preparation, scalar/field/product formal jets and
factory equation remain operands. Its saved parameter, both denominator
domains and actual point/tangent readings are used unchanged. The metric
is the original conformal density with its same numeric connection data.
-/
private theorem cap_chord_physical_failure (quarter : Quadrant) (step : CapStep quarter 2)
    (scalarDifferential : capLambdaCurve.Differential)
    (field : RationalCurve) (fieldDifferential : field.Differential)
    (product : RationalCurve) (productDifferential : product.Differential)
    (productOriginal : product = capLambdaCurve.mul field) (a b : Rational)
    (failure : CapRationalCounterexample productDifferential a b)
    (numeric : CapPointValues step failure.1.val) :
    numeric.connection.covariantDerivative (step.1.val.chartTangent failure.1.val)
      ⟨(field.point failure.1.val).re, (field.point failure.1.val).im⟩
      ⟨(fieldDifferential.tangent failure.1.val).re, (fieldDifferential.tangent failure.1.val).im⟩ ≠
        (⟨0, 0⟩ : Point Rational) := by
  have defined := cap_field_defined_of_normalized field product productOriginal failure.1.val
    failure.1.property.2.2
  intro zero
  have actual := cap_chord_parallel_normalized quarter step scalarDifferential field fieldDifferential
    product productDifferential productOriginal failure.1.val defined numeric zero
  have generator := congrArg (fun coefficient : Canonical => coefficient * product.point failure.1.val)
    (cap_normalized_generator failure.1.val).symm
  have value := congrArg (fun value : Canonical =>
    ((⟨0, -1⟩ : Canonical) / capConnectionPolynomial.eval
      (Gaussian.Cast.Path.ofCoordinate failure.1.val)) * value) failure.2.property.1.symm
  exact failure.2.property.2.2 (failure.2.property.2.1.trans (actual.trans (generator.trans value)))

/-- The same actual continuing initial value certifies both normalized coefficient tables as nonzero. -/
private theorem firstCapNormalizedPolynomialsNonzero :
    firstCapNormalizedCurve.numerator.isZero = false ∧ firstCapNormalizedCurve.denominator.isZero = false := by
  have initial : firstCapTransport.continued.point 0 = (⟨0, 1⟩ : Canonical) :=
    (capContinuation_meeting 0 firstCapTransport).trans (capStep_arc_terminal 0 firstCapTransport.arc)
  have initialNonzero : firstCapTransport.continued.point 0 ≠ 0 := by
    intro zero
    have nonzero : (⟨0, 1⟩ : Canonical) ≠ 0 := by decide
    exact nonzero (initial.symm.trans zero)
  exact cap_normalized_polynomials_nonzero firstCapTransport.continued firstCapNormalizedCurve
    firstCapNormalizedCurve_original (capContinuation_defined 0 firstCapTransport 0) initialNonzero

/-- Retain one actual normalized rational-equation failure with the original continuing cap initial value.

The supplied original Euclidean result and any complete saved failure are
consumed by the existing finite quotient factory. The same original physical
initial value is i, so both normalized polynomial inputs are nonzero; no
zero-exclusion, closure or parallel solution is invented.
-/
private def firstCapPhysicalCounterexample (a b : Rational) (less : a < b)
    (result : Dense.GCD.BezoutResult firstCapNormalizedCurve.numerator firstCapNormalizedCurve.denominator)
    (cached : Option (CapRationalCounterexample firstCapNormalizedDifferential a b)) :
    CapRationalCounterexample firstCapNormalizedDifferential a b :=
  cap_rational_counterexample firstCapNormalizedDifferential a b less firstCapNormalizedPolynomialsNonzero.1
    firstCapNormalizedPolynomialsNonzero.2 result cached

/-- The complete actual factory adopts the original quotient counterexample operation and supplied cache. -/
private theorem firstCapPhysicalCounterexample_original (a b : Rational) (less : a < b)
    (result : Dense.GCD.BezoutResult firstCapNormalizedCurve.numerator firstCapNormalizedCurve.denominator)
    (cached : Option (CapRationalCounterexample firstCapNormalizedDifferential a b)) :
    firstCapPhysicalCounterexample a b less result cached =
      cap_rational_counterexample firstCapNormalizedDifferential a b less firstCapNormalizedPolynomialsNonzero.1
        firstCapNormalizedPolynomialsNonzero.2 result cached := by rfl

/-- A complete original normalized failure is adopted without a new polynomial scan. -/
private theorem firstCapPhysicalCounterexample_saved (a b : Rational) (less : a < b)
    (result : Dense.GCD.BezoutResult firstCapNormalizedCurve.numerator firstCapNormalizedCurve.denominator)
    (saved : CapRationalCounterexample firstCapNormalizedDifferential a b) :
    firstCapPhysicalCounterexample a b less result (some saved) = saved := by rfl

/-- The actual saved normalized failure reads a nonzero original physical residual at that same saved time. -/
private theorem firstCapPhysicalCounterexample_residual (a b : Rational)
    (failure : CapRationalCounterexample firstCapNormalizedDifferential a b)
    (numeric : CapPointValues firstCapTransport.chord failure.1.val) :
    numeric.connection.covariantDerivative (firstCapTransport.chord.1.val.chartTangent failure.1.val)
      ⟨(firstCapTransport.continued.point failure.1.val).re, (firstCapTransport.continued.point failure.1.val).im⟩
      ⟨(firstCapTransport.differential.tangent failure.1.val).re,
        (firstCapTransport.differential.tangent failure.1.val).im⟩ ≠
        (⟨0, 0⟩ : Point Rational) :=
  cap_chord_physical_failure 0 firstCapTransport.chord capLambdaDifferential firstCapTransport.continued
    firstCapTransport.differential firstCapNormalizedCurve firstCapNormalizedDifferential
      firstCapNormalizedCurve_original a b failure numeric

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

attribute [local irreducible] curveMaps imageSources imageMaps curvePartials imagePartials imageFirst imageSecond
attribute [local irreducible] preparations boundaries arcImages parameterPartials

open Purelib.Geometry.Plane.Metric.Connection.Scaled

/-- Both original observation banks cancel through their actual saved curve and parameter first banks.

Each quarter uses its own retained arcImage and reflected native preparation.
The signed speed is read from the SAME cached rational parameter partial.
No programme, Observation, derivative bank or curve view is constructed.
-/
private def arcImages_nonlinear_pair (quarter : Quadrant) :
    Equivalence.NamedEquivalent (CoherentNamed.add SideSources.arcHead Phase.Readings.kernelHead).name
      (CoherentNamed.Coherence.exact 0).name := by
  have sourceAdmission : SideSources.arcProgram.Admits (fun time =>
      RationalForm.coefficient scaled.forms (boundaries.curve (Quadrant.reflected quarter) 1)
        (preparations.get (Quadrant.reflected quarter)).differential time) := by
    apply (PhysicalSources.face_arc_admitted (Cells.oppositeFace (Quadrant.reflected quarter))).congr
    intro time _ _
    change RationalForm.coefficient scaled.forms
      (Cells.boundaryCurve boundaries ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩)
      (Faces.faceDifferential ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩) time = _
    rewrite [Faces.arc_differential]
    change RationalForm.coefficient scaled.forms
      (boundaries.curve (Cells.quadrant (Cells.oppositeFace (Quadrant.reflected quarter))) 1)
      (preparations.get (Cells.quadrant (Cells.oppositeFace (Quadrant.reflected quarter)))).differential time = _
    rewrite [Cells.quadrant_opposite]
    rfl
  have actual := FrameChange.Source.reparameterized_output_zero
    (forms := scaled.forms)
    (firstDifferential := (preparations.get (Quadrant.reflected quarter)).differential)
    (lastDifferential := (arcImages.get quarter).1.differential)
    (source := SideSources.arcProgram) (target := Phase.Readings.kernelProgram)
    (sourceAdmitted := sourceAdmission)
    (targetAdmitted := arcImages_admitted quarter)
    (map := Circle.reverseQuarter)
    (tangent := fun time => ((parameterPartials.get 0).get 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    (initial := Circle.reverseQuarter_endpoints.1) (terminal := Circle.reverseQuarter_endpoints.2)
    (inside := fun time lower upper => Circle.reverseQuarter_bounds time lower upper)
    (_firstDefined := fun time _ _ => curve_defined _ _)
    (_lastDefined := fun time _ _ => arcImages_defined quarter time)
    (_formsDefined := fun time _ _ component => scaled.forms_defined _ (metric_admitted _)
      (densityFactor.density_defined _ (metric_admitted _)) component)
    (point := fun time lower _ => arcImages_point quarter time lower)
    (velocity := fun time lower _ => by
      rewrite [parameter_jet]
      exact arcImages_tangent quarter time lower)
    (tangentBound := 4) (displacementBound := 4) (remainderBound := 4)
    (tangentNonnegative := by decide) (remainderNonnegative := by decide)
    (tangent_le := fun time lower upper => by
      rewrite [parameter_jet]
      exact Circle.reverseQuarter_tangent_bound time lower upper)
    (displacement := Circle.reverseQuarter_displacement_bound)
    (remainder := fun x y xLower xUpper yLower yUpper => by
      rewrite [parameter_jet]
      exact Circle.reverseQuarter_remainder_bound x y xLower xUpper yLower yUpper)
    (sourceObservation := Descending.arcObservation) (targetObservation := Descending.kernelObservation)
  rewrite [Descending.observations_original.1,
    Descending.observations_original.2.2.2.1] at actual
  exact actual

/-- Genuine nonlinear physical cancellation preserves the original nonzero window output as the frame residual. -/
private def arcImages_frame_residual (quarter : Quadrant) :
    Equivalence.NamedEquivalent (CoherentNamed.add SideSources.arcHead SideSources.arcHead).name
      (Windows.Observations.outputs.get quarter).name := by
  let frame := Windows.Observations.outputs.get quarter
  have replaced := Congruence.coherentAdd_respects SideSources.arcHead SideSources.arcHead
    SideSources.arcHead (CoherentNamed.add Phase.Readings.kernelHead frame)
    (Equivalence.NamedEquivalent.refl _) (readings.get quarter)
  have regrouped := (Arithmetic.Add.coherentAdd_assoc SideSources.arcHead Phase.Readings.kernelHead frame).symm
  have cancelled := Congruence.coherentAdd_respects
    (CoherentNamed.add SideSources.arcHead Phase.Readings.kernelHead) (CoherentNamed.Coherence.exact 0)
    frame frame (arcImages_nonlinear_pair quarter) (Equivalence.NamedEquivalent.refl _)
  exact replaced.trans (regrouped.trans (cancelled.trans (Arithmetic.Add.coherentAdd_zero_left frame)))

/-- The residual source is pointwise nonzero on every original quarter, independently of seam cancellation. -/
private theorem arcImages_frame_residual_nonzero (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    PhysicalSources.faceCoefficient (Cells.primaryFace quarter) time -
      RationalForm.coefficient scaled.forms (arcImages.get quarter).1.target.curve
        (arcImages.get quarter).1.differential time ≠ 0 := by
  have source := arcImages_source_addition quarter time lower upper
  have residual : PhysicalSources.faceCoefficient (Cells.primaryFace quarter) time -
      RationalForm.coefficient scaled.forms (arcImages.get quarter).1.target.curve
        (arcImages.get quarter).1.differential time = Windows.coefficient quarter time := by
    rewrite [source]
    ring1
  intro zero
  exact PhysicalSources.frame_correction_nonzero quarter time lower upper (residual.symm.trans zero)

/-- The old source/area factor remains its complete original retained composition. -/
private theorem arcImages_area_windows : Descending.area_windows =
    PhysicalSources.area_side_meaning.trans
      (Descending.side_rows.trans Descending.window_reading) := Descending.area_windows_original

/-- Both independent old complete observations retain their actual cached controllers. -/
private theorem arcImages_observations_original : HEq Descending.arcObservation.comparison Descending.arcReading ∧
    HEq Descending.kernelObservation.comparison Descending.kernelReading :=
  ⟨Descending.observations_original.2.2.1, Descending.observations_original.2.2.2.2.2⟩

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source
