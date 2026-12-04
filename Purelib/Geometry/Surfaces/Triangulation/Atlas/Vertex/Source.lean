module

import Purelib.Topology.Surface.Triangulation.Preparation

import Purelib.Data.List.OfFn.Basic

public import Purelib.RationalFunctions.Curve.Turning.Frame.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex
public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Triangles.Metric.Sector.Observation.Parameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Tactic.Ring

/-!
# Original stationary corner sources in a common vertex chart

The original Column supplies its cached vertex isometry and native/common
rays. Actual local density and stationary-base caches derive the two
coframe readings. Finite interval identity reads the original affine ray
jets; both complete programme observations feed the existing source
comparison without rebuilding geometry, programmes or observer caches.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform displacement scale)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (MatrixImage)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- A finite proper-interval identity reads the true jet of the original supplied affine ray curve. -/
private theorem affine_jet {curve : RationalCurve} (differential : curve.Differential)
    (first last : Point Rational)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (values : ∀ time, 0 ≤ time → time ≤ 1 →
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) =
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational) =
      ⟨last.x - first.x, last.y - first.y⟩ := by
  let reference := Line.segment (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩
  let referenceDifferential := RationalCurve.Differential.ofCurve reference
  have jets := referenceDifferential.tangent_eq_of_interval differential 0 1 (by decide) (by
    intro parameter after before
    refine ⟨Line.segment_defined _ _ _, defined parameter after before, ?_⟩
    rewrite [Line.segment_point]
    exact Purelib.Data.Gaussian.Basic.ext (congrArg Point.x (values parameter after before))
      (congrArg Point.y (values parameter after before))) time
      (Line.segment_defined _ _ _) (defined time lower upper)
  have referenceJet := Line.segment_tangent (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩
    referenceDifferential time
  exact Point.ext (congrArg Canonical.re (jets.trans referenceJet))
    (congrArg Canonical.im (jets.trans referenceJet))

/-- The same local density and stationary base caches read the original coframe matrix and its zero variation. -/
private theorem stationary_coframe {metric : Field} {parameter : Rational}
    {density : RationalFunction 2} {domain : Point Rational → Prop}
    (factor : DeterminantFactor.On metric parameter density domain)
    (point : Point Rational) (admitted : metric.Admitted point) (inside : domain point)
    (data : Field.Differential metric point admitted)
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
    (densityOriginal : change.factor = density.eval (Point.environment point))
    (base : RationalMap) (horizontal : RationalMap.Horizontal base 0)
    (baseDifferential : horizontal.curve.Differential) (basePartials : RationalMap.FirstDerivatives)
    (baseEquations : RationalMap.FirstDerivatives.Equations base basePartials)
    (along : Matrix2 (RationalFunction 2))
    (alongOriginal : along = Matrix2.map
      (fun coefficient => coefficient.compose (Point.environment base))
      (DeterminantFactor.frameExpressions metric density))
    (time : Rational) (baseDefined : base.Defined (⟨time, 0⟩ : Point Rational))
    (baseValue : base.eval (⟨time, 0⟩ : Point Rational) = point)
    (baseStationary : baseDifferential.tangent time = 0) :
    Matrix2.RationalFunctions.Defined along (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) along = frame.map.matrix ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational))
        (Matrix2.map (RationalFunction.derivative 0) along) = ⟨0, 0, 0, 0⟩ := by
  let sample : Point Rational := ⟨time, 0⟩
  have coframeDefined := factor.frameExpressions_defined point admitted inside
  have coordinates (index : Fin 2) : (Point.environment base index).eval (Point.environment sample) =
      Point.environment point index :=
    (base.coordinate_eval sample index).symm.trans (congrArg (fun value => Point.environment value index) baseValue)
  have value := Matrix2.RationalFunctions.eval_compose (DeterminantFactor.frameExpressions metric density)
    (Point.environment base) (Point.environment sample) (Point.environment point)
    (base.coordinate_defined sample baseDefined) coordinates coframeDefined
  have actualFrame : Matrix2.RationalFunctions.eval (Point.environment point)
      (DeterminantFactor.frameExpressions metric density) = frame.map.matrix := by
    rewrite [frame.first_axis_matrix, densityOriginal]
    apply Matrix2.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · rfl
  have velocity := horizontal.tangent_of_partials baseDifferential basePartials baseEquations time baseDefined
  rewrite [baseStationary] at velocity
  have first := (congrArg Canonical.re velocity).symm
  have last := (congrArg Canonical.im velocity).symm
  rewrite [baseEquations 0 0, Point.environment_zero] at first
  rewrite [baseEquations 0 1, Point.environment_one] at last
  change (base.x.derivative 0).eval (Point.environment sample) = 0 at first
  change (base.y.derivative 0).eval (Point.environment sample) = 0 at last
  have derivative := Matrix2.RationalFunctions.derivative_eval_compose
    (DeterminantFactor.frameExpressions metric density) (Point.environment base)
    (Point.environment sample) (Point.environment point)
    (base.coordinate_defined sample baseDefined) coordinates coframeDefined 0
  rewrite [Point.environment_zero, Point.environment_one, first, last] at derivative
  rewrite [alongOriginal]
  refine ⟨Matrix2.RationalFunctions.defined_compose _ _ _ _
    (base.coordinate_defined sample baseDefined) coordinates coframeDefined, value.trans actualFrame, ?_⟩
  exact derivative.trans (by apply Matrix2.ext <;> dsimp only [Matrix2.add, Matrix2.scalarScale] <;> ring1)

/-- Whole stationary base values on a proper interval identify its original supplied zero quotient jet. -/
private theorem stationary_base (base : RationalMap) (horizontal : RationalMap.Horizontal base 0)
    (differential : horizontal.curve.Differential) (point : Point Rational)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → base.Defined (⟨time, 0⟩ : Point Rational))
    (values : ∀ time, 0 ≤ time → time ≤ 1 → base.eval (⟨time, 0⟩ : Point Rational) = point)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : differential.tangent time = 0 := by
  have actual := affine_jet differential point point
    (fun parameter after before => horizontal.defined parameter (defined parameter after before)) (by
      intro parameter after before
      have pointValue := horizontal.point parameter (defined parameter after before)
      have original : (⟨(horizontal.curve.point parameter).re,
          (horizontal.curve.point parameter).im⟩ : Point Rational) =
          base.eval (⟨parameter, 0⟩ : Point Rational) :=
        Point.ext (congrArg Canonical.re pointValue) (congrArg Canonical.im pointValue)
      exact (original.trans (values parameter after before)).trans (by apply Point.ext <;> ring1))
    time lower upper
  apply Purelib.Data.Gaussian.Basic.ext
  · change (differential.tangent time).re = 0
    exact (congrArg Point.x actual).trans (by ring1)
  · change (differential.tangent time).im = 0
    exact (congrArg Point.y actual).trans (by ring1)

section Column

open Purelib.Geometry
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Triangles
open Purelib.Topology.Polygon
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Data.Vector (DependentVector)

universe u

variable {Ambient : Type u} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : Purelib.Data.Vector FaceData faceCount} {vertices : Fin vertexCount → Ambient}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertexCount}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {maps : Occurrence owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Occurrence owner, (expressions corner).Admitted
    ((inputs corner.face).points corner.position)}
  {mapData : ∀ corner, RationalMap.Differential (expressions corner)
    ((inputs corner.face).points corner.position) (mapAdmitted corner)}
  {nativeMetrics : Occurrence owner → Field}
  {sourceAdmitted : ∀ corner : Occurrence owner, (nativeMetrics corner).Admitted
    ((inputs corner.face).points corner.position)}
  {sourceData : ∀ corner, Field.Differential (nativeMetrics corner)
    ((inputs corner.face).points corner.position) (sourceAdmitted corner)}
  {metrics : Fin vertexCount → Field}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner, Metric.Sector (sourceData corner).form}

/-- The actual original corner orientation excludes zero along its incoming-to-outgoing affine ray path. -/
private theorem corner_affine_nonzero {form : Gram Rational} {base first last : Point Rational}
    (corner : Metric.Corner form base first last) (time : Rational) :
    (⟨-corner.right.x + time * (corner.left.x + corner.right.x),
      -corner.right.y + time * (corner.left.y + corner.right.y)⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  have oriented := corner.oriented
  rewrite [corner.turn_eq] at oriented
  change 0 < Point.Determinant.positionDeterminant corner.left corner.right at oriented
  let matrix := Point.Vector.columns corner.left corner.right oriented.ne'
  have coordinateNonzero : (⟨time, time - 1⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    have first := congrArg Point.x zero
    have last := congrArg Point.y zero
    change time = 0 at first
    change time - 1 = 0 at last
    have impossible : (1 : Rational) = 0 := by
      calc
        1 = time - (time - 1) := by ring1
        _ = 0 := by rewrite [last, first]; ring1
    exact (by decide : (1 : Rational) ≠ 0) impossible
  have actual := Point.Vector.transform_nonzero matrix (⟨time, time - 1⟩ : Point Rational) coordinateNonzero
  have reading : transform matrix.matrix (⟨time, time - 1⟩ : Point Rational) =
      (⟨-corner.right.x + time * (corner.left.x + corner.right.x),
        -corner.right.y + time * (corner.left.y + corner.right.y)⟩ : Point Rational) := by
    dsimp only [matrix]
    rewrite [Point.Vector.columns_matrix]
    apply Point.ext <;> dsimp only [transform] <;> ring1
  exact reading ▸ actual

/-- The original Column ray equations identify actual affine positions and both independent retained curve jets. -/
private theorem column_rays {sourceCurve targetCurve : RationalCurve}
    (cached : Vertex.Column (points := fun corner => (inputs corner.face).points corner.position)
        (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    (code : Fin (faceCount * 3)) (first : Prepared sourceCurve 0 1) (last : Prepared targetCurve 0 1)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → sourceCurve.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → targetCurve.denominatorAt time ≠ 0)
    (sourceValues : ∀ time, 0 ≤ time → time ≤ 1 → first.chartPoint time =
      ⟨-(native (Occurrence.ofCode owner code)).corner.right.x + time *
          ((native (Occurrence.ofCode owner code)).corner.left.x +
            (native (Occurrence.ofCode owner code)).corner.right.x),
        -(native (Occurrence.ofCode owner code)).corner.right.y + time *
          ((native (Occurrence.ofCode owner code)).corner.left.y +
            (native (Occurrence.ofCode owner code)).corner.right.y)⟩)
    (targetValues : ∀ time, 0 ≤ time → time ≤ 1 → last.chartPoint time =
      ⟨-(cached.sectors.get code).corner.right.x + time *
          ((cached.sectors.get code).corner.left.x + (cached.sectors.get code).corner.right.x),
        -(cached.sectors.get code).corner.right.y + time *
          ((cached.sectors.get code).corner.left.y + (cached.sectors.get code).corner.right.y)⟩)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    last.chartPoint time = transform (mapData (Occurrence.ofCode owner code)).jacobian (first.chartPoint time) ∧
      last.chartTangent time = transform (mapData (Occurrence.ofCode owner code)).jacobian
        (first.chartTangent time) ∧ first.chartPoint time ≠ ⟨0, 0⟩ := by
  let sourceCorner := (native (Occurrence.ofCode owner code)).corner
  let targetCorner := (cached.sectors.get code).corner
  have sourceRay := affine_jet first.differential ⟨-sourceCorner.right.x, -sourceCorner.right.y⟩
    sourceCorner.left sourceDefined (by
      intro parameter after before
      exact (sourceValues parameter after before).trans (by apply Point.ext <;> dsimp only [sourceCorner] <;> ring1))
    time lower upper
  have targetRay := affine_jet last.differential ⟨-targetCorner.right.x, -targetCorner.right.y⟩
    targetCorner.left targetDefined (by
      intro parameter after before
      exact (targetValues parameter after before).trans (by apply Point.ext <;> dsimp only [targetCorner] <;> ring1))
    time lower upper
  refine ⟨?_, ?_, ?_⟩
  · rewrite [sourceValues time lower upper, targetValues time lower upper, cached.left_ray code, cached.right_ray code]
    apply Point.ext <;> dsimp only [transform] <;> ring1
  · change (⟨(last.differential.tangent time).re, (last.differential.tangent time).im⟩ : Point Rational) = _
    change (⟨(last.differential.tangent time).re, (last.differential.tangent time).im⟩ : Point Rational) =
      transform _ (⟨(first.differential.tangent time).re, (first.differential.tangent time).im⟩ : Point Rational)
    rewrite [targetRay, sourceRay]
    dsimp only [sourceCorner, targetCorner]
    rewrite [cached.left_ray code, cached.right_ray code]
    apply Point.ext <;> dsimp only [transform] <;> ring1
  · rewrite [sourceValues time lower upper]
    exact corner_affine_nonzero sourceCorner time

/-- Two original native/common corner occurrences assign the same actual stationary exterior source.

The Column's cached vertex isometry and its two exact ray equations derive
both affine-ray jets. The original base maps and their own Differentials
derive stationarity on the genuine interval; local density certificates
supply only the actual admitted vertex values. Both image preparations,
programmes, admissions and complete Observations remain the supplied ones.
-/
def stationary_sources {sourceCurve targetCurve : RationalCurve} {parameter : Rational}
    (cached : Vertex.Column (points := fun corner => (inputs corner.face).points corner.position)
        (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    (code : Fin (faceCount * 3)) (parameterPositive : 0 < parameter)
    (first : Prepared sourceCurve 0 1) (last : Prepared targetCurve 0 1)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → sourceCurve.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → targetCurve.denominatorAt time ≠ 0)
    (sourceValues : ∀ time, 0 ≤ time → time ≤ 1 → first.chartPoint time =
      ⟨-(native (Occurrence.ofCode owner code)).corner.right.x + time *
          ((native (Occurrence.ofCode owner code)).corner.left.x +
            (native (Occurrence.ofCode owner code)).corner.right.x),
        -(native (Occurrence.ofCode owner code)).corner.right.y + time *
          ((native (Occurrence.ofCode owner code)).corner.left.y +
            (native (Occurrence.ofCode owner code)).corner.right.y)⟩)
    (targetValues : ∀ time, 0 ≤ time → time ≤ 1 → last.chartPoint time =
      ⟨-(cached.sectors.get code).corner.right.x + time *
          ((cached.sectors.get code).corner.left.x + (cached.sectors.get code).corner.right.x),
        -(cached.sectors.get code).corner.right.y + time *
          ((cached.sectors.get code).corner.left.y + (cached.sectors.get code).corner.right.y)⟩)
    (sourceDensity targetDensity : RationalFunction 2) (sourceDomain targetDomain : Point Rational → Prop)
    (sourceFactor : DeterminantFactor.On (nativeMetrics (Occurrence.ofCode owner code))
      parameter sourceDensity sourceDomain)
    (targetFactor : DeterminantFactor.On (metrics (Occurrence.ofCode owner code).vertex)
      parameter targetDensity targetDomain)
    (sourceInside : sourceDomain ((inputs (Occurrence.ofCode owner code).face).points
      (Occurrence.ofCode owner code).position))
    (targetInside : targetDomain (commonPoints (Occurrence.ofCode owner code).vertex))
    (sourceChange : Pair.ParameterMap Rational
      (sourceData (Occurrence.ofCode owner code)).form.determinant parameter)
    (targetChange : Pair.ParameterMap Rational
      (commonData (Occurrence.ofCode owner code).vertex).form.determinant parameter)
    (sourceFrame : Gram.Frame (sourceData (Occurrence.ofCode owner code)).form sourceChange
      (⟨1, 0⟩ : Point Rational))
    (targetFrame : Gram.Frame (commonData (Occurrence.ofCode owner code).vertex).form targetChange
      (⟨1, 0⟩ : Point Rational))
    (sourceDensityOriginal : sourceChange.factor = sourceDensity.eval (Point.environment
      ((inputs (Occurrence.ofCode owner code).face).points (Occurrence.ofCode owner code).position)))
    (targetDensityOriginal : targetChange.factor = targetDensity.eval
      (Point.environment (commonPoints (Occurrence.ofCode owner code).vertex)))
    (sourceBase targetBase : RationalMap)
    (sourceHorizontal : RationalMap.Horizontal sourceBase 0) (targetHorizontal : RationalMap.Horizontal targetBase 0)
    (sourceBaseDifferential : sourceHorizontal.curve.Differential)
    (targetBaseDifferential : targetHorizontal.curve.Differential)
    (sourceBasePartials targetBasePartials : RationalMap.FirstDerivatives)
    (sourceBaseEquations : RationalMap.FirstDerivatives.Equations sourceBase sourceBasePartials)
    (targetBaseEquations : RationalMap.FirstDerivatives.Equations targetBase targetBasePartials)
    (sourceBaseDefined : ∀ time, 0 ≤ time → time ≤ 1 → sourceBase.Defined (⟨time, 0⟩ : Point Rational))
    (targetBaseDefined : ∀ time, 0 ≤ time → time ≤ 1 → targetBase.Defined (⟨time, 0⟩ : Point Rational))
    (sourceBaseValues : ∀ time, 0 ≤ time → time ≤ 1 → sourceBase.eval (⟨time, 0⟩ : Point Rational) =
      (inputs (Occurrence.ofCode owner code).face).points (Occurrence.ofCode owner code).position)
    (targetBaseValues : ∀ time, 0 ≤ time → time ≤ 1 → targetBase.eval (⟨time, 0⟩ : Point Rational) =
      commonPoints (Occurrence.ofCode owner code).vertex)
    (sourceMatrix targetMatrix : Matrix2 (RationalFunction 2))
    (sourceMatrixOriginal : sourceMatrix = Matrix2.map
      (fun coefficient => coefficient.compose (Point.environment sourceBase))
      (DeterminantFactor.frameExpressions (nativeMetrics (Occurrence.ofCode owner code)) sourceDensity))
    (targetMatrixOriginal : targetMatrix = Matrix2.map
      (fun coefficient => coefficient.compose (Point.environment targetBase))
      (DeterminantFactor.frameExpressions (metrics (Occurrence.ofCode owner code).vertex) targetDensity))
    (sourceImage : MatrixImage first sourceMatrix) (targetImage : MatrixImage last targetMatrix)
    (sourceResult : Prepared sourceImage.2.1.curve 0 1) (targetResult : Prepared targetImage.2.1.curve 0 1)
    (sourcePartials targetPartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction sourceMatrix sourceImage.1.val) sourcePartials)
    (targetEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction targetMatrix targetImage.1.val) targetPartials)
    (sourceProgram targetProgram : RefinementProgram)
    (sourceProgramAdmitted : sourceProgram.Admits (sourceResult.turningCoefficient parameter))
    (targetProgramAdmitted : targetProgram.Admits (targetResult.turningCoefficient parameter))
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    NamedEquivalent sourceObservation.output.name targetObservation.output.name := by
  have sourcePositive : 0 < sourceChange.factor := by
    rewrite [sourceDensityOriginal]
    exact sourceFactor.density_positive _ (sourceAdmitted _) sourceInside
  have targetPositive : 0 < targetChange.factor := by
    rewrite [targetDensityOriginal]
    exact targetFactor.density_positive _ (commonAdmitted _) targetInside
  apply MatrixImage.isometry_output_equivalent_ofObservations first last sourceFrame targetFrame
    (mapData (Occurrence.ofCode owner code)).invertible (cached.changes.get code)
    parameterPositive sourcePositive targetPositive sourceImage targetImage sourceResult targetResult
    sourcePartials targetPartials sourceEquations targetEquations _
    sourceProgram targetProgram sourceProgramAdmitted targetProgramAdmitted sourceObservation targetObservation
  intro time lower upper
  have normalized : (0 : Rational) + (1 - 0) * time = time := by ring1
  dsimp only
  rewrite [normalized]
  have sourceJet := stationary_base sourceBase sourceHorizontal sourceBaseDifferential _
    sourceBaseDefined sourceBaseValues time lower upper
  have targetJet := stationary_base targetBase targetHorizontal targetBaseDifferential _
    targetBaseDefined targetBaseValues time lower upper
  have sourceReading := stationary_coframe sourceFactor _ _ sourceInside
    (sourceData (Occurrence.ofCode owner code)) sourceChange sourceFrame sourceDensityOriginal
    sourceBase sourceHorizontal sourceBaseDifferential sourceBasePartials sourceBaseEquations
    sourceMatrix sourceMatrixOriginal time (sourceBaseDefined time lower upper)
    (sourceBaseValues time lower upper) sourceJet
  have targetReading := stationary_coframe targetFactor _ _ targetInside
    (commonData (Occurrence.ofCode owner code).vertex) targetChange targetFrame targetDensityOriginal
    targetBase targetHorizontal targetBaseDifferential targetBasePartials targetBaseEquations
    targetMatrix targetMatrixOriginal time (targetBaseDefined time lower upper)
    (targetBaseValues time lower upper) targetJet
  have rays := column_rays cached code first last sourceDefined targetDefined sourceValues targetValues time lower upper
  exact ⟨sourceDefined time lower upper, targetDefined time lower upper, sourceReading.1, targetReading.1,
    sourceReading.2.1, targetReading.2.1, sourceReading.2.2, targetReading.2.2, rays⟩

section ClosedSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Diamond.Source
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder VertexLink)

variable
    (cached : Vertex.Column (points := fun corner => (inputs corner.face).points corner.position)
        (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (next : Fin order.corners.length → Fin order.corners.length)
    (nextOriginal : ∀ index : Fin order.corners.length, checked.predecessor (order.corners[index.val]'index.isLt) =
      some (order.corners[(next index).val]'(next index).isLt))
    (factors : Fin order.corners.length → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index : Fin order.corners.length,
      (cached.sector (order.corners[(next index).val]'(next index).isLt) (link.atVertex (next index))).corner.left =
        scale (factors index)
          (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Fin order.corners.length)
    (selectedInside :
      (cached.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains cut)
    (unique : ∀ index : Fin order.corners.length,
      (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains cut → index = selected)
    (nativeCanonical : ∀ index : Fin order.corners.length,
      Diamond.Source (sourceData (order.corners[index.val]'index.isLt)).form.determinant)
    (nativeWord : Fin order.corners.length → List RefinementProgram)
    (nativeComparison : ∀ index, RefinementProgram.OutputSumComparison (nativeWord index) (nativeCanonical index).word)
    (nativeOutputs : Fin order.corners.length → VectorData CoherentNamed 4)
    (nativePeriod : Fin order.corners.length → CoherentNamed × GeometricApproximation)
    (nativeDenominator : ∀ index, Division.Prepared (nativeComparison index).first)
    (nativeObserved : ∀ index : Fin order.corners.length,
      Metric.Sector.Observation (sourceData (order.corners[index.val]'index.isLt)).positive
        (native (order.corners[index.val]'index.isLt)) (nativeCanonical index)
        (nativeComparison index) (nativeOutputs index) (nativePeriod index) (nativeDenominator index))
    (canonical : Diamond.Source (commonData vertex).form.determinant)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    (observed : ∀ index : Fin order.corners.length,
      Metric.Sector.Observation (commonData vertex).positive
        (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index))
        canonical comparison outputs period denominator)
    (images : ∀ index : Fin order.corners.length,
      ParameterImages
        (cached.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index)).change.parameterMap
        (nativeCanonical index))
    (prefixes : ∀ index, ParameterImages.Prefix (images index) (nativeObserved index).source.arc)
    (quarterWord : List Plane.Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWords : Fin order.corners.length → List (Option Plane.Quadrant))
    (prefixWordsOriginal : ∀ index,
      prefixWords index = Endpoint.occurrences (nativeObserved index).source.arc.quadrant)
    (tails : TurnObservation.Tails canonical comparison outputs period denominator
      (fun index => (observed index).turn) (List.ofFn (fun index : Fin order.corners.length => index)))
    (diagonalForm : Gram Rational)
    (diagonal : diagonalForm.matrix = ⟨1, 0, 0, (commonData vertex).form.determinant⟩)
    (quarters : DependentVector fun entry : Plane.Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge (commonData vertex).form.determinant)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (whole commonWhole : CoherentNamed)
    (wholeOriginal : whole = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin order.corners.length => index)).map
        (fun index => (nativeObserved index).source.reading)))
    (commonWholeOriginal : commonWhole = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin order.corners.length => index)).map
        (fun index => (observed index).source.reading)))

/-- Original native sector sources around a genuine closed vertex have one normalized period.

The cached Column isometries and independently retained parameter-image
banks compare each native observation with its original common-chart
observation. Positive ray meetings and unique half-open cut coverage
supply the full lifted charge. The original finite motion and suffix
observations then read the retained whole; no source sum, winding or
vertex-source balance is assumed, and no programme or observation is rebuilt.
-/
def closed_sources :
    NamedEquivalent whole.name (CoherentNamed.Coherence.exact 1).name := by
  let word := List.ofFn (fun index : Fin order.corners.length => index)
  let nativeHeads := fun index => (nativeObserved index).source.reading
  let commonHeads := fun index => (observed index).source.reading
  let one := CoherentNamed.Coherence.exact 1
  have perCorner (index : Fin order.corners.length) :
      NamedEquivalent (nativeHeads index).name (CoherentNamed.mul one (commonHeads index)).name :=
    (Metric.Sector.Observation.isometry_parameter_reading_ofPrefix
      (cached.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index))
      (nativeObserved index) (observed index) (images index) (prefixes index)
      quarterWord quarterWordOriginal (prefixWords index) (prefixWordsOriginal index)).trans
        (Mul.coherentMul_one_left (commonHeads index)).symm
  have aligned := Additive.Sum.scaled_ofObservations commonHeads nativeHeads one perCorner
    word commonWhole whole commonWholeOriginal wholeOriginal
  have geometric := cached.closed_link link closed next nextOriginal factors factorPositive joined cut cutNonzero
    selected selectedInside unique
  have charge : Lifted.sum canonical.positive (fun index => (observed index).turn) word =
      Lifted.integerTurns canonical.positive 1 :=
    (Lifted.sum_congr canonical.positive word (fun index => (observed index).turn)
      (fun index => (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted
        (commonData vertex).positive) (fun index _ => (observed index).turn_eq)).trans geometric
  have common := TurnObservation.sum_integer_reading (fun index => (observed index).turn)
    (fun index => (observed index).source) word tails diagonalForm diagonal quarters periodProgram periodOriginal
    commonWhole commonWholeOriginal 1 charge
  exact aligned.trans ((Mul.coherentMul_one_left commonWhole).trans common)


/-- Original half-minus-exterior corner heads around a genuine closed vertex sum to their same retained period.

Each actual open programme Reading retains both endpoint observations,
its independent exterior scan and paid quotient. The original variable
positive clearing and frame derive the complete corner interpretation.
The cached Column isometries, common-chart coverage and finite source
composition then determine the whole. Both normalized folds, the physical
whole, programmes, observations, period units and half-unit are retained;
no vertex-source, whole-output or period balance is an input.
-/
def closed_physical_sources
    {physicalParameter : Rational} (physicalCanonical : Diamond.Source physicalParameter)
    {physicalWord : List RefinementProgram}
    (physicalComparison : RefinementProgram.OutputSumComparison physicalWord physicalCanonical.word)
    (physicalOutputs : VectorData CoherentNamed 4) (physicalPeriod : CoherentNamed × GeometricApproximation)
    (physicalDenominator : Division.Prepared physicalComparison.first)
    (changes : ∀ index : Fin order.corners.length, Pair.ParameterMap Rational
      (sourceData (order.corners[index.val]'index.isLt)).form.determinant physicalParameter)
    (changePositive : ∀ index, 0 < (changes index).factor)
    (axes : Fin order.corners.length → Point Rational)
    (frames : ∀ index, Gram.Frame (sourceData (order.corners[index.val]'index.isLt)).form
      (changes index) (axes index))
    (edges : Fin order.corners.length → PolynomialEdge)
    (scans : ∀ index, Path.Winding.Comparison (edges index) physicalParameter)
    (starts : ∀ index, (edges index).start = 0) (stops : ∀ index, (edges index).stop = 1)
    (clearings : Fin order.corners.length → Rational → Rational)
    (clearingPositive : ∀ index time, (scans index).interval.Contains time → 0 < clearings index time)
    (framedValues : ∀ index time, (scans index).interval.Contains time →
      Path.value (edges index) physicalParameter time =
      let first := transform (frames index).map.matrix (Point.Vector.opposite
        (native (order.corners[index.val]'index.isLt)).corner.right)
      let last := transform (frames index).map.matrix (native (order.corners[index.val]'index.isLt)).corner.left
      Pair.scale (clearings index time)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
    (first : ∀ index, TurnObservation physicalCanonical
      (Lifted.positiveTurn physicalCanonical.positive (scans index).traversal.initial.direction)
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (motion : ∀ index, TurnObservation physicalCanonical (scans index).traversal.turn
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (product : ∀ index, TurnObservation physicalCanonical
      (Lifted.compose (Lifted.positiveTurn physicalCanonical.positive (scans index).traversal.initial.direction)
        (scans index).traversal.turn) physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (corner : ∀ index, TurnObservation physicalCanonical
      (Lifted.transport (changes index) (changePositive index) physicalCanonical.positive
        ((native (order.corners[index.val]'index.isLt)).lifted
          (sourceData (order.corners[index.val]'index.isLt)).positive))
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (half : TurnObservation physicalCanonical (Lifted.halfTurn physicalCanonical.positive)
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (full : TurnObservation physicalCanonical (Lifted.integerTurns physicalCanonical.positive 1)
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (programs : Fin order.corners.length → RefinementProgram)
    (observations : ∀ index, (programs index).Observation)
    (quotients : ∀ index, Division.Prepared.Quotient (observations index).output physicalComparison.first)
    (readings : ∀ index, Endpoint.Reading (observations index).output (first index).endpoint.1
      (product index).endpoint.1 physicalPeriod.1 (scans index).traversal.crossings)
    (halfUnits : Fin order.corners.length → CoherentNamed) (heads : Fin order.corners.length → CoherentNamed)
    (twiceHalves : ∀ index, NamedEquivalent
      (CoherentNamed.add (halfUnits index) (halfUnits index)).name physicalPeriod.1.name)
    (headOriginal : ∀ index, heads index = Additive.subtractName (halfUnits index) (observations index).output)
    (physicalForm : Gram Rational) (physicalDiagonal : physicalForm.matrix = ⟨1, 0, 0, physicalParameter⟩)
    (physicalQuarters : DependentVector fun entry : Plane.Quadrant =>
      Path.Winding.Comparison (physicalCanonical.preparations.get entry).edge physicalParameter)
    (physicalPeriodProgram : CertifiedProgram.Program periodOperations)
    (physicalPeriodOriginal : physicalPeriodProgram = physicalCanonical.periodProgram)
    (physicalImages : ∀ index, ParameterImages (changes index) (nativeCanonical index))
    (physicalPrefixes : ∀ index,
      ParameterImages.Prefix (physicalImages index) (nativeObserved index).source.arc)
    (physicalWhole : CoherentNamed)
    (physicalWholeOriginal : physicalWhole = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin order.corners.length => index)).map heads)) :
    NamedEquivalent physicalWhole.name physicalPeriod.1.name := by
  have normalized := closed_sources cached link closed next nextOriginal factors factorPositive joined cut cutNonzero
    selected selectedInside unique nativeCanonical nativeWord nativeComparison nativeOutputs nativePeriod
    nativeDenominator nativeObserved canonical comparison outputs period denominator observed images prefixes
    quarterWord quarterWordOriginal prefixWords prefixWordsOriginal tails diagonalForm diagonal quarters
    periodProgram periodOriginal whole commonWhole wholeOriginal commonWholeOriginal
  have perCorner (index : Fin order.corners.length) : NamedEquivalent (heads index).name
      (CoherentNamed.mul physicalPeriod.1 (nativeObserved index).source.reading).name :=
    Metric.Sector.Observation.physical_corner (sourceData (order.corners[index.val]'index.isLt)).positive
      (native (order.corners[index.val]'index.isLt)) (changes index) (changePositive index)
      (axes index) (frames index) (scans index) (starts index) (stops index)
      (clearings index) (clearingPositive index) (framedValues index) (first index) (motion index) (product index)
      (corner index) half full (programs index) (observations index) (quotients index) (readings index)
      (halfUnits index) (heads index) (twiceHalves index)
      (headOriginal index) physicalForm physicalDiagonal physicalQuarters
      physicalPeriodProgram physicalPeriodOriginal (nativeObserved index)
      (physicalImages index) (physicalPrefixes index)
      quarterWord quarterWordOriginal (prefixWords index) (prefixWordsOriginal index)
  have scaled := Additive.Sum.scaled_ofObservations
    (fun index => (nativeObserved index).source.reading) heads physicalPeriod.1 perCorner
    (List.ofFn (fun index : Fin order.corners.length => index)) whole physicalWhole
    wholeOriginal physicalWholeOriginal
  exact scaled.trans ((Product.Congruence.coherentMul_respects physicalPeriod.1 physicalPeriod.1 whole
    (CoherentNamed.Coherence.exact 1) (NamedEquivalent.refl _) normalized).trans
      (Mul.coherentMul_one_right physicalPeriod.1))

end ClosedSources

section OpenSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Diamond.Source
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder VertexLink)

variable
    (cached : Vertex.Column (points := fun corner => (inputs corner.face).points corner.position)
        (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order)
    {count : Nat} (items : Fin (count + 1) → Fin order.corners.length)
    (wordOriginal : List.ofFn items = (List.ofFn (fun index : Fin order.corners.length => index)).reverse)
    (factors : Fin count → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index : Fin count,
      (cached.sector (order.corners[(items index.succ).val]'(items index.succ).isLt)
        (link.atVertex (items index.succ))).corner.left =
      scale (factors index)
        (cached.sector (order.corners[(items index.castSucc).val]'(items index.castSucc).isLt)
          (link.atVertex (items index.castSucc))).corner.right)
    (selected : Fin order.corners.length) (selectedMember : selected ∈ List.ofFn items)
    (selectedInside :
      (cached.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains
        (cached.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left)
    (unique : ∀ index ∈ List.ofFn items,
      (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains
        (cached.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left →
          index = selected)
    (nativeCanonical : ∀ index : Fin order.corners.length,
      Diamond.Source (sourceData (order.corners[index.val]'index.isLt)).form.determinant)
    (nativeWord : Fin order.corners.length → List RefinementProgram)
    (nativeComparison : ∀ index, RefinementProgram.OutputSumComparison (nativeWord index) (nativeCanonical index).word)
    (nativeOutputs : Fin order.corners.length → VectorData CoherentNamed 4)
    (nativePeriod : Fin order.corners.length → CoherentNamed × GeometricApproximation)
    (nativeDenominator : ∀ index, Division.Prepared (nativeComparison index).first)
    (nativeObserved : ∀ index : Fin order.corners.length,
      Metric.Sector.Observation (sourceData (order.corners[index.val]'index.isLt)).positive
        (native (order.corners[index.val]'index.isLt)) (nativeCanonical index)
        (nativeComparison index) (nativeOutputs index) (nativePeriod index) (nativeDenominator index))
    (canonical : Diamond.Source (commonData vertex).form.determinant)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    (observed : ∀ index : Fin order.corners.length,
      Metric.Sector.Observation (commonData vertex).positive
        (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index))
        canonical comparison outputs period denominator)
    (images : ∀ index : Fin order.corners.length,
      ParameterImages
        (cached.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index)).change.parameterMap
        (nativeCanonical index))
    (prefixes : ∀ index, ParameterImages.Prefix (images index) (nativeObserved index).source.arc)
    (quarterWord : List Plane.Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWords : Fin order.corners.length → List (Option Plane.Quadrant))
    (prefixWordsOriginal : ∀ index,
      prefixWords index = Endpoint.occurrences (nativeObserved index).source.arc.quadrant)
    (tails : TurnObservation.Tails canonical comparison outputs period denominator
      (fun index => (observed index).turn) (List.ofFn (fun index : Fin order.corners.length => index)))
    (diagonalForm : Gram Rational)
    (diagonal : diagonalForm.matrix = ⟨1, 0, 0, (commonData vertex).form.determinant⟩)
    (quarters : DependentVector fun entry : Plane.Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge (commonData vertex).form.determinant)
    (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (whole commonWhole : CoherentNamed)
    (wholeOriginal : whole = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin order.corners.length => index)).map
        (fun index => (nativeObserved index).source.reading)))
    (commonWholeOriginal : commonWhole = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin order.corners.length => index)).map
        (fun index => (observed index).source.reading)))

variable
    (openingObservation : TurnObservation canonical (cached.opening link) comparison outputs period denominator)
    (zero : TurnObservation canonical (Lifted.zero canonical.positive) comparison outputs period denominator)

/-- Genuine native sources around an original open vertex read its actual complete boundary opening.

The same native/common sector observations and retained parameter-image
banks supply their local comparisons. The original open-fan law derives
its endpoint opening and computed full-turn correction. Genuine finite
source composition reads that signed lift while preserving the original
word, suffix observations and both whole heads; no boundary charge or
source equality is supplied.
-/
def open_sources :
    NamedEquivalent whole.name openingObservation.reading.name := by
  let word := List.ofFn (fun index : Fin order.corners.length => index)
  let nativeHeads := fun index => (nativeObserved index).source.reading
  let commonHeads := fun index => (observed index).source.reading
  let one := CoherentNamed.Coherence.exact 1
  have perCorner (index : Fin order.corners.length) :
      NamedEquivalent (nativeHeads index).name (CoherentNamed.mul one (commonHeads index)).name :=
    (Metric.Sector.Observation.isometry_parameter_reading_ofPrefix
      (cached.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index))
      (nativeObserved index) (observed index) (images index) (prefixes index)
      quarterWord quarterWordOriginal (prefixWords index) (prefixWordsOriginal index)).trans
        (Mul.coherentMul_one_left (commonHeads index)).symm
  have aligned := Additive.Sum.scaled_ofObservations commonHeads nativeHeads one perCorner
    word commonWhole whole commonWholeOriginal wholeOriginal
  have geometric := cached.open_link link items wordOriginal factors factorPositive joined
    selected selectedMember selectedInside unique
  have charge : Lifted.sum canonical.positive (fun index => (observed index).turn) word =
      cached.opening link :=
    (Lifted.sum_congr canonical.positive word (fun index => (observed index).turn)
      (fun index => (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted
        (commonData vertex).positive) (fun index _ => (observed index).turn_eq)).trans geometric
  let actual := (tails.get 0).cast charge
  let zeroMeaning := TurnObservation.zero_reading diagonalForm diagonal quarters periodProgram periodOriginal zero
  have actualMeaning := TurnObservation.equivalent diagonalForm diagonal quarters periodProgram periodOriginal
    actual openingObservation zero zeroMeaning rfl
  have endpoint : NamedEquivalent (tails.get 0).reading.name openingObservation.reading.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name openingObservation.reading.name)
      actualMeaning ((tails.get 0).cast_reading charge)
  have common := (TurnObservation.sumFromQuarters (fun index => (observed index).turn)
    (fun index => (observed index).source) word tails diagonalForm diagonal quarters periodProgram periodOriginal
    commonWhole commonWholeOriginal).trans endpoint
  exact aligned.trans ((Mul.coherentMul_one_left commonWhole).trans common)

/-- The actual half-minus-corner-whole boundary source retains its signed complete opening in the same period.

Original per-corner open Readings and variable-clearance frames derive the
physical whole from the same native sources. The original opening,
inverse, zero, half and complement observations derive the signed boundary
reading by source composition, including every computed complete-turn
correction. The half-unit and literal boundary subtraction retain their
original heads and twice-half controller; no half-turn opening, boundary
source equality or prescribed count is an input.
-/
def open_physical_sources
    {physicalParameter : Rational} (physicalCanonical : Diamond.Source physicalParameter)
    {physicalWord : List RefinementProgram}
    (physicalComparison : RefinementProgram.OutputSumComparison physicalWord physicalCanonical.word)
    (physicalOutputs : VectorData CoherentNamed 4) (physicalPeriod : CoherentNamed × GeometricApproximation)
    (physicalDenominator : Division.Prepared physicalComparison.first)
    (changes : ∀ index : Fin order.corners.length, Pair.ParameterMap Rational
      (sourceData (order.corners[index.val]'index.isLt)).form.determinant physicalParameter)
    (changePositive : ∀ index, 0 < (changes index).factor)
    (axes : Fin order.corners.length → Point Rational)
    (frames : ∀ index, Gram.Frame (sourceData (order.corners[index.val]'index.isLt)).form
      (changes index) (axes index))
    (edges : Fin order.corners.length → PolynomialEdge)
    (scans : ∀ index, Path.Winding.Comparison (edges index) physicalParameter)
    (starts : ∀ index, (edges index).start = 0) (stops : ∀ index, (edges index).stop = 1)
    (clearings : Fin order.corners.length → Rational → Rational)
    (clearingPositive : ∀ index time, (scans index).interval.Contains time → 0 < clearings index time)
    (framedValues : ∀ index time, (scans index).interval.Contains time →
      Path.value (edges index) physicalParameter time =
      let first := transform (frames index).map.matrix (Point.Vector.opposite
        (native (order.corners[index.val]'index.isLt)).corner.right)
      let last := transform (frames index).map.matrix (native (order.corners[index.val]'index.isLt)).corner.left
      Pair.scale (clearings index time)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
    (first : ∀ index, TurnObservation physicalCanonical
      (Lifted.positiveTurn physicalCanonical.positive (scans index).traversal.initial.direction)
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (motion : ∀ index, TurnObservation physicalCanonical (scans index).traversal.turn
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (product : ∀ index, TurnObservation physicalCanonical
      (Lifted.compose (Lifted.positiveTurn physicalCanonical.positive (scans index).traversal.initial.direction)
        (scans index).traversal.turn) physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (corner : ∀ index, TurnObservation physicalCanonical
      (Lifted.transport (changes index) (changePositive index) physicalCanonical.positive
        ((native (order.corners[index.val]'index.isLt)).lifted
          (sourceData (order.corners[index.val]'index.isLt)).positive))
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (half : TurnObservation physicalCanonical (Lifted.halfTurn physicalCanonical.positive)
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (full : TurnObservation physicalCanonical (Lifted.integerTurns physicalCanonical.positive 1)
      physicalComparison physicalOutputs physicalPeriod physicalDenominator)
    (programs : Fin order.corners.length → RefinementProgram)
    (observations : ∀ index, (programs index).Observation)
    (quotients : ∀ index, Division.Prepared.Quotient (observations index).output physicalComparison.first)
    (readings : ∀ index, Endpoint.Reading (observations index).output (first index).endpoint.1
      (product index).endpoint.1 physicalPeriod.1 (scans index).traversal.crossings)
    (halfUnits : Fin order.corners.length → CoherentNamed) (heads : Fin order.corners.length → CoherentNamed)
    (twiceHalves : ∀ index, NamedEquivalent
      (CoherentNamed.add (halfUnits index) (halfUnits index)).name physicalPeriod.1.name)
    (headOriginal : ∀ index, heads index = Additive.subtractName (halfUnits index) (observations index).output)
    (halfUnit : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name physicalPeriod.1.name)
    (physicalForm : Gram Rational) (physicalDiagonal : physicalForm.matrix = ⟨1, 0, 0, physicalParameter⟩)
    (physicalQuarters : DependentVector fun entry : Plane.Quadrant =>
      Path.Winding.Comparison (physicalCanonical.preparations.get entry).edge physicalParameter)
    (physicalPeriodProgram : CertifiedProgram.Program periodOperations)
    (physicalPeriodOriginal : physicalPeriodProgram = physicalCanonical.periodProgram)
    (physicalImages : ∀ index, ParameterImages (changes index) (nativeCanonical index))
    (physicalPrefixes : ∀ index,
      ParameterImages.Prefix (physicalImages index) (nativeObserved index).source.arc)
    (physicalWhole : CoherentNamed)
    (physicalWholeOriginal : physicalWhole = Additive.Sum.sumList
      ((List.ofFn (fun index : Fin order.corners.length => index)).map heads))
    (boundaryHalf : TurnObservation canonical (Lifted.halfTurn canonical.positive)
      comparison outputs period denominator)
    (boundaryFull : TurnObservation canonical (Lifted.integerTurns canonical.positive 1)
      comparison outputs period denominator)
    (negativeOpening : TurnObservation canonical (cached.opening link).inverse comparison outputs period denominator)
    (boundary : TurnObservation canonical (Lifted.compose (Lifted.halfTurn canonical.positive)
      (cached.opening link).inverse) comparison outputs period denominator)
    (boundaryHead : CoherentNamed)
    (boundaryOriginal : boundaryHead = Additive.subtractName halfUnit physicalWhole) :
    NamedEquivalent boundaryHead.name (CoherentNamed.mul physicalPeriod.1 boundary.reading).name := by
  have normalized := open_sources cached link items wordOriginal factors factorPositive joined
    selected selectedMember selectedInside unique nativeCanonical nativeWord nativeComparison nativeOutputs nativePeriod
    nativeDenominator nativeObserved canonical comparison outputs period denominator observed images prefixes
    quarterWord quarterWordOriginal prefixWords prefixWordsOriginal tails diagonalForm diagonal quarters
    periodProgram periodOriginal whole commonWhole wholeOriginal commonWholeOriginal openingObservation zero
  have perCorner (index : Fin order.corners.length) : NamedEquivalent (heads index).name
      (CoherentNamed.mul physicalPeriod.1 (nativeObserved index).source.reading).name :=
    Metric.Sector.Observation.physical_corner (sourceData (order.corners[index.val]'index.isLt)).positive
      (native (order.corners[index.val]'index.isLt)) (changes index) (changePositive index)
      (axes index) (frames index) (scans index) (starts index) (stops index)
      (clearings index) (clearingPositive index) (framedValues index) (first index) (motion index) (product index)
      (corner index) half full (programs index) (observations index) (quotients index) (readings index)
      (halfUnits index) (heads index) (twiceHalves index)
      (headOriginal index) physicalForm physicalDiagonal physicalQuarters
      physicalPeriodProgram physicalPeriodOriginal (nativeObserved index)
      (physicalImages index) (physicalPrefixes index)
      quarterWord quarterWordOriginal (prefixWords index) (prefixWordsOriginal index)
  have scaled := Additive.Sum.scaled_ofObservations
    (fun index => (nativeObserved index).source.reading) heads physicalPeriod.1 perCorner
    (List.ofFn (fun index : Fin order.corners.length => index)) whole physicalWhole
    wholeOriginal physicalWholeOriginal
  have physical : NamedEquivalent physicalWhole.name
      (CoherentNamed.mul physicalPeriod.1 openingObservation.reading).name :=
    scaled.trans (Product.Congruence.coherentMul_respects physicalPeriod.1 physicalPeriod.1
      whole openingObservation.reading (NamedEquivalent.refl _) normalized)
  let scalar := CoherentNamed.Coherence.exact (1 / 2 : Canonical)
  let difference := Additive.subtractName scalar openingObservation.reading
  have inverseMeaning := TurnObservation.inverse_reading diagonalForm diagonal quarters periodProgram periodOriginal
    openingObservation negativeOpening zero
  have halfMeaning := TurnObservation.half_reading diagonalForm diagonal quarters periodProgram periodOriginal
    boundaryHalf boundaryFull
  have sourceMeaning : NamedEquivalent difference.name boundary.reading.name :=
    (Sum.Congruence.coherentAdd_respects scalar boundaryHalf.reading
      (CoherentNamed.neg openingObservation.reading) negativeOpening.reading
      halfMeaning.symm inverseMeaning.symm).trans
        (TurnObservation.composeFromQuarters boundaryHalf negativeOpening boundary diagonalForm diagonal quarters
          periodProgram periodOriginal).2
  have halfUnitMeaning := Additive.Multiple.half_of_twice halfUnit physicalPeriod.1 twiceHalf
  have negativeProduct : NamedEquivalent
      (CoherentNamed.neg (CoherentNamed.mul physicalPeriod.1 openingObservation.reading)).name
      (CoherentNamed.mul physicalPeriod.1 (CoherentNamed.neg openingObservation.reading)).name :=
    (Additive.coherentNeg_respects _ _
      (Product.Laws.coherentMul_comm physicalPeriod.1 openingObservation.reading)).trans
        ((Mul.coherentNeg_mul openingObservation.reading physicalPeriod.1).symm.trans
          (Product.Laws.coherentMul_comm (CoherentNamed.neg openingObservation.reading) physicalPeriod.1))
  have retained : NamedEquivalent (Additive.subtractName halfUnit physicalWhole).name
      (CoherentNamed.mul physicalPeriod.1 difference).name :=
    (Sum.Congruence.coherentAdd_respects halfUnit (CoherentNamed.mul physicalPeriod.1 scalar)
      (CoherentNamed.neg physicalWhole)
      (CoherentNamed.mul physicalPeriod.1 (CoherentNamed.neg openingObservation.reading)) halfUnitMeaning
      ((Additive.coherentNeg_respects _ _ physical).trans negativeProduct)).trans
        (Distributive.coherentMul_add_left physicalPeriod.1 scalar (CoherentNamed.neg openingObservation.reading)).symm
  have result := retained.trans (Product.Congruence.coherentMul_respects physicalPeriod.1 physicalPeriod.1
    difference boundary.reading (NamedEquivalent.refl _) sourceMeaning)
  exact Eq.mpr (congrArg (fun head : CoherentNamed =>
    NamedEquivalent head.name (CoherentNamed.mul physicalPeriod.1 boundary.reading).name) boundaryOriginal) result

end OpenSources


section PhysicalInputs

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Diamond.Source
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder VertexLink)

variable
    (cached : Vertex.Column (points := fun corner => (inputs corner.face).points corner.position)
        (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order)

set_option genInjectivity false in
/-- Original native and common-chart sector source inputs for one retained vertex link.

The complete original canonical sources, observations, parameter images,
prefixes and suffix observations remain indexed by the same Column and
VertexLink. The two normalized whole heads retain their literal finite-sum
equations; no link calibration or source meaning is assumed.
-/
structure SectorInputs where
  /-- The original native canonical source at each genuine link occurrence. -/
  nativeCanonical : ∀ index : Fin order.corners.length,
        Diamond.Source (sourceData (order.corners[index.val]'index.isLt)).form.determinant
  /-- The retained original native word. -/
  nativeWord : Fin order.corners.length → List RefinementProgram
  /-- The retained original native comparison. -/
  nativeComparison : ∀ index, RefinementProgram.OutputSumComparison (nativeWord index) (nativeCanonical index).word
  /-- The retained original native outputs. -/
  nativeOutputs : Fin order.corners.length → VectorData CoherentNamed 4
  /-- The retained original native period. -/
  nativePeriod : Fin order.corners.length → CoherentNamed × GeometricApproximation
  /-- The retained original native denominator. -/
  nativeDenominator : ∀ index, Division.Prepared (nativeComparison index).first
  /-- The complete original native sector observations at those same occurrences. -/
  nativeObserved : ∀ index : Fin order.corners.length,
        Metric.Sector.Observation (sourceData (order.corners[index.val]'index.isLt)).positive
          (native (order.corners[index.val]'index.isLt)) (nativeCanonical index)
          (nativeComparison index) (nativeOutputs index) (nativePeriod index) (nativeDenominator index)
  /-- The retained original canonical. -/
  canonical : Diamond.Source (commonData vertex).form.determinant
  /-- The retained original original word. -/
  originalWord : List RefinementProgram
  /-- The retained original comparison. -/
  comparison : RefinementProgram.OutputSumComparison originalWord canonical.word
  /-- The retained original outputs. -/
  outputs : VectorData CoherentNamed 4
  /-- The retained original period. -/
  period : CoherentNamed × GeometricApproximation
  /-- The retained original denominator. -/
  denominator : Division.Prepared comparison.first
  /-- The complete original common-chart sector observations. -/
  observed : ∀ index : Fin order.corners.length,
        Metric.Sector.Observation (commonData vertex).positive
          (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index))
          canonical comparison outputs period denominator
  /-- The retained original native-to-common parameter-image banks. -/
  images : ∀ index : Fin order.corners.length,
        ParameterImages
          (cached.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index)).change.parameterMap
          (nativeCanonical index)
  /-- The retained original prefix-image caches of those same native observations. -/
  prefixes : ∀ index, ParameterImages.Prefix (images index) (nativeObserved index).source.arc
  /-- The retained original quarter word. -/
  quarterWord : List Plane.Quadrant
  /-- The exact original construction equation of the same quarter word. -/
  quarterWordOriginal : quarterWord = [0, 1, 2, 3]
  /-- The retained original prefix words. -/
  prefixWords : Fin order.corners.length → List (Option Plane.Quadrant)
  /-- The exact original construction equation of the same prefix words. -/
  prefixWordsOriginal : ∀ index,
        prefixWords index = Endpoint.occurrences (nativeObserved index).source.arc.quadrant
  /-- The original completed suffix observations for this same common-chart link word. -/
  tails : TurnObservation.Tails canonical comparison outputs period denominator
        (fun index => (observed index).turn) (List.ofFn (fun index : Fin order.corners.length => index))
  /-- The retained original diagonal form. -/
  diagonalForm : Gram Rational
  /-- The retained original diagonal. -/
  diagonal : diagonalForm.matrix = ⟨1, 0, 0, (commonData vertex).form.determinant⟩
  /-- The retained original quarters. -/
  quarters : DependentVector fun entry : Plane.Quadrant =>
        Path.Winding.Comparison (canonical.preparations.get entry).edge (commonData vertex).form.determinant
  /-- The retained original period program. -/
  periodProgram : CertifiedProgram.Program periodOperations
  /-- The exact original construction equation of the same period. -/
  periodOriginal : periodProgram = canonical.periodProgram
  /-- The same original native normalized corner whole. -/
  whole : CoherentNamed
  /-- The same original common-chart normalized corner whole. -/
  commonWhole : CoherentNamed
  /-- The exact original construction equation of the same whole. -/
  wholeOriginal : whole = Additive.Sum.sumList
        ((List.ofFn (fun index : Fin order.corners.length => index)).map
          (fun index => (nativeObserved index).source.reading))
  /-- The exact original construction equation of the same common whole. -/
  commonWholeOriginal : commonWhole = Additive.Sum.sumList
        ((List.ofFn (fun index : Fin order.corners.length => index)).map
          (fun index => (observed index).source.reading))

set_option genInjectivity false in
/-- Shared actual native/common and physical exterior source inputs for one original vertex link.

The original Column and VertexLink remain indices. Both canonical banks,
parameter-image caches, suffix observations and original physical
programmes, complete observations and open Readings remain supplied owners.
The actual original corner observation fold is stored whole, so its head
and geometric cache are read without rebuilding them. No closed, boundary
or defect source comparison is a field; geometric coverage is supplied by
the separate closed or open input.
-/
structure PhysicalInputs extends SectorInputs cached link where
  /-- The retained original physical parameter. -/
  physicalParameter : Rational
  /-- The original physical canonical source and its positive parameter. -/
  physicalCanonical : Diamond.Source physicalParameter
  /-- The retained original physical word. -/
  physicalWord : List RefinementProgram
  /-- The retained original physical comparison. -/
  physicalComparison : RefinementProgram.OutputSumComparison physicalWord physicalCanonical.word
  /-- The retained original physical outputs. -/
  physicalOutputs : VectorData CoherentNamed 4
  /-- The same original physical period head and geometric cache. -/
  physicalPeriod : CoherentNamed × GeometricApproximation
  /-- The retained original physical denominator. -/
  physicalDenominator : Division.Prepared physicalComparison.first
  /-- The retained original changes. -/
  changes : ∀ index : Fin order.corners.length, Pair.ParameterMap Rational
        (sourceData (order.corners[index.val]'index.isLt)).form.determinant physicalParameter
  /-- The retained original change positive. -/
  changePositive : ∀ index, 0 < (changes index).factor
  /-- The retained original axes. -/
  axes : Fin order.corners.length → Point Rational
  /-- The original pointwise metric frames at each retained corner. -/
  frames : ∀ index, Gram.Frame (sourceData (order.corners[index.val]'index.isLt)).form
        (changes index) (axes index)
  /-- The retained original edges. -/
  edges : Fin order.corners.length → PolynomialEdge
  /-- The independent original stationary exterior scans. -/
  scans : ∀ index, Path.Winding.Comparison (edges index) physicalParameter
  /-- The retained original starts. -/
  starts : ∀ index, (edges index).start = 0
  /-- The retained original stops. -/
  stops : ∀ index, (edges index).stop = 1
  /-- The original variable positive denominator clearings. -/
  clearings : Fin order.corners.length → Rational → Rational
  /-- The retained original clearing positive. -/
  clearingPositive : ∀ index time, (scans index).interval.Contains time → 0 < clearings index time
  /-- The retained original framed values. -/
  framedValues : ∀ index time, (scans index).interval.Contains time →
        Path.value (edges index) physicalParameter time =
        let first := transform (frames index).map.matrix (Point.Vector.opposite
          (native (order.corners[index.val]'index.isLt)).corner.right)
        let last := transform (frames index).map.matrix (native (order.corners[index.val]'index.isLt)).corner.left
        Pair.scale (clearings index time)
          ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩
  /-- The retained original first. -/
  first : ∀ index, TurnObservation physicalCanonical
        (Lifted.positiveTurn physicalCanonical.positive (scans index).traversal.initial.direction)
        physicalComparison physicalOutputs physicalPeriod physicalDenominator
  /-- The retained original motion. -/
  motion : ∀ index, TurnObservation physicalCanonical (scans index).traversal.turn
        physicalComparison physicalOutputs physicalPeriod physicalDenominator
  /-- The retained original product. -/
  product : ∀ index, TurnObservation physicalCanonical
        (Lifted.compose (Lifted.positiveTurn physicalCanonical.positive (scans index).traversal.initial.direction)
          (scans index).traversal.turn) physicalComparison physicalOutputs physicalPeriod physicalDenominator
  /-- The retained original corner. -/
  corner : ∀ index, TurnObservation physicalCanonical
        (Lifted.transport (changes index) (changePositive index) physicalCanonical.positive
          ((native (order.corners[index.val]'index.isLt)).lifted
            (sourceData (order.corners[index.val]'index.isLt)).positive))
        physicalComparison physicalOutputs physicalPeriod physicalDenominator
  /-- The retained original half. -/
  half : TurnObservation physicalCanonical (Lifted.halfTurn physicalCanonical.positive)
        physicalComparison physicalOutputs physicalPeriod physicalDenominator
  /-- The retained original full. -/
  full : TurnObservation physicalCanonical (Lifted.integerTurns physicalCanonical.positive 1)
        physicalComparison physicalOutputs physicalPeriod physicalDenominator
  /-- The original per-corner exterior programmes. -/
  programs : Fin order.corners.length → RefinementProgram
  /-- The complete original per-corner exterior programme observations. -/
  observations : ∀ index, (programs index).Observation
  /-- The original paid quotients of those same complete observations. -/
  quotients : ∀ index, Division.Prepared.Quotient (observations index).output physicalComparison.first
  /-- The original genuine open source Readings, retaining endpoints and independent signed counts. -/
  readings : ∀ index, Endpoint.Reading (observations index).output (first index).endpoint.1
        (product index).endpoint.1 physicalPeriod.1 (scans index).traversal.crossings
  /-- The distinct original physical half-unit head of every genuine corner occurrence. -/
  halfUnits : Fin order.corners.length → CoherentNamed
  /-- The original half-minus-exterior corner heads in the genuine link order. -/
  heads : Fin order.corners.length → CoherentNamed
  /-- The genuine original per-corner twice-half controllers to the same retained physical period. -/
  twiceHalves : ∀ index, NamedEquivalent
        (CoherentNamed.add (halfUnits index) (halfUnits index)).name physicalPeriod.1.name
  /-- The exact original construction equation of the same head. -/
  headOriginal : ∀ index, heads index = Additive.subtractName (halfUnits index) (observations index).output
  /-- The retained original physical form. -/
  physicalForm : Gram Rational
  /-- The retained original physical diagonal. -/
  physicalDiagonal : physicalForm.matrix = ⟨1, 0, 0, physicalParameter⟩
  /-- The retained original physical quarters. -/
  physicalQuarters : DependentVector fun entry : Plane.Quadrant =>
        Path.Winding.Comparison (physicalCanonical.preparations.get entry).edge physicalParameter
  /-- The retained original physical period program. -/
  physicalPeriodProgram : CertifiedProgram.Program periodOperations
  /-- The exact original construction equation of the same physical period. -/
  physicalPeriodOriginal : physicalPeriodProgram = physicalCanonical.periodProgram
  /-- The retained native-to-physical canonical parameter-image banks. -/
  physicalImages : ∀ index, ParameterImages (changes index) (nativeCanonical index)
  /-- The retained original prefix-image caches for those physical parameter maps. -/
  physicalPrefixes : ∀ index,
        ParameterImages.Prefix (physicalImages index) (nativeObserved index).source.arc
  /-- The original geometric views of those same per-corner heads. -/
  cornerViews : Fin order.corners.length → GeometricApproximation
  /-- The complete original corner observation fold in this same bounded link order. -/
  cornerFold : Additive.Sum.ObservedFold heads cornerViews
    (List.ofFn (fun index : Fin order.corners.length => index))

namespace PhysicalInputs

variable {cached link}

/-- The exact original common-bank turn observation type, retaining every original parent and paid quotient. -/
abbrev ObservedTurn (input : PhysicalInputs cached link)
    (turn : Lifted (commonData vertex).form.determinant) :=
  TurnObservation input.canonical turn input.comparison input.outputs input.period input.denominator

/-- Read the same original physical period head. -/
@[expose] def periodHead (input : PhysicalInputs cached link) : CoherentNamed := input.physicalPeriod.1

/-- Read the same retained original corner output at its actual bounded link position. -/
@[expose] def cornerHead (input : PhysicalInputs cached link) (position : Fin order.corners.length) : CoherentNamed :=
  input.heads position

/-- Read the same original per-corner geometric cache. -/
@[expose] def cornerView (input : PhysicalInputs cached link) (position : Fin order.corners.length) :
    GeometricApproximation := input.cornerViews position

/-- Adopt the complete original fold at its exact public head and view aliases. -/
@[expose] def fold (input : PhysicalInputs cached link) :
    Additive.Sum.ObservedFold input.cornerHead input.cornerView
      (List.ofFn (fun index : Fin order.corners.length => index)) :=
  input.cornerFold

/-- Read the same original corner whole from its retained complete observation fold. -/
@[expose] def cornerWhole (input : PhysicalInputs cached link) : CoherentNamed := input.cornerFold.1

end PhysicalInputs

set_option genInjectivity false in
/-- Actual closed-link geometry and a literal defect head retain one shared physical source input.

Positive meetings and unique half-open cut coverage concern the original
Column sectors. The defect is only the supplied arithmetic head two
half-units minus the same original corner whole, with its literal equation;
no source-period or zero-defect comparison is stored.
-/
structure ClosedInputs where
  /-- The same complete shared source inputs over this original Column and link. -/
  sources : PhysicalInputs cached link
  /-- The independent original final vertex defect or boundary half-unit head. -/
  halfUnit : CoherentNamed
  /-- The final defect or boundary unit has its own retained twice-half controller. -/
  twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name sources.physicalPeriod.1.name
  /-- The original link order is closed. -/
  closed : order.closed = true
  /-- The original bounded predecessor permutation indices. -/
  next : Fin order.corners.length → Fin order.corners.length
  /-- The actual checked predecessor map selects those same original link occurrences. -/
  nextOriginal : ∀ index : Fin order.corners.length, checked.predecessor (order.corners[index.val]'index.isLt) =
        some (order.corners[(next index).val]'(next index).isLt)
  /-- The retained original factors. -/
  factors : Fin order.corners.length → Rational
  /-- The retained original factor positive. -/
  factorPositive : ∀ index, 0 < factors index
  /-- Genuine positive ray meetings of the same original common-chart sectors. -/
  joined : ∀ index : Fin order.corners.length,
        (cached.sector (order.corners[(next index).val]'(next index).isLt) (link.atVertex (next index))).corner.left =
          scale (factors index)
            (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).corner.right
  /-- The retained original cut. -/
  cut : Point Rational
  /-- The retained original cut nonzero. -/
  cutNonzero : cut ≠ ⟨0, 0⟩
  /-- The retained original selected. -/
  selected : Fin order.corners.length
  /-- The actual selected sector contains the retained half-open coverage ray. -/
  selectedInside : (cached.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains cut
  /-- The original half-open cut coverage is unique in the same link word. -/
  unique : ∀ index : Fin order.corners.length,
        (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains cut → index = selected
  /-- The original retained closed-vertex defect head. -/
  defectHead : CoherentNamed
  /-- The literal two-half-units minus original corner-whole construction equation. -/
  defectOriginal : defectHead = CoherentNamed.add
    (Additive.Multiple.intMultiple 2 halfUnit) (CoherentNamed.neg sources.cornerWhole)

set_option genInjectivity false in
/-- Actual open-fan geometry and signed endpoint source caches retain one shared physical source input.

The reversed original link word retains genuine positive meetings and
half-open coverage. Original opening, inverse, zero and half observations
keep the true endpoint opening, reflex and coincident cases, and its
computed complete-turn correction. The boundary head stores only its
literal subtraction equation, never a desired source comparison.
-/
structure OpenInputs where
  /-- The same complete shared source inputs over this original Column and link. -/
  sources : PhysicalInputs cached link
  /-- The independent original final vertex defect or boundary half-unit head. -/
  halfUnit : CoherentNamed
  /-- The final defect or boundary unit has its own retained twice-half controller. -/
  twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name sources.physicalPeriod.1.name
  /-- The retained original count. -/
  count : Nat
  /-- The retained original items. -/
  items : Fin (count + 1) → Fin order.corners.length
  /-- The exact original construction equation of the same word. -/
  wordOriginal : List.ofFn items = (List.ofFn (fun index : Fin order.corners.length => index)).reverse
  /-- The retained original factors. -/
  factors : Fin count → Rational
  /-- The retained original factor positive. -/
  factorPositive : ∀ index, 0 < factors index
  /-- Genuine positive ray meetings of the same original common-chart sectors. -/
  joined : ∀ index : Fin count,
        (cached.sector (order.corners[(items index.succ).val]'(items index.succ).isLt)
          (link.atVertex (items index.succ))).corner.left =
        scale (factors index)
          (cached.sector (order.corners[(items index.castSucc).val]'(items index.castSucc).isLt)
            (link.atVertex (items index.castSucc))).corner.right
  /-- The retained original selected. -/
  selected : Fin order.corners.length
  /-- The retained original selected member. -/
  selectedMember : selected ∈ List.ofFn items
  /-- The actual selected sector contains the retained half-open coverage ray. -/
  selectedInside : (cached.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains
          (cached.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left
  /-- The original half-open cut coverage is unique in the same link word. -/
  unique : ∀ index ∈ List.ofFn items,
        (cached.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains
          (cached.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left →
            index = selected
  /-- The original complete source observation of the actual endpoint opening and correction. -/
  openingObservation : sources.ObservedTurn (cached.opening link)
  /-- The original complete zero-turn observation in that same source bank. -/
  zero : sources.ObservedTurn (Lifted.zero sources.canonical.positive)
  /-- The original complete half-turn observation in the same common-chart bank. -/
  boundaryHalf : sources.ObservedTurn (Lifted.halfTurn sources.canonical.positive)
  /-- The original complete full-turn observation in that same common-chart bank. -/
  boundaryFull : sources.ObservedTurn (Lifted.integerTurns sources.canonical.positive 1)
  /-- The original complete inverse-opening observation, including its signed winding. -/
  negativeOpening : sources.ObservedTurn (cached.opening link).inverse
  /-- The original complete signed half-minus-opening observation. -/
  boundary : sources.ObservedTurn (Lifted.compose (Lifted.halfTurn sources.canonical.positive)
        (cached.opening link).inverse)
  /-- The same original half-minus-corner-whole boundary head. -/
  boundaryHead : CoherentNamed
  /-- The literal original subtraction equation of that same boundary head. -/
  boundaryOriginal : boundaryHead = Additive.subtractName halfUnit sources.cornerWhole

namespace ClosedInputs

variable {cached link}

/-- Derive the original closed corner whole's period meaning from its actual retained inputs. -/
@[noinline] def corner_period (input : ClosedInputs cached link) :
    NamedEquivalent input.sources.cornerWhole.name input.sources.periodHead.name :=
  closed_physical_sources
    (cached := cached) (link := link)
    (closed := input.closed) (next := input.next)
    (nextOriginal := input.nextOriginal) (factors := input.factors)
    (factorPositive := input.factorPositive) (joined := input.joined)
    (cut := input.cut) (cutNonzero := input.cutNonzero)
    (selected := input.selected) (selectedInside := input.selectedInside)
    (unique := input.unique) (nativeCanonical := input.sources.nativeCanonical)
    (nativeWord := input.sources.nativeWord) (nativeComparison := input.sources.nativeComparison)
    (nativeOutputs := input.sources.nativeOutputs) (nativePeriod := input.sources.nativePeriod)
    (nativeDenominator := input.sources.nativeDenominator) (nativeObserved := input.sources.nativeObserved)
    (canonical := input.sources.canonical) (originalWord := input.sources.originalWord)
    (comparison := input.sources.comparison) (outputs := input.sources.outputs)
    (period := input.sources.period) (denominator := input.sources.denominator)
    (observed := input.sources.observed) (images := input.sources.images)
    (prefixes := input.sources.prefixes) (quarterWord := input.sources.quarterWord)
    (quarterWordOriginal := input.sources.quarterWordOriginal) (prefixWords := input.sources.prefixWords)
    (prefixWordsOriginal := input.sources.prefixWordsOriginal) (tails := input.sources.tails)
    (diagonalForm := input.sources.diagonalForm) (diagonal := input.sources.diagonal)
    (quarters := input.sources.quarters) (periodProgram := input.sources.periodProgram)
    (periodOriginal := input.sources.periodOriginal) (whole := input.sources.whole)
    (commonWhole := input.sources.commonWhole) (wholeOriginal := input.sources.wholeOriginal)
    (commonWholeOriginal := input.sources.commonWholeOriginal) (physicalParameter := input.sources.physicalParameter)
    (physicalCanonical := input.sources.physicalCanonical) (physicalWord := input.sources.physicalWord)
    (physicalComparison := input.sources.physicalComparison) (physicalOutputs := input.sources.physicalOutputs)
    (physicalPeriod := input.sources.physicalPeriod) (physicalDenominator := input.sources.physicalDenominator)
    (changes := input.sources.changes) (changePositive := input.sources.changePositive)
    (axes := input.sources.axes) (frames := input.sources.frames)
    (edges := input.sources.edges) (scans := input.sources.scans)
    (starts := input.sources.starts) (stops := input.sources.stops)
    (clearings := input.sources.clearings) (clearingPositive := input.sources.clearingPositive)
    (framedValues := input.sources.framedValues) (first := input.sources.first)
    (motion := input.sources.motion) (product := input.sources.product)
    (corner := input.sources.corner) (half := input.sources.half)
    (full := input.sources.full) (programs := input.sources.programs)
    (observations := input.sources.observations) (quotients := input.sources.quotients)
    (readings := input.sources.readings) (halfUnits := input.sources.halfUnits)
    (heads := input.sources.heads) (twiceHalves := input.sources.twiceHalves)
    (headOriginal := input.sources.headOriginal) (physicalForm := input.sources.physicalForm)
    (physicalDiagonal := input.sources.physicalDiagonal) (physicalQuarters := input.sources.physicalQuarters)
    (physicalPeriodProgram := input.sources.physicalPeriodProgram)
    (physicalPeriodOriginal := input.sources.physicalPeriodOriginal)
    (physicalImages := input.sources.physicalImages) (physicalPrefixes := input.sources.physicalPrefixes)
    (physicalWhole := input.sources.cornerWhole) (physicalWholeOriginal := input.sources.cornerFold.2.2.property.1)

/-- The literal closed defect is zero by the same actual corner period and retained twice-half controller. -/
@[noinline] def defect_zero (input : ClosedInputs cached link) :
    NamedEquivalent input.defectHead.name (CoherentNamed.Coherence.exact 0).name := by
  have actual := input.corner_period
  let half := input.halfUnit
  let period := input.sources.periodHead
  have trimmed : NamedEquivalent (Additive.Multiple.intMultiple 2 half).name
      (CoherentNamed.add half half).name :=
    Sum.Congruence.coherentAdd_respects half half (CoherentNamed.add half (CoherentNamed.Coherence.exact 0))
      half (NamedEquivalent.refl _) (Add.coherentAdd_zero_right half)
  have units := trimmed.trans input.twiceHalf
  have compared : NamedEquivalent
      (CoherentNamed.add (Additive.Multiple.intMultiple 2 half)
        (CoherentNamed.neg input.sources.cornerWhole)).name (CoherentNamed.Coherence.exact 0).name :=
    (Sum.Congruence.coherentAdd_respects _ period (CoherentNamed.neg input.sources.cornerWhole)
      (CoherentNamed.neg period) units (Additive.coherentNeg_respects _ _ actual)).trans
        (Neg.coherentAdd_neg_right period)
  exact Eq.mpr (congrArg (fun head : CoherentNamed =>
    NamedEquivalent head.name (CoherentNamed.Coherence.exact 0).name) input.defectOriginal) compared

end ClosedInputs

namespace OpenInputs

variable {cached link}

/-- Derive the actual half-minus-whole boundary meaning from its retained geometric and signed source inputs. -/
@[noinline] def boundary_meaning (input : OpenInputs cached link) :
    NamedEquivalent input.boundaryHead.name
      (CoherentNamed.mul input.sources.periodHead input.boundary.reading).name :=
  open_physical_sources
    (cached := cached) (link := link)
    (halfUnit := input.halfUnit) (twiceHalf := input.twiceHalf)
    (count := input.count) (items := input.items)
    (wordOriginal := input.wordOriginal) (factors := input.factors)
    (factorPositive := input.factorPositive) (joined := input.joined)
    (selected := input.selected) (selectedMember := input.selectedMember)
    (selectedInside := input.selectedInside) (unique := input.unique)
    (openingObservation := input.openingObservation) (zero := input.zero)
    (boundaryHalf := input.boundaryHalf) (boundaryFull := input.boundaryFull)
    (negativeOpening := input.negativeOpening) (boundary := input.boundary)
    (boundaryHead := input.boundaryHead) (boundaryOriginal := input.boundaryOriginal)
    (nativeCanonical := input.sources.nativeCanonical) (nativeWord := input.sources.nativeWord)
    (nativeComparison := input.sources.nativeComparison) (nativeOutputs := input.sources.nativeOutputs)
    (nativePeriod := input.sources.nativePeriod) (nativeDenominator := input.sources.nativeDenominator)
    (nativeObserved := input.sources.nativeObserved) (canonical := input.sources.canonical)
    (originalWord := input.sources.originalWord) (comparison := input.sources.comparison)
    (outputs := input.sources.outputs) (period := input.sources.period)
    (denominator := input.sources.denominator) (observed := input.sources.observed)
    (images := input.sources.images) (prefixes := input.sources.prefixes)
    (quarterWord := input.sources.quarterWord) (quarterWordOriginal := input.sources.quarterWordOriginal)
    (prefixWords := input.sources.prefixWords) (prefixWordsOriginal := input.sources.prefixWordsOriginal)
    (tails := input.sources.tails) (diagonalForm := input.sources.diagonalForm)
    (diagonal := input.sources.diagonal) (quarters := input.sources.quarters)
    (periodProgram := input.sources.periodProgram) (periodOriginal := input.sources.periodOriginal)
    (whole := input.sources.whole) (commonWhole := input.sources.commonWhole)
    (wholeOriginal := input.sources.wholeOriginal) (commonWholeOriginal := input.sources.commonWholeOriginal)
    (physicalParameter := input.sources.physicalParameter) (physicalCanonical := input.sources.physicalCanonical)
    (physicalWord := input.sources.physicalWord) (physicalComparison := input.sources.physicalComparison)
    (physicalOutputs := input.sources.physicalOutputs) (physicalPeriod := input.sources.physicalPeriod)
    (physicalDenominator := input.sources.physicalDenominator) (changes := input.sources.changes)
    (changePositive := input.sources.changePositive) (axes := input.sources.axes)
    (frames := input.sources.frames) (edges := input.sources.edges)
    (scans := input.sources.scans) (starts := input.sources.starts)
    (stops := input.sources.stops) (clearings := input.sources.clearings)
    (clearingPositive := input.sources.clearingPositive) (framedValues := input.sources.framedValues)
    (first := input.sources.first) (motion := input.sources.motion)
    (product := input.sources.product) (corner := input.sources.corner)
    (half := input.sources.half) (full := input.sources.full)
    (programs := input.sources.programs) (observations := input.sources.observations)
    (quotients := input.sources.quotients) (readings := input.sources.readings)
    (halfUnits := input.sources.halfUnits) (heads := input.sources.heads)
    (twiceHalves := input.sources.twiceHalves) (headOriginal := input.sources.headOriginal)
    (physicalForm := input.sources.physicalForm) (physicalDiagonal := input.sources.physicalDiagonal)
    (physicalQuarters := input.sources.physicalQuarters) (physicalPeriodProgram := input.sources.physicalPeriodProgram)
    (physicalPeriodOriginal := input.sources.physicalPeriodOriginal) (physicalImages := input.sources.physicalImages)
    (physicalPrefixes := input.sources.physicalPrefixes) (physicalWhole := input.sources.cornerWhole)
    (physicalWholeOriginal := input.sources.cornerFold.2.2.property.1)

/-- The same actual boundary source interprets an original literal unit-weight-one defect head.

Only finite zero trimming changes the arithmetic representation of one
half-unit. The original supplied defect head, corner whole and signed
boundary observation remain unchanged; no new source or observation is
constructed.
-/
@[noinline] def defect_meaning (input : OpenInputs cached link) (head : CoherentNamed)
    (original : head = CoherentNamed.add (Additive.Multiple.intMultiple 1 input.halfUnit)
      (CoherentNamed.neg input.sources.cornerWhole)) :
    NamedEquivalent head.name (CoherentNamed.mul input.sources.periodHead input.boundary.reading).name := by
  have trimmed : NamedEquivalent (Additive.Multiple.intMultiple 1 input.halfUnit).name
      input.halfUnit.name := Add.coherentAdd_zero_right input.halfUnit
  have compared : NamedEquivalent
      (CoherentNamed.add (Additive.Multiple.intMultiple 1 input.halfUnit)
        (CoherentNamed.neg input.sources.cornerWhole)).name input.boundaryHead.name :=
    Eq.mpr (congrArg (fun target : CoherentNamed => NamedEquivalent
      (CoherentNamed.add (Additive.Multiple.intMultiple 1 input.halfUnit)
        (CoherentNamed.neg input.sources.cornerWhole)).name target.name) input.boundaryOriginal)
      (Sum.Congruence.coherentAdd_respects _ _ _ _ trimmed (NamedEquivalent.refl _))
  exact Eq.mpr (congrArg (fun retained : CoherentNamed => NamedEquivalent retained.name
    (CoherentNamed.mul input.sources.periodHead input.boundary.reading).name) original)
      (compared.trans input.boundary_meaning)

end OpenInputs

/-- An original vertex retains either its actual closed link or its actual open link and mode proof.

Both alternatives store the complete original physical input object. The
open alternative additionally pins the original order's Boolean mode;
neither alternative stores a desired defect or boundary comparison.
-/
abbrev LinkInputs := _root_.Sum (ClosedInputs cached link)
  {_input : OpenInputs cached link // order.closed = false}

namespace LinkInputs

variable {cached link}

/-- Read the unchanged physical source caches from the retained original vertex input. -/
@[expose] def sources (input : LinkInputs cached link) : PhysicalInputs cached link :=
  match input with
  | .inl retained => retained.sources
  | .inr retained => retained.val.sources

/-- Read the original final half-unit without identifying it with another vertex's unit. -/
@[expose] def halfUnit (input : LinkInputs cached link) : CoherentNamed :=
  match input with
  | .inl retained => retained.halfUnit
  | .inr retained => retained.val.halfUnit

/-- Read the genuine original twice-half controller into that vertex's own period. -/
def twiceHalf (input : LinkInputs cached link) :
    NamedEquivalent (CoherentNamed.add input.halfUnit input.halfUnit).name input.sources.periodHead.name :=
  match input with
  | .inl retained => retained.twiceHalf
  | .inr retained => retained.val.twiceHalf

/-- A closed vertex contributes exact zero; an open vertex retains its original boundary head. -/
@[expose] def boundaryHead (input : LinkInputs cached link) : CoherentNamed :=
  match input with
  | .inl _ => CoherentNamed.Coherence.exact 0
  | .inr retained => retained.val.boundaryHead

/-- Genuine period and twice-half controllers compare the two independent original half units. -/
private def half_equivalent (input : LinkInputs cached link) (half period : CoherentNamed)
    (twice : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : NamedEquivalent input.sources.periodHead.name period.name) :
    NamedEquivalent input.halfUnit.name half.name :=
  (Additive.Multiple.half_of_twice input.halfUnit input.sources.periodHead input.twiceHalf).trans
    ((Product.Congruence.coherentMul_respects input.sources.periodHead period
      (CoherentNamed.Coherence.exact (1 / 2)) (CoherentNamed.Coherence.exact (1 / 2))
      periods (NamedEquivalent.refl _)).trans (Additive.Multiple.half_of_twice half period twice).symm)

/-- The literal common-unit defect derives zero or the same original open boundary source.

The actual closed-link construction proves the closed branch's zero
meaning. The open branch retains its original boundary head and signed
opening. Only the genuine half-unit comparison changes arithmetic units;
the original corner whole, programmes and observations are unchanged.
-/
@[noinline] def defect_compared (input : LinkInputs cached link) (half period : CoherentNamed)
    (twice : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : NamedEquivalent input.sources.periodHead.name period.name) (head : CoherentNamed)
    (original : head = CoherentNamed.add
      (Additive.Multiple.intMultiple (if order.closed then 2 else 1) half)
      (CoherentNamed.neg input.sources.cornerWhole)) :
    NamedEquivalent head.name input.boundaryHead.name := by
  have units := half_equivalent input half period twice periods
  cases input with
  | inl retained =>
      have weight : (if order.closed then (2 : Int) else 1) = 2 := by rewrite [retained.closed]; rfl
      have actualOriginal : head = CoherentNamed.add (Additive.Multiple.intMultiple 2 half)
          (CoherentNamed.neg retained.sources.cornerWhole) :=
        original.trans (congrArg (fun count : Int => CoherentNamed.add
          (Additive.Multiple.intMultiple count half) (CoherentNamed.neg retained.sources.cornerWhole)) weight)
      have changed := Sum.Congruence.coherentAdd_respects
        (Additive.Multiple.intMultiple 2 half) (Additive.Multiple.intMultiple 2 retained.halfUnit)
        (CoherentNamed.neg retained.sources.cornerWhole) (CoherentNamed.neg retained.sources.cornerWhole)
        (Additive.Multiple.intMultiple_respects half retained.halfUnit units.symm 2) (NamedEquivalent.refl _)
      have native : NamedEquivalent
          (CoherentNamed.add (Additive.Multiple.intMultiple 2 retained.halfUnit)
            (CoherentNamed.neg retained.sources.cornerWhole)).name retained.defectHead.name :=
        Eq.mpr (congrArg (fun value : CoherentNamed => NamedEquivalent
          (CoherentNamed.add (Additive.Multiple.intMultiple 2 retained.halfUnit)
            (CoherentNamed.neg retained.sources.cornerWhole)).name value.name) retained.defectOriginal)
          (NamedEquivalent.refl _)
      exact Eq.mpr (congrArg (fun value : CoherentNamed =>
        NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name) actualOriginal)
          (changed.trans (native.trans retained.defect_zero))
  | inr retained =>
      have weight : (if order.closed then (2 : Int) else 1) = 1 := by rewrite [retained.property]; rfl
      have actualOriginal : head = CoherentNamed.add (Additive.Multiple.intMultiple 1 half)
          (CoherentNamed.neg retained.val.sources.cornerWhole) :=
        original.trans (congrArg (fun count : Int => CoherentNamed.add
          (Additive.Multiple.intMultiple count half) (CoherentNamed.neg retained.val.sources.cornerWhole)) weight)
      have trimmed := (Additive.Multiple.intMultiple_respects half retained.val.halfUnit units.symm 1).trans
        (Add.coherentAdd_zero_right retained.val.halfUnit)
      have changed := Sum.Congruence.coherentAdd_respects
        (Additive.Multiple.intMultiple 1 half) retained.val.halfUnit
        (CoherentNamed.neg retained.val.sources.cornerWhole) (CoherentNamed.neg retained.val.sources.cornerWhole)
        trimmed (NamedEquivalent.refl _)
      have native : NamedEquivalent
          (CoherentNamed.add retained.val.halfUnit (CoherentNamed.neg retained.val.sources.cornerWhole)).name
          retained.val.boundaryHead.name :=
        Eq.mpr (congrArg (fun value : CoherentNamed => NamedEquivalent
          (CoherentNamed.add retained.val.halfUnit (CoherentNamed.neg retained.val.sources.cornerWhole)).name
            value.name) retained.val.boundaryOriginal) (NamedEquivalent.refl _)
      exact Eq.mpr (congrArg (fun value : CoherentNamed =>
        NamedEquivalent value.name retained.val.boundaryHead.name) actualOriginal) (changed.trans native)

section Manifold

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.List.OfFn
open Purelib.Topology.Surface.Triangulation (Manifold)

variable {orders : VectorData (LinkOrder owner) vertexCount} (surface : Manifold gluing orders)

variable (cached)

/-- Each original manifold vertex retains its own genuine closed or open physical construction inputs. -/
abbrev Family := ∀ vertex, LinkInputs cached (surface.links vertex)

variable {cached surface}

/-- Adopt the same saved corner fold in the actual original link occurrence order.

Literal per-index head and geometric-view bindings change only indexing.
The saved whole head, geometric whole and complete comparison pointer
are retained; no observation or fold is constructed again.
-/
@[noinline] def cornerFold (family : Family cached surface)
    (heads : Occurrence owner → CoherentNamed) (views : Occurrence owner → GeometricApproximation)
    (headOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerHead index = heads ((orders vertex).corners[index.val]'index.isLt))
    (viewOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerView index = views ((orders vertex).corners[index.val]'index.isLt))
    (vertex : Fin vertexCount) : Additive.Sum.ObservedFold heads views (orders vertex).corners := by
  let retained := (family vertex).sources.fold
  have occurrences : (List.ofFn fun index : Fin (orders vertex).corners.length =>
      (orders vertex).corners[index.val]'index.isLt) = (orders vertex).corners :=
    (Basic.ofFn_map_cast (orders vertex).corners rfl id).trans (Map.map_id (orders vertex).corners)
  have headList : ((List.ofFn fun index : Fin (orders vertex).corners.length => index).map
      (family vertex).sources.cornerHead) = (orders vertex).corners.map heads :=
    Basic.map_ofFn.trans ((Basic.ofFn_congr (headOriginal vertex)).trans
      (Basic.map_ofFn.symm.trans (congrArg (List.map heads) occurrences)))
  have viewList : ((List.ofFn fun index : Fin (orders vertex).corners.length => index).map
      (family vertex).sources.cornerView) = (orders vertex).corners.map views :=
    Basic.map_ofFn.trans ((Basic.ofFn_congr (viewOriginal vertex)).trans
      (Basic.map_ofFn.symm.trans (congrArg (List.map views) occurrences)))
  exact ⟨retained.1, retained.2.1, ⟨retained.2.2.val,
    retained.2.2.property.1.trans (congrArg Additive.Sum.sumList headList),
    retained.2.2.property.2.trans (congrArg Additive.Sum.geometricList viewList)⟩⟩

/-- Occurrence-order adoption retains the original whole head, geometric cache and comparison controller. -/
theorem cornerFold_original (family : Family cached surface)
    (heads : Occurrence owner → CoherentNamed) (views : Occurrence owner → GeometricApproximation)
    (headOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerHead index = heads ((orders vertex).corners[index.val]'index.isLt))
    (viewOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerView index = views ((orders vertex).corners[index.val]'index.isLt))
    (vertex : Fin vertexCount) :
    (cornerFold family heads views headOriginal viewOriginal vertex).1 = (family vertex).sources.cornerWhole ∧
      (cornerFold family heads views headOriginal viewOriginal vertex).2.1 = (family vertex).sources.fold.2.1 ∧
      HEq (cornerFold family heads views headOriginal viewOriginal vertex).2.2.val
        (family vertex).sources.fold.2.2.val := by exact ⟨rfl, rfl, HEq.rfl⟩

/-- Exact common-unit defect heads retain the same original corner wholes at every manifold vertex. -/
abbrev Defects (family : Family cached surface) (half : CoherentNamed) :=
  {heads : VectorData CoherentNamed vertexCount // ∀ vertex,
    heads vertex = CoherentNamed.add
      (Additive.Multiple.intMultiple (if (orders vertex).closed then 2 else 1) half)
      (CoherentNamed.neg (family vertex).sources.cornerWhole)}

/-- Adopt a complete common-unit defect bank before constructing only missing arithmetic heads. -/
def prepareDefects (family : Family cached surface) (half : CoherentNamed)
    (retained : Option (Defects family half)) : Defects family half :=
  match retained with
  | some original => original
  | none => ⟨vectorOfFn (fun vertex => CoherentNamed.add
      (Additive.Multiple.intMultiple (if (orders vertex).closed then 2 else 1) half)
      (CoherentNamed.neg (family vertex).sources.cornerWhole)), fun vertex =>
        vectorOfFn_apply _ vertex⟩

/-- A supplied defect bank is adopted literally without repeating any arithmetic head construction. -/
theorem prepareDefects_saved (family : Family cached surface) (half : CoherentNamed)
    (retained : Defects family half) : prepareDefects family half (some retained) = retained := by rfl

/-- Genuine local vertex inputs derive the supplied common-unit defect's original boundary or zero meaning. -/
@[noinline] def defect (family : Family cached surface) (half period : CoherentNamed)
    (twice : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ vertex, NamedEquivalent (family vertex).sources.periodHead.name period.name)
    (heads : Defects family half) (vertex : Fin vertexCount) :
    NamedEquivalent (heads.val vertex).name ((family vertex).boundaryHead).name :=
  (family vertex).defect_compared half period twice (periods vertex) (heads.val vertex) (heads.property vertex)

/-- Original complete vertex folds aggregate the derived local defects into their retained boundary sources.

Each closed vertex is proved zero from its actual closed-link source
construction; every open vertex contributes its unchanged native
boundary head. Independent native units are compared only through their
genuine period controllers. Both supplied whole folds and all their
original observations remain operands of the existing finite sum law.
-/
@[noinline] def boundary_sum (family : Family cached surface) (half period : CoherentNamed)
    (twice : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ vertex, NamedEquivalent (family vertex).sources.periodHead.name period.name)
    (heads : Defects family half) (defectViews boundaryViews : Fin vertexCount → GeometricApproximation)
    (defects : Additive.Sum.ObservedFold heads.val defectViews (List.ofFn fun vertex : Fin vertexCount => vertex))
    (boundary : Additive.Sum.ObservedFold (fun vertex => (family vertex).boundaryHead) boundaryViews
      (List.ofFn fun vertex : Fin vertexCount => vertex)) :
    NamedEquivalent defects.1.name boundary.1.name :=
  (Additive.Sum.scaled_ofObservations (fun vertex => (family vertex).boundaryHead) heads.val
    (CoherentNamed.Coherence.exact 1) (fun vertex =>
      (defect family half period twice periods heads vertex).trans
        (Mul.coherentMul_one_left (family vertex).boundaryHead).symm)
    (List.ofFn fun vertex : Fin vertexCount => vertex) boundary.1 defects.1
    boundary.2.2.property.1 defects.2.2.property.1).trans (Mul.coherentMul_one_left boundary.1)

end Manifold

end LinkInputs

end PhysicalInputs

end Column

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column

end
