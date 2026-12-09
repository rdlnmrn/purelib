module

import Purelib.Geometry.Plane.Metric.Connection.Differential

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word
import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word.Area
import Purelib.Geometry.Plane.Point.RationalMap.InverseDerivatives
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing

import Purelib.Integration.Program.Comparison
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.List.Path
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Word
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Vertex

/-!
# Reference Curved Phi Physical on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature

/-- The true inverse-preimage region has zero side velocity whenever its original target region does. -/
private theorem preimage_velocity_zero (quarter : Quadrant) (row : Row quarter)
    (inverse : { value : RationalMap // value = Sector.Triangle.fromSector quarter })
    (inverseExpressions : RationalMap.Expressions inverse.val) {target : RationalMap}
    (targetExpressions : RationalMap.Expressions target) (region : PreimageRegion inverse.val target)
    (point velocity : Point Rational) (defined : target.Defined point)
    (inside : Sector.Contains quarter (target.eval point))
    (zero : transform (Matrix2.RationalFunctions.eval (Point.environment point) targetExpressions.jacobian)
      velocity = ⟨0, 0⟩) :
    transform (Matrix2.RationalFunctions.eval (Point.environment point) region.2.jacobian) velocity = ⟨0, 0⟩ := by
  have domain := preimage_region_domain quarter inverse region point defined inside
  let data := RationalMap.Differential.ofPoint row.expressions _ (row_admitted quarter row _ domain.2)
  have geometry := area_preimage_geometry quarter row inverse inverseExpressions targetExpressions region
    point defined inside data
  have forward : transform data.jacobian
      (transform (Matrix2.RationalFunctions.eval (Point.environment point) region.2.jacobian) velocity) =
        ⟨0, 0⟩ :=
    (transform_mul _ _ _).symm.trans
      ((congrArg (fun matrix => transform matrix velocity) geometry.2.2.2).symm.trans zero)
  exact (transform_inverse_after data.invertible _).symm.trans
    ((congrArg (transform data.invertible.inverse.matrix) forward).trans (transform_zero _))

/-- The retained triangle target's scale-zero side has its actual zero matrix velocity. -/
private theorem triangle_collapsed_velocity (quarter : Quadrant) (time : Rational) :
    transform (Matrix2.RationalFunctions.eval (Point.environment (⟨0, time⟩ : Point Rational))
      (Curvature.trianglePartials.get quarter).jacobian) (⟨0, -1⟩ : Point Rational) = ⟨0, 0⟩ := by
  have fromOriginal (map : RationalMap) (original : map = Radial.Map.ofQuadrant quarter)
      (expressions : RationalMap.Expressions map) :
      transform (Matrix2.RationalFunctions.eval (Point.environment (⟨0, time⟩ : Point Rational))
        expressions.jacobian) (⟨0, -1⟩ : Point Rational) = ⟨0, 0⟩ := by
    cases original
    rewrite [Radial.Map.jacobian_eval]
    apply Point.ext <;>
      dsimp only [transform, Radial.Map.jacobian, scale] <;> ring1
  exact fromOriginal _ (Curvature.triangle_original quarter) (Curvature.trianglePartials.get quarter)

/-- The retained cap target's scale-zero side has its actual zero matrix velocity. -/
private theorem cap_collapsed_velocity (quarter : Quadrant) (time : Rational) :
    transform (Matrix2.RationalFunctions.eval (Point.environment (⟨0, time⟩ : Point Rational))
      (capPartials.get quarter).jacobian) (⟨0, -1⟩ : Point Rational) = ⟨0, 0⟩ := by
  have fromOriginal (map : RationalMap) (original : map = Sector.Cap.Map.ofPrepared (preparations.get quarter))
      (expressions : RationalMap.Expressions map) :
      transform (Matrix2.RationalFunctions.eval (Point.environment (⟨0, time⟩ : Point Rational))
        expressions.jacobian) (⟨0, -1⟩ : Point Rational) = ⟨0, 0⟩ := by
    cases original
    rewrite [Sector.Cap.Map.jacobian_eval]
    apply Point.ext <;>
      dsimp only [transform, Sector.Cap.Differential.jacobian, Sector.Cap.Differential.timePartial, scale] <;> ring1
  exact fromOriginal _ (cap_original quarter) (capPartials.get quarter)

/-- The same supplied cap arc starts at its original quadrant axis. -/
private theorem cap_arc_start (quarter : Quadrant) :
    Sector.Radial.arcPoint (preparations.get quarter) 0 = Quadrant.axis quarter := by
  rewrite [Sector.Radial.arcPoint_eq, boundaries.arc_coordinates]
  exact congrArg (Quadrant.rotate quarter)
    (by decide : (⟨(1 - (0 : Rational) ^ 2) / (0 ^ 2 + 1), (2 * 0) / (0 ^ 2 + 1)⟩ : Point Rational) = ⟨1, 0⟩)

/-- The cap target's time-zero side has its actual zero scale velocity. -/
private theorem cap_initial_velocity (quarter : Quadrant) (factor : Rational) :
    transform (Matrix2.RationalFunctions.eval (Point.environment (⟨factor, 0⟩ : Point Rational))
      (capPartials.get quarter).jacobian) (⟨1, 0⟩ : Point Rational) = ⟨0, 0⟩ := by
  have fromOriginal (map : RationalMap) (original : map = Sector.Cap.Map.ofPrepared (preparations.get quarter))
      (expressions : RationalMap.Expressions map) :
      transform (Matrix2.RationalFunctions.eval (Point.environment (⟨factor, 0⟩ : Point Rational))
        expressions.jacobian) (⟨1, 0⟩ : Point Rational) = ⟨0, 0⟩ := by
    cases original
    rewrite [Sector.Cap.Map.jacobian_eval]
    dsimp only [Sector.Cap.Differential.jacobian, Sector.Cap.Differential.scalePartial]
    rewrite [cap_arc_start]
    apply Point.ext <;> dsimp only [transform, displacement] <;> ring1
  exact fromOriginal _ (cap_original quarter) (capPartials.get quarter)

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)

/-- All three original collapsed native cell slots retain full zero-Jacobian side provenance.

The source phi chart stays invertible. Actual zero target boundary
velocities are pulled through that same chart to the original inverse
regions; determinant zero alone is not used as a velocity certificate.
-/
public theorem nativeTwo_collapsed_geometry (quarter : Quadrant)
    (occurrence : Fin 2 × Fin 4) (member : occurrence ∈ [(0, 3), (1, 0), (1, 3)]) :
    Scaled.Sources.CollapsedGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2) occurrence.1 occurrence.2 := by
  have actual : occurrence = (0, 3) ∨ occurrence = (1, 0) ∨ occurrence = (1, 3) := by
    cases member with
    | head => exact Or.inl rfl
    | tail _ rest =>
      cases rest with
      | head => exact Or.inr (Or.inl rfl)
      | tail _ rest =>
        cases rest with
        | head => exact Or.inr (Or.inr rfl)
        | tail _ absent => cases absent
  rcases actual with rfl | rfl | rfl
  · intro time lower upper
    let point : Point Rational := ⟨0, 1 - time⟩
    have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have remainingUpper : 1 - time ≤ 1 :=
      (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
    have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
      ⟨show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide, remaining, remainingUpper⟩
    have defined : (Curvature.triangleMaps.get quarter).Defined point := by
      rewrite [Curvature.triangle_original]
      exact Radial.Map.defined _ _
    have target := (Integral.contains (Curvature.triangle_original quarter) point inside).1
    have domain := preimage_region_domain quarter (areaCaches.get quarter).inverse (triangleRegion quarter)
      point defined target
    refine ⟨point, ⟨0, -1⟩, domain.1, ?_, by decide, ?_⟩
    · apply Canonical.ext
      · change (0 : Rational) = 0 + (time * (0 - 0) - 0 * (0 - 1))
        ring1
      · change 1 - time = 1 + (time * (0 - 1) + 0 * (0 - 0))
        ring1
    · exact preimage_velocity_zero quarter (caches.2.get quarter) (areaCaches.get quarter).inverse
        (areaCaches.get quarter).inverseExpressions.get (Curvature.trianglePartials.get quarter)
        (triangleRegion quarter) point ⟨0, -1⟩ defined target (triangle_collapsed_velocity quarter (1 - time))
  · intro time lower upper
    let point : Point Rational := ⟨time, 0⟩
    have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
      ⟨lower, upper, show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide⟩
    have defined : (capMaps quarter).Defined point := by
      rewrite [cap_original]
      exact Sector.Cap.Map.defined _ _
    have target := (Sector.Cap.Integral.contains (preparations.get quarter) (cap_original quarter) point inside).1
    have domain := preimage_region_domain quarter (areaCaches.get quarter).inverse (capRegion quarter)
      point defined target
    refine ⟨point, ⟨1, 0⟩, domain.1, ?_, by decide, ?_⟩
    · apply Canonical.ext
      · change time = 0 + (time * (1 - 0) - 0 * (0 - 0))
        ring1
      · change (0 : Rational) = 0 + (time * (0 - 0) + 0 * (1 - 0))
        ring1
    · exact preimage_velocity_zero quarter (caches.2.get quarter) (areaCaches.get quarter).inverse
        (areaCaches.get quarter).inverseExpressions.get (capPartials.get quarter) (capRegion quarter)
        point ⟨1, 0⟩ defined target (cap_initial_velocity quarter time)
  · intro time lower upper
    let point : Point Rational := ⟨0, 1 - time⟩
    have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have remainingUpper : 1 - time ≤ 1 :=
      (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
    have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
      ⟨show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide, remaining, remainingUpper⟩
    have defined : (capMaps quarter).Defined point := by
      rewrite [cap_original]
      exact Sector.Cap.Map.defined _ _
    have target := (Sector.Cap.Integral.contains (preparations.get quarter) (cap_original quarter) point inside).1
    have domain := preimage_region_domain quarter (areaCaches.get quarter).inverse (capRegion quarter)
      point defined target
    refine ⟨point, ⟨0, -1⟩, domain.1, ?_, by decide, ?_⟩
    · apply Canonical.ext
      · change (0 : Rational) = 0 + (time * (0 - 0) - 0 * (0 - 1))
        ring1
      · change 1 - time = 1 + (time * (0 - 1) + 0 * (0 - 0))
        ring1
    · exact preimage_velocity_zero quarter (caches.2.get quarter) (areaCaches.get quarter).inverse
        (areaCaches.get quarter).inverseExpressions.get (capPartials.get quarter) (capRegion quarter)
        point ⟨0, -1⟩ defined target (cap_collapsed_velocity quarter (1 - time))

open Purelib.Data.List
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The three retained active occurrences keep their native two-cell and four-side indices. -/
@[expose] public def nativeBoundaryLabel (side : Fin 3) : Fin 2 × Fin 4 :=
  if side.val = 0 then (0, 0) else if side.val = 1 then (1, 1) else (0, 2)

/-- A genuine original cell-side step keeps both original bounded mesh vertices. -/
public abbrev NativeBoundaryStep (first last : Fin 3) :=
  { occurrence : Fin 2 × Fin 4 //
    ((nativeTwoCells.get occurrence.1).boundaryEdge occurrence.2) = ⟨first, last⟩ }

/-- The same active native cell sides form their actual three-step closed boundary. -/
public def nativeBoundaryWalk : Path NativeBoundaryStep (fun _ => True) (0 : Fin 3) [1, 2, 0] :=
  .cons ⟨(0, 0), rfl⟩ (.cons ⟨(1, 1), rfl⟩ (.cons ⟨(0, 2), rfl⟩ (.nil 0 True.intro)))

/-- Reading the saved path returns precisely the original active three-occurrence word. -/
public theorem nativeBoundaryWalk_labels :
    nativeBoundaryWalk.readSteps (fun step => step.val) = List.ofFn nativeBoundaryLabel := by rfl

/-- An active original cell occurrence has the same retained physical side curve and first jet. -/
public theorem nativeBoundaryLabel_jets (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (nativeSide quarter side).1.point time =
        (((nativeTwoCurves quarter).get (nativeBoundaryLabel side).1).get (nativeBoundaryLabel side).2).point time ∧
      (nativeSide quarter side).2.1.differential.tangent time =
        (((nativeTwoDifferentials quarter).get (nativeBoundaryLabel side).1).get
          (nativeBoundaryLabel side).2).tangent time := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

/-- Each active original programme is the same saved native side programme. -/
private theorem nativeBoundaryLabel_program (quarter : Quadrant) (side : Fin 3) :
    Family.SourceComparison.occurrenceProgram (nativeTwoPrograms quarter) (nativeBoundaryLabel side) =
      connectionProgram quarter side := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
  all_goals rfl

/-- Every original collapsed cell programme retains its genuine exact-zero admission. -/
public theorem nativeBoundary_collapsed_admitted (quarter : Quadrant)
    (occurrence : Fin 2 × Fin 4) (member : occurrence ∈ [(0, 3), (1, 0), (1, 3)]) :
    (Family.SourceComparison.occurrenceProgram (nativeTwoPrograms quarter) occurrence).Admits (fun _ => 0) := by
  have original : Family.SourceComparison.occurrenceProgram (nativeTwoPrograms quarter) occurrence =
      Phases.Source.program := by
    cases member with
    | head => rfl
    | tail _ rest =>
      cases rest with
      | head => rfl
      | tail _ rest =>
        cases rest with
        | head => rfl
        | tail _ absent => cases absent
  exact Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits (fun _ => 0)) original)
    Phases.Source.zero_admitted

/-- The same old zero programme admits the actual normalized native side curve expression. -/
public theorem nativeBoundary_intrinsic_admitted (quarter : Quadrant) (side : Fin 3) :
    Phases.Source.program.Admits
      (Geodesic.curveExpression (compact_density_on quarter).factorization
        (sourceExpressions.get quarter).2 (nativeSide quarter side).2.1.differential
        (nativeSide quarter side).2.2 0 1) := by
  apply Phases.Source.zero_admitted.congr
  intro time lower upper
  have normalized : (0 : Rational) + (1 - 0) * time = time := by ring1
  dsimp only [Geodesic.curveExpression]
  rewrite [normalized]
  change (0 : Canonical) = (⟨Geodesic.expressionValue
    (compact_density_on quarter).factorization (sourceExpressions.get quarter).2
    ((nativeSide quarter side).2.1.chartPoint time) ((nativeSide quarter side).2.1.chartTangent time)
    ((nativeSide quarter side).2.1.chartTangent time)
    ⟨((nativeSide quarter side).2.2.tangent time).re,
      ((nativeSide quarter side).2.2.tangent time).im⟩, 0⟩ : Canonical) *
      ⟨1 - 0, 0⟩
  rewrite [native_side_zero quarter side time lower upper]
  exact (by decide : (0 : Canonical) = (⟨0, 0⟩ : Canonical) * ⟨(1 : Rational) - 0, 0⟩)

/-- The original varying native metric is admitted along every actual retained boundary point. -/
public theorem nativeBoundary_metric_admitted (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (compactMetrics.get quarter).Admitted ((nativeSide quarter side).2.1.chartPoint time) :=
  compact_admitted quarter (caches.2.get quarter) _ (native_side_inside quarter side time lower upper)

/-- The exact original metric, connection and first-jet value family along the three genuine native sides. -/
@[expose]
public def NativeBoundaryValues (quarter : Quadrant) :=
  ∀ (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
    Connection.Values (sourceExpressions.get quarter).2 ((nativeSide quarter side).2.1.chartPoint time)
      (nativeBoundary_metric_admitted quarter side time lower upper)

/-- Read the same retained native expression banks through one shared value-family callback. -/
@[expose] public def nativeBoundaryValues (quarter : Quadrant) : NativeBoundaryValues quarter :=
  fun side time lower upper => Connection.Values.ofExpressions (sourceExpressions.get quarter).2
    ((nativeSide quarter side).2.1.chartPoint time) (nativeBoundary_metric_admitted quarter side time lower upper)

/-- The actual retained side value gives its same local positive-density parameter map. -/
@[expose] public def nativeBoundaryChange (quarter : Quadrant) (values : NativeBoundaryValues quarter)
    (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  (compact_density_on quarter).parameterMap (values side time lower upper).data
    (native_side_inside quarter side time lower upper)

/-- The same retained side value gives its aligned local frame without a global density extension. -/
public def nativeBoundaryFrame (quarter : Quadrant) (values : NativeBoundaryValues quarter)
    (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
  (compact_density_on quarter).frame (values side time lower upper).data
    (native_side_inside quarter side time lower upper)

/-- The actual native image has its physical velocity and acceleration in the same retained local frame. -/
public theorem nativeBoundary_image_jets (quarter : Quadrant) (values : NativeBoundaryValues quarter)
    (side : Fin 3) (image : Image quarter (sideSlot side) false)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Geodesic.Source.Framed.PositionEquation (nativeSide quarter side).2.1.differential image.2
      (nativeBoundaryFrame quarter values side time lower upper) time ∧
    Geodesic.Source.Framed.TangentEquation (nativeSide quarter side).2.1.differential
      (nativeSide quarter side).2.2 image.2 (values side time lower upper).connection
      (nativeBoundaryFrame quarter values side time lower upper) time := by
  let row := caches.2.get quarter
  let data := RationalMap.Differential.ofPoint row.expressions _
    (row_admitted quarter row _ (native_side_inside quarter side time lower upper))
  let inverse := RationalMap.InverseDerivatives.ofExpressions row.expressions
  let partials := RationalMap.FirstDerivatives.ofMap
    (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side)) image.1.coordinates.val)
  have actual := side_image_jet quarter side image partials (RationalMap.FirstDerivatives.ofMap_equations _)
    time lower upper data inverse (RationalMap.InverseDerivatives.Values.ofPoint inverse data)
    (values side time lower upper).data (values side time lower upper).connection
    (nativeBoundaryFrame quarter values side time lower upper)
  have normalized : (0 : Rational) + (1 - 0) * time = time := by ring1
  constructor
  · dsimp only [Geodesic.Source.Framed.PositionEquation]
    rewrite [normalized]
    exact actual.1
  · dsimp only [Geodesic.Source.Framed.TangentEquation]
    rewrite [normalized]
    exact actual.2

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The original side-slot reader selects the same chronological physical side in this independent word. -/
public theorem nativeBoundary_side_slot (side : Fin 3) : CoframeSources.side side = sideSlot side := by
  rcases (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side with rfl | rfl | rfl
  all_goals rfl

/-- Each actual vertex keeps the preceding original exterior occurrence. -/
public theorem nativeBoundary_exterior_slot (position : Fin 3) :
    CoframeSources.exterior position = exteriorSlot
      (Purelib.Topology.Surface.Triangulation.Corner.previousPosition position) := by
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  all_goals rfl

/-- The complete original three-entry angular fold retains its actual side order. -/
@[expose]
public def CoveredAngularSides (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  Sum.ObservedFold
    (fun side : Fin 3 => (imageAngularObservation quarter images scans sources (CoframeSources.side side)).output)
    (fun side => (imageAngularObservation quarter images scans sources (CoframeSources.side side)).geometric) [0, 1, 2]

/-- The original active-cell complete observations retain their three-side order. -/
@[expose]
public def CoveredConnections (quarter : Quadrant) :=
  Sum.ObservedFold
    (fun side : Fin 3 => (nativeTwoObservations quarter (nativeBoundaryLabel side).1
      (nativeBoundaryLabel side).2).output)
    (fun side => (nativeTwoObservations quarter (nativeBoundaryLabel side).1
      (nativeBoundaryLabel side).2).geometric) [0, 1, 2]

/-- The complete original exterior fold retains actual vertex order zero, one and two. -/
@[expose]
public def CoveredExteriors (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  Sum.ObservedFold
    (fun position : Fin 3 => (imageAngularObservation quarter images scans sources
      (CoframeSources.exterior position)).output)
    (fun position => (imageAngularObservation quarter images scans sources
      (CoframeSources.exterior position)).geometric) [0, 1, 2]

/-- The original corner heads and shared genuine quarter sampler retain their complete vertex-ordered fold. -/
@[expose]
public def CoveredCorners (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (corners : NativeCornerSourceBank quarter images scans sources) :=
  Sum.ObservedFold (fun position : Fin 3 => (corners.get position).1) (fun _ => meshQuarterView) [0, 1, 2]

/-- Whole subfold adoption preserves original angular and connection heads and builds only missing fold caches.

The side angular whole and native connection whole are already retained.
Their original complete per-entry observations supply only missing
geometric sums and comparison controllers. The exterior aggregate has
its distinct actual vertex order; no old chronological head is relabelled.
-/
@[noinline] public def prepareCoveredPhysicalFolds (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (angularHead : CoherentNamed)
    (angularOriginal : angularHead = Sum.sumList ([0, 1, 2].map
      (fun side : Fin 3 => (imageAngularObservation quarter images scans sources (sideSlot side)).output)))
    (cached : Option (CoveredAngularSides quarter images scans sources × CoveredConnections quarter ×
      CoveredExteriors quarter images scans sources)) :
    CoveredAngularSides quarter images scans sources × CoveredConnections quarter ×
      CoveredExteriors quarter images scans sources :=
  match cached with
  | some retained => retained
  | none =>
    let angularHeads := fun side : Fin 3 =>
      (imageAngularObservation quarter images scans sources (CoframeSources.side side)).output
    let angularViews := fun side : Fin 3 =>
      (imageAngularObservation quarter images scans sources (CoframeSources.side side)).geometric
    let angularView := Sum.geometricList ([0, 1, 2].map angularViews)
    let angularCompared := Sum.equivalent_geometric_ofHeadComparisons angularHeads angularViews
      (fun side => (imageAngularObservation quarter images scans sources (CoframeSources.side side)).comparison)
      [0, 1, 2] angularHead angularView angularOriginal rfl
    let angular : CoveredAngularSides quarter images scans sources :=
      ⟨angularHead, angularView, angularCompared, angularOriginal, rfl⟩
    let connectionHeads := fun side : Fin 3 =>
      (nativeTwoObservations quarter (nativeBoundaryLabel side).1 (nativeBoundaryLabel side).2).output
    let connectionViews := fun side : Fin 3 =>
      (nativeTwoObservations quarter (nativeBoundaryLabel side).1 (nativeBoundaryLabel side).2).geometric
    let connectionView := Sum.geometricList ([0, 1, 2].map connectionViews)
    let connectionCompared := Sum.equivalent_geometric_ofHeadComparisons connectionHeads connectionViews
      (fun side => (nativeTwoObservations quarter (nativeBoundaryLabel side).1 (nativeBoundaryLabel side).2).comparison)
      [0, 1, 2] (connectionWhole quarter) connectionView (connection_whole_heads quarter) rfl
    let connection : CoveredConnections quarter :=
      ⟨connectionWhole quarter, connectionView, connectionCompared, connection_whole_heads quarter, rfl⟩
    let exterior : CoveredExteriors quarter images scans sources := Sum.observedFold
      (fun position => (imageAngularObservation quarter images scans sources (CoframeSources.exterior position)).output)
      (fun position =>
        (imageAngularObservation quarter images scans sources (CoframeSources.exterior position)).geometric)
      (fun position =>
        (imageAngularObservation quarter images scans sources (CoframeSources.exterior position)).comparison)
      [0, 1, 2]
    (angular, connection, exterior)

/-- The original corner whole adopts its saved source heads and genuine quarter samplers. -/
@[noinline] public def coveredCornerFold (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (corners : NativeCornerSourceBank quarter images scans sources) (head : CoherentNamed)
    (original : head = Sum.sumList ([0, 1, 2].map (fun position : Fin 3 => (corners.get position).1))) :
    CoveredCorners quarter images scans sources corners :=
  let heads := fun position : Fin 3 => (corners.get position).1
  let views := fun _ : Fin 3 => meshQuarterView
  let geometric := Sum.geometricList ([0, 1, 2].map views)
  let compared := fun position : Fin 3 => (corners.get position).2.val.trans
    (Sum.headEquivalent (Realized.Canonical.canonicalHeads 0) meshQuarterView rfl)
  ⟨head, geometric, Sum.equivalent_geometric_ofHeadComparisons heads views compared [0, 1, 2]
    head geometric original rfl, original, rfl⟩

/-- Actual native cell, side and independent angular caches construct the original physical face input.

The retained source metric and local density remain the same phi row.
Both area programmes, all eight cell-side programmes and all six angular
observations are original owners. Missing subfolds and point values are
supplied complete caches, with actual matrix-jet and collapsed-boundary
geometry derived from the retained native and target maps. The curvature
head is the negation of this exact native area aggregate; its comparison
to the older unpadded area whole remains a separate controller.
-/
@[expose, noinline] public def coveredPhysicalInputs (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole)
    (values : NativeBoundaryValues quarter)
    (angularSides : CoveredAngularSides quarter images scans sources)
    (connections : CoveredConnections quarter)
    (exteriors : CoveredExteriors quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoveredCorners quarter images scans sources corners)
    (excess : CoherentNamed)
    (excessOriginal : excess = CoherentNamed.add cornerWhole.value (CoherentNamed.neg Weights.Euler.half)) :
    CoframeSources.WordPhysicalInputs 1 := {
  word := {
    segments := {
      curves := coveredCurves quarter images
      targets := coveredRoots quarter images
      scans := coveredScans quarter images scans
      programs := coveredPrograms quarter images scans sources
      observations := coveredObservations quarter images scans sources
    }
    period := {
      canonical := Realized.Canonical.canonical
      periodProgram := Closed.canonicalPeriod
      periodView := Realized.Canonical.canonicalFolds
    }
    whole := whole
    wordInputs := input
    path := source_closed_path quarter images scans
    full := source_full_turn quarter phase images scans
  }
  filling := {
    cellCount := 2
    cells := fun cell => {
      metric := {
        metric := compactMetrics.get quarter
        partials := (sourceExpressions.get quarter).1
        connection := (sourceExpressions.get quarter).2
        curvature := (sourceForms.get quarter).1
        parameter := 1
        density := Sector.Triangle.compactDensity quarter (compactMetrics.get quarter)
        factor := (compact_density_on quarter).factorization
        scaled := (sourceForms.get quarter).2.1
      }
      geometry := {
        box := Box.unit
        horizontal := nativeTwoCoefficients quarter 0 cell
        vertical := nativeTwoCoefficients quarter 1 cell
        region := ((nativeTwoRegions quarter).get cell).1
        regionPartials := ((nativeTwoRegions quarter).get cell).2
        family := nativeTwoFamilies quarter cell
        areaScale := 64
      }
    }
    sources := {
      areaPrograms := nativeTwoAreas quarter
      sidePrograms := nativeTwoPrograms quarter
      curvatureSources := nativeTwoSources quarter
    }
    mesh := {
      vertexCount := 3
      meshCells := nativeTwoCells
      cellWord := [0, 1]
      area := nativeTwoSums.get quarter
      cellCurves := nativeTwoCurves quarter
      cellDifferentials := nativeTwoDifferentials quarter
      cellHeads := nativeTwoHeads quarter
      cellHeadOriginal := nativeTwoHeads_original quarter
      cellViews := nativeTwoViews quarter
      cellViewsOriginal := nativeTwoViews_original quarter
    }
    walk := {
      Vertex := Fin 3
      Step := NativeBoundaryStep
      Included := fun _ => True
      start := 0
      vertices := [1, 2, 0]
      walk := nativeBoundaryWalk
      active := fun step => step.val
    }
    incidence := {
      collapsed := [(0, 3), (1, 0), (1, 3)]
      collapsedGeometry := nativeTwo_collapsed_geometry quarter
      collapsedAdmitted := nativeBoundary_collapsed_admitted quarter
      pairs := nativePairs
      incidence := by
        rewrite [nativeBoundaryWalk_labels]
        exact nativeTwo_incidence
      seamOpposite := by
        intro pair member
        have original : pair = ((0, 1), (1, 2)) := by
          cases member with
          | head => rfl
          | tail _ absent => cases absent
        cases original
        exact native_inner_opposite quarter
    }
  }
  physicalMetric := {
    metric := compactMetrics.get quarter
    partials := (sourceExpressions.get quarter).1
    connection := (sourceExpressions.get quarter).2
    curvature := (sourceForms.get quarter).1
    density := Sector.Triangle.compactDensity quarter (compactMetrics.get quarter)
    factor := (compact_density_on quarter).factorization
    scaled := (sourceForms.get quarter).2.1
  }
  sides := fun side => {
    curve := (nativeSide quarter side).1
    data := (nativeSide quarter side).2.1.differential
    acceleration := (nativeSide quarter side).2.2
    point := fun time => (nativeSide quarter side).2.1.chartPoint time
    pointAt := fun time lower upper => {
      metric := {
        pointOriginal := by
          have normalized : (0 : Rational) + (1 - 0) * time = time := by ring1
          rewrite [normalized]
          rfl
        domain := by
          have normalized : (0 : Rational) + (1 - 0) * time = time := by ring1
          rewrite [normalized]
          exact native_side_defined quarter side time
        nonzero := by
          have normalized : (0 : Rational) + (1 - 0) * time = time := by ring1
          rewrite [normalized]
          exact native_side_nonzero quarter side time lower upper
            (RationalMap.Differential.ofPoint (caches.2.get quarter).expressions _
              (row_admitted quarter (caches.2.get quarter) _
                (native_side_inside quarter side time lower upper)))
        metricDomain := nativeBoundary_metric_admitted quarter side time lower upper
        pointData := (values side time lower upper).data
        partialsRetained := (values side time lower upper).retained
        connection := (values side time lower upper).connection
        differential := (values side time lower upper).differential
      }
      frame := {
        change := nativeBoundaryChange quarter values side time lower upper
        frame := nativeBoundaryFrame quarter values side time lower upper
        parameterEq := (compact_density_on quarter).parameterMap_factor (values side time lower upper).data
          (native_side_inside quarter side time lower upper)
        positionEq := by
          rewrite [nativeBoundary_side_slot]
          exact (nativeBoundary_image_jets quarter values side (images.get (sideSlot side))
            time lower upper).1
        tangentEq := by
          rewrite [nativeBoundary_side_slot]
          exact (nativeBoundary_image_jets quarter values side (images.get (sideSlot side))
            time lower upper).2
      }
    }
    intrinsicProgram := Phases.Source.program
    intrinsicAdmitted := nativeBoundary_intrinsic_admitted quarter side
    intrinsicObservation := PhysicalSources.Intrinsic.zeroObserved
  }
  alignment := {
    cellAdmitted := nativeTwo_admitted quarter
    labels := nativeBoundaryLabel
    walkReadback := nativeBoundaryWalk_labels
    cellPoint := fun side time _lower _upper => (nativeBoundaryLabel_jets quarter side time).1
    cellTangent := fun side time _lower _upper => (nativeBoundaryLabel_jets quarter side time).2
    coarsePrograms := ()
    connectionObservations := fun side => nativeTwoObservations quarter (nativeBoundaryLabel side).1
      (nativeBoundaryLabel side).2
    groupedObservations := PUnit.unit
  }
  folds := {
    intrinsicWhole := nativeIntrinsicFold
    angularSides := angularSides
    connectionWhole := connections
    exteriorWhole := exteriors
  }
  cornerExcess := {
    positiveCurvature := CoherentNamed.neg (nativeTwoSums.get quarter).area
    positiveOriginal := rfl
    half := Weights.Euler.half
    twiceHalf := Weights.Euler.twiceHalf
    cornerHeads := fun position => (corners.get position).1
    cornerViews := fun _ => meshQuarterView
    cornerOriginal := by
      intro position
      rewrite [nativeBoundary_exterior_slot]
      exact (corners.get position).2.property
    cornerWhole := cornerWhole
    excess := excess
    excessOriginal := excessOriginal
  }
}

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- The actual native physical face consumes and returns the same original derived source-reading rows.

The original scalar, metric, curve, source and complete observation
parents remain the retained nominal input. Its Green/frame comparison
uses the supplied genuine reading cache, which also remains available to
individual corner and vertex consumers. No second raw word-period
construction or desired local physical comparison is supplied.
-/
@[noinline] private def coveredPhysicalMeaning_from (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole) (rows : input.Readings)
    (values : NativeBoundaryValues quarter)
    (angularSides : CoveredAngularSides quarter images scans sources)
    (connections : CoveredConnections quarter)
    (exteriors : CoveredExteriors quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoveredCorners quarter images scans sources corners)
    (excess : CoherentNamed)
    (excessOriginal : excess = CoherentNamed.add cornerWhole.value (CoherentNamed.neg Weights.Euler.half)) :
    input.Readings × (CoframeSources.WordPhysicalInputs 1 ×
      NamedEquivalent excess.name
        (CoherentNamed.add (CoherentNamed.neg (nativeTwoSums.get quarter).area) nativeIntrinsicFold.value).name) :=
  let retained := coveredPhysicalInputs quarter phase images scans sources whole input values
    angularSides connections exteriors corners cornerWhole excess excessOriginal
  (rows, retained, retained.curvature_geodesic_excess_from rows)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- The same native covered-region curvature output compares with the independently retained target-region total.

Native Green sewing uses the actual inverse-phi two-cell bank and its
original physical boundary observations. The original target triangle/cap
Green bank supplies the independent reference route. Their genuine moving
frame correction has zero whole primitive reading; its individual source
terms are retained. No Euler, period, desired integral or area alias
comparison is used as a premise.
-/
@[noinline] public def compareReferenceTotal (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole)
    (values : NativeBoundaryValues quarter)
    (angularSides : CoveredAngularSides quarter images scans sources)
    (connections : CoveredConnections quarter)
    (exteriors : CoveredExteriors quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoveredCorners quarter images scans sources corners)
    (excess : CoherentNamed)
    (excessOriginal : excess = CoherentNamed.add cornerWhole.value (CoherentNamed.neg Weights.Euler.half))
    (retained : CoframeSources.WordPhysicalInputs 1)
    (retainedOriginal : retained = coveredPhysicalInputs quarter phase images scans sources whole input values
      angularSides connections exteriors corners cornerWhole excess excessOriginal) :
    NamedEquivalent retained.curvatureHead.name
      (CoherentNamed.neg (CoherentNamed.add (Signed.trianglePrograms.get quarter).output
      Signed.capProgram.output)).name := by
  cases retainedOriginal
  have native : NamedEquivalent (nativeTwoSums.get quarter).area.name connections.value.name :=
    (coveredPhysicalInputs quarter phase images scans sources whole input values
      angularSides connections exteriors corners cornerWhole excess excessOriginal).area_boundary
  have headOriginal : connections.value = connectionWhole quarter :=
    connections.value_eq.trans (connection_whole_heads quarter).symm
  let aligned : NamedEquivalent connections.value.name (connectionWhole quarter).name :=
    Eq.mp (congrArg (fun head : CoherentNamed => NamedEquivalent connections.value.name head.name) headOriginal)
      (NamedEquivalent.refl _)
  let reference : NamedEquivalent (nativeTwoSums.get quarter).area.name (areaWhole quarter).name :=
    native.trans (aligned.trans ((connectionWhole_arc quarter).trans (areaWhole_arc quarter).symm))
  let positive := coherentNeg_respects (nativeTwoSums.get quarter).area (areaWhole quarter) reference
  change NamedEquivalent (CoherentNamed.neg (nativeTwoSums.get quarter).area).name _
  exact Eq.mp (congrArg (fun head : CoherentNamed =>
    NamedEquivalent (CoherentNamed.neg (nativeTwoSums.get quarter).area).name (CoherentNamed.neg head).name)
      (areaWhole_programs quarter)) positive

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- The actual native physical word meets at each original mesh vertex.

The supplied physical input is the original covered construction, including its
saved point and boundary owners. Its three meetings follow from the retained
native side endpoints, including the final spatial return.
-/
public theorem coveredPhysicalInputs_meetings (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole)
    (values : NativeBoundaryValues quarter)
    (angularSides : CoveredAngularSides quarter images scans sources)
    (connections : CoveredConnections quarter)
    (exteriors : CoveredExteriors quarter images scans sources)
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoveredCorners quarter images scans sources corners)
    (excess : CoherentNamed)
    (excessOriginal : excess = CoherentNamed.add cornerWhole.value (CoherentNamed.neg Weights.Euler.half))
    (retained : CoframeSources.WordPhysicalInputs 1)
    (retainedOriginal : retained = coveredPhysicalInputs quarter phase images scans sources whole input values
      angularSides connections exteriors corners cornerWhole excess excessOriginal) :
    (retained.sides 0).point 1 = (retained.sides 1).point 0 ∧
      (retained.sides 1).point 1 = (retained.sides 2).point 0 ∧
      (retained.sides 2).point 1 = (retained.sides 0).point 0 := by
  cases retainedOriginal
  change (nativeSide quarter 0).2.1.chartPoint 1 = (nativeSide quarter 1).2.1.chartPoint 0 ∧
    (nativeSide quarter 1).2.1.chartPoint 1 = (nativeSide quarter 2).2.1.chartPoint 0 ∧
    (nativeSide quarter 2).2.1.chartPoint 1 = (nativeSide quarter 0).2.1.chartPoint 0
  exact ⟨(native_side_vertices quarter 0).2.trans (native_side_vertices quarter 1).1.symm,
    (native_side_vertices quarter 1).2.trans (native_side_vertices quarter 2).1.symm,
    (native_side_vertices quarter 2).2.trans (native_side_vertices quarter 0).1.symm⟩

/-- The original native side map reads its same retained side point. -/
public theorem nativeSide_base_point (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    ((nativeSide quarter side).2.1.rationalMap 0).eval ⟨time, 0⟩ =
      (nativeSide quarter side).2.1.chartPoint time := by
  have original := (nativeSide quarter side).2.1.rationalMap_eval 0 ⟨time, 0⟩
    (native_side_defined quarter side time)
  rewrite [Point.environment_zero] at original
  exact original

/-- The three original native side maps meet in their original chronological order.

The map evaluations use the original positional preparations and denominator
domains. Their common endpoints are the same retained native mesh vertices.
-/
public theorem nativeSide_base_meetings (quarter : Quadrant) :
    ((nativeSide quarter 0).2.1.rationalMap 0).eval ⟨1, 0⟩ =
        ((nativeSide quarter 1).2.1.rationalMap 0).eval ⟨0, 0⟩ ∧
      ((nativeSide quarter 1).2.1.rationalMap 0).eval ⟨1, 0⟩ =
        ((nativeSide quarter 2).2.1.rationalMap 0).eval ⟨0, 0⟩ ∧
      ((nativeSide quarter 2).2.1.rationalMap 0).eval ⟨1, 0⟩ =
        ((nativeSide quarter 0).2.1.rationalMap 0).eval ⟨0, 0⟩ := by
  constructor
  · exact (nativeSide_base_point quarter 0 1).trans
      ((native_side_vertices quarter 0).2.trans
        ((native_side_vertices quarter 1).1.symm.trans (nativeSide_base_point quarter 1 0).symm))
  constructor
  · exact (nativeSide_base_point quarter 1 1).trans
      ((native_side_vertices quarter 1).2.trans
        ((native_side_vertices quarter 2).1.symm.trans (nativeSide_base_point quarter 2 0).symm))
  · exact (nativeSide_base_point quarter 2 1).trans
      ((native_side_vertices quarter 2).2.trans
        ((native_side_vertices quarter 0).1.symm.trans (nativeSide_base_point quarter 0 0).symm))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
