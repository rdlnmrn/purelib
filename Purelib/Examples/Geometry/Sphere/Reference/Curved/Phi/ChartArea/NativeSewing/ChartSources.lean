module

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Area
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area.FrameChange
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Physical
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Boundary
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Tactic.Ring

/-!
# Physical chart area for the retained sphere cells

The two native preimage cells use the original phi chart, its cached third
derivatives, the stereographic metric and their original physical target maps.
-/

public section

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection.Scaled
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The original triangle and cap maps retain their actual common parameter-box domains. -/
private theorem nativeTwo_domain (quarter : Quadrant) (cell : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) :
    ((nativeTwoRegions quarter).get cell).1.Defined ⟨point.re, point.im⟩ ∧
      Sector.Triangle.Contains quarter
        (((nativeTwoRegions quarter).get cell).1.eval ⟨point.re, point.im⟩) := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · have defined : (Curvature.triangleMaps.get quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
      rewrite [Curvature.triangle_original]
      exact Sector.Triangle.Radial.Map.defined quarter _
    exact preimage_region_domain quarter (areaCaches.get quarter).inverse (triangleRegion quarter) _ defined
      (Sector.Triangle.Integral.contains (Curvature.triangle_original quarter) _ inside).1
  · have defined : (capMaps quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
      rewrite [cap_original]
      exact Sector.Cap.Map.defined (preparations.get quarter) _
    exact preimage_region_domain quarter (areaCaches.get quarter).inverse (capRegion quarter) _ defined
      (Sector.Cap.Integral.contains (preparations.get quarter) (cap_original quarter) _ inside).1

/-- The original phi expression bank is admitted at each retained native cell point. -/
private theorem nativeTwo_chart_admitted (quarter : Quadrant) (cell : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) :
    (caches.2.get quarter).expressions.Admitted (((nativeTwoRegions quarter).get cell).1.eval ⟨point.re, point.im⟩) :=
  row_admitted quarter (caches.2.get quarter) _ (nativeTwo_domain quarter cell point inside).2

/-- The chart differential reads the original row at the original preimage point. -/
private def nativeTwo_chart_data (quarter : Quadrant) (cell : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) :
    RationalMap.Differential (caches.2.get quarter).expressions _
      (nativeTwo_chart_admitted quarter cell point inside) :=
  RationalMap.Differential.ofPoint _ _ _

/-- The physical image of each original native cell uses its original target region map. -/
private def nativeTwoTargets (quarter : Quadrant) (cell : Fin 2) : RationalMap :=
  Fin.cases (Curvature.triangleMaps.get quarter) (fun _ => capMaps quarter) cell

/-- Each original target retains its own expression bank. -/
private def nativeTwoTargetExpressions (quarter : Quadrant) (cell : Fin 2) :
    RationalMap.Expressions (nativeTwoTargets quarter cell) :=
  Fin.cases (Curvature.trianglePartials.get quarter) (fun _ => capPartials.get quarter) cell

/-- The original target maps are defined on their complete unit boxes. -/
private theorem nativeTwo_target_defined (quarter : Quadrant) (cell : Fin 2) (point : Canonical)
    (_inside : Box.unit.Contains point) : (nativeTwoTargets quarter cell).Defined ⟨point.re, point.im⟩ := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · change (Curvature.triangleMaps.get quarter).Defined _
    rewrite [Curvature.triangle_original]
    exact Sector.Triangle.Radial.Map.defined quarter _
  · change (capMaps quarter).Defined _
    rewrite [cap_original]
    exact Sector.Cap.Map.defined (preparations.get quarter) _

/-- The original target map, phi chart and preimage retain their actual point and Jacobian laws. -/
private theorem nativeTwo_target_geometry (quarter : Quadrant) (cell : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) :
    (nativeTwoTargets quarter cell).eval ⟨point.re, point.im⟩ =
        (nativeTwo_chart_data quarter cell point inside).image ∧
      Matrix.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
          (nativeTwoTargetExpressions quarter cell).jacobian =
        Matrix.mul (nativeTwo_chart_data quarter cell point inside).jacobian
          (Matrix.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
            ((nativeTwoRegions quarter).get cell).2.jacobian) := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · have defined : (Curvature.triangleMaps.get quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
      rewrite [Curvature.triangle_original]
      exact Sector.Triangle.Radial.Map.defined quarter _
    have geometry := area_preimage_geometry quarter (caches.2.get quarter) (areaCaches.get quarter).inverse
      (areaCaches.get quarter).inverseExpressions.get (Curvature.trianglePartials.get quarter) (triangleRegion quarter)
      ⟨point.re, point.im⟩ defined
      (Sector.Triangle.Integral.contains (Curvature.triangle_original quarter) _ inside).1
      (nativeTwo_chart_data quarter 0 point inside)
    exact ⟨geometry.2.2.1, geometry.2.2.2⟩
  · have defined : (capMaps quarter).Defined (⟨point.re, point.im⟩ : Point Rational) := by
      rewrite [cap_original]
      exact Sector.Cap.Map.defined (preparations.get quarter) _
    have geometry := area_preimage_geometry quarter (caches.2.get quarter) (areaCaches.get quarter).inverse
      (areaCaches.get quarter).inverseExpressions.get (capPartials.get quarter) (capRegion quarter)
      ⟨point.re, point.im⟩ defined
      (Sector.Cap.Integral.contains (preparations.get quarter) (cap_original quarter) _ inside).1
      (nativeTwo_chart_data quarter 1 point inside)
    exact ⟨geometry.2.2.1, geometry.2.2.2⟩

/-- Construct the physical chart view of the original two native sphere area programmes.

Both cells use the saved phi row and third-derivative bank. Their physical
composites are the original triangle and cap maps, including the collapsed
region Jacobians; their source programmes and metric owners are unchanged.
-/
public def nativeTwoChartArea (quarter : Quadrant) :
    Sources.ChartArea (nativeTwoSources quarter) := by
  let row := caches.2.get quarter
  let factor := density_on quarter row
  let compactFactor := compact_density_on quarter
  let data := nativeTwo_chart_data quarter
  let originalAdmitted := fun cell point inside => row.pullback.source_admitted (data cell point inside)
    (metric_admitted (data cell point inside).image)
  let admitted := fun cell point inside => compact_admitted quarter row _ (nativeTwo_domain quarter cell point inside).2
  let originalBanks : Thunk (OriginalSourceExpressions quarter row) := Thunk.mk fun _ =>
    let partials := Field.Expressions.ofMetric row.pullback.source
    ⟨partials, Connection.Expressions.ofPartials partials⟩
  let originalCurvature := Thunk.mk fun _ => Metric.Curvature.Expressions.ofConnection originalBanks.get.2
  let originalScaled := Thunk.mk fun _ => Connection.Scaled.ofCurvature originalCurvature.get factor.factorization
  exact {
    cells := fun cell => {
      physicalMetric := metric
      physical := {
        partials := metricPartials
        connection := connectionExpressions
        curvature := curvatureExpressions
        density := density
        factor := densityFactor.factorization
        scaled := scaled
      }
      chart := {
        map := row.map
        expressions := row.expressions
        third := (areaCaches.get quarter).thirdDerivatives.get
        pullback := row.pullback
      }
      localMetric := {
        partials := originalBanks.get.1
        connection := originalBanks.get.2
        curvature := originalCurvature.get
        density := row.density
        factor := factor.factorization
        scaled := originalScaled.get
      }
      identities := {
        xx := (compact_identities quarter row).1.symm
        xy := (compact_identities quarter row).2.1.symm
        yy := (compact_identities quarter row).2.2.symm
      }
      jets := fun point inside => {
        regionDefined := (nativeTwo_domain quarter cell point inside).1
        chartAdmitted := nativeTwo_chart_admitted quarter cell point inside
        chartData := data cell point inside
        thirdValues := RationalMap.ThirdDerivatives.Values.ofPoint
          (areaCaches.get quarter).thirdDerivatives.get (data cell point inside)
        cellAdmitted := admitted cell point inside
        cellValues := Metric.Curvature.Values.ofExpressions
          (sourceExpressions.get quarter).2 _ (admitted cell point inside)
        physicalAdmitted := metric_admitted (data cell point inside).image
        physicalValues := Metric.Curvature.Values.ofExpressions connectionExpressions _
          (metric_admitted (data cell point inside).image)
        localValues := Metric.Curvature.Values.ofExpressions
          originalBanks.get.2 _ (originalAdmitted cell point inside)
      }
      densities := fun point inside => {
        cellDefined := compactFactor.density_defined _ (admitted cell point inside)
          (nativeTwo_domain quarter cell point inside).2
        localDefined := factor.density_defined _ (originalAdmitted cell point inside)
          (nativeTwo_domain quarter cell point inside).2
        physicalDefined := density_defined (data cell point inside).image
        cellPositive := compactFactor.density_positive _ (admitted cell point inside)
          (nativeTwo_domain quarter cell point inside).2
        localPositive := factor.density_positive _ (originalAdmitted cell point inside)
          (nativeTwo_domain quarter cell point inside).2
        physicalPositive := density_positive (data cell point inside).image
      }
      composite := {
        map := nativeTwoTargets quarter cell
        expressions := nativeTwoTargetExpressions quarter cell
        defined := nativeTwo_target_defined quarter cell
        image := fun point inside => (nativeTwo_target_geometry quarter cell point inside).1
        jacobian := fun point inside => (nativeTwo_target_geometry quarter cell point inside).2
      }
      orientation := {
        sign := 1
        square := by decide
        positive := fun point inside => by
          rewrite [Fraction.Field.one_mul]
          exact map_positive quarter row _ (nativeTwo_domain quarter cell point inside).2 (data cell point inside)
      }
    }
  }

/-- The triangle cell keeps the original phi chart, target map and positive orientation. -/
public theorem nativeTwoChartArea_triangle (quarter : Quadrant) :
    ((nativeTwoChartArea quarter).cells 0).chart.map = (caches.2.get quarter).map ∧
      ((nativeTwoChartArea quarter).cells 0).composite.map = Curvature.triangleMaps.get quarter ∧
      ((nativeTwoChartArea quarter).cells 0).orientation.sign = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The original triangle chart retains the sphere's physical curvature coefficient. -/
public theorem nativeTwoChartArea_triangle_curvatureCoefficient (quarter : Quadrant) :
    ((nativeTwoChartArea quarter).cells 0).physical.scaled.curvatureCoefficient =
      scaled.curvatureCoefficient := (rfl)

/-- The original triangle chart retains the determinant of its saved composite derivatives. -/
public theorem nativeTwoChartArea_triangle_determinant (quarter : Quadrant) :
    ((nativeTwoChartArea quarter).cells 0).composite.expressions.determinant =
      (Curvature.trianglePartials.get quarter).determinant := (rfl)

/-- The cap cell keeps the same original phi chart and its separately retained target map. -/
public theorem nativeTwoChartArea_cap (quarter : Quadrant) :
    ((nativeTwoChartArea quarter).cells 1).chart.map = (caches.2.get quarter).map ∧
      ((nativeTwoChartArea quarter).cells 1).composite.map = capMaps quarter ∧
      ((nativeTwoChartArea quarter).cells 1).orientation.sign = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The original cap chart retains the sphere's physical curvature coefficient. -/
public theorem nativeTwoChartArea_cap_curvatureCoefficient (quarter : Quadrant) :
    ((nativeTwoChartArea quarter).cells 1).physical.scaled.curvatureCoefficient =
      scaled.curvatureCoefficient := (rfl)

/-- Both original native cells have positive unit chart orientation. -/
public theorem nativeTwoChartArea_orientation (quarter : Quadrant) (cell : Fin 2) :
    ((nativeTwoChartArea quarter).cells cell).orientation.sign = 1 := (rfl)

/-- Each original native cell retains the sphere's physical connection forms. -/
public theorem nativeTwoChartArea_physicalForms (quarter : Quadrant) (cell : Fin 2) :
    ((nativeTwoChartArea quarter).cells cell).physical.scaled.forms = scaled.forms := (rfl)

/-- Multiplying a rational form component by one preserves its coefficient identity. -/
private theorem physicalIdentity_one (form : RationalFunction 2) :
    form.Identity (RationalFunction.mul (RationalFunction.constant 1) form) := by
  apply congrArg (fun p : Sparse Rational 2 => p.terms)
  change form.numerator * (1 * form.denominator) = (1 * form.numerator) * form.denominator
  rw [one_mul, one_mul]

/-- The sphere's common forms match each cell's oriented physical forms.

The certificate compares the original rational coefficient tables. Both cells
have unit orientation and use the retained sphere physical forms.
-/
public theorem nativeTwoChartArea_physicalIdentity (quarter : Quadrant) (cell direction : Fin 2) :
    (scaled.forms.get direction).Identity
      (RationalFunction.mul (RationalFunction.constant ((nativeTwoChartArea quarter).cells cell).orientation.sign)
        (((nativeTwoChartArea quarter).cells cell).physical.scaled.forms.get direction)) := by
  have same : RationalFunction.mul
        (RationalFunction.constant ((nativeTwoChartArea quarter).cells cell).orientation.sign)
        (((nativeTwoChartArea quarter).cells cell).physical.scaled.forms.get direction) =
      RationalFunction.mul (RationalFunction.constant 1) (scaled.forms.get direction) :=
    congrArg₂ RationalFunction.mul
      (congrArg RationalFunction.constant (nativeTwoChartArea_orientation quarter cell))
      (congrArg (fun forms => forms.get direction) (nativeTwoChartArea_physicalForms quarter cell))
  exact same.symm ▸ physicalIdentity_one (scaled.forms.get direction)

/-- The physical chart view adopts the original two-cell programme comparison bank. -/
public theorem nativeTwoChartArea_bank (quarter : Quadrant) :
    (nativeTwoChartArea quarter).sources.bank = (nativeTwoSources quarter).bank :=
  (nativeTwoChartArea quarter).sources_bank

/-- Two successive requests retain paid readings of either original sphere cell.

Each request selects its own tagged mesh for the actual signed chart curvature.
The second output refinement starts at the first refined state, and each
retained output ball has its own radius and observation-error payment. This
does not identify the readings with an independent reference-region integral.
-/
public theorem nativeTwoChartArea_observation_requests (quarter : Quadrant) (cell : Fin 2)
    (first second : Rational) (firstPositive : 0 < first) (secondPositive : 0 < second)
    (state : ((nativeTwoAreas quarter).get cell).output.name.process.State) :
    let view := nativeTwoChartArea quarter
    let source := fun point : Canonical => -(view.cells cell).orientation.sign *
      (view.cells cell).physical.scaled.curvatureCoefficient.eval
        (Point.environment ((view.cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
      (view.cells cell).composite.expressions.determinant.eval
        (fun component => if component.val = 0 then point.re else point.im)
    let firstRadius := Family.Integrates.outputRequestRadius Box.unit first
    let firstDepth := Family.Integrates.requestDepth 64 firstRadius
    let firstModel := Sparse.sub (Sparse.derivative 0 (nativeTwoCoefficients quarter 1 cell firstDepth))
      (Sparse.derivative 1 (nativeTwoCoefficients quarter 0 cell firstDepth))
    let firstObservation := (Family.Integrates.requestMesh Box.unit firstModel firstRadius).observe source
    let secondRadius := Family.Integrates.outputRequestRadius Box.unit second
    let secondDepth := Family.Integrates.requestDepth 64 secondRadius
    let secondModel := Sparse.sub (Sparse.derivative 0 (nativeTwoCoefficients quarter 1 cell secondDepth))
      (Sparse.derivative 1 (nativeTwoCoefficients quarter 0 cell secondDepth))
    let secondObservation := (Family.Integrates.requestMesh Box.unit secondModel secondRadius).observe source
    let program := (nativeTwoAreas quarter).get cell
    let firstOutput := Family.Integrates.outputRequestTarget first
    let secondOutput := Family.Integrates.outputRequestTarget second
    let firstState := program.output.name.process.refine state firstOutput
      (Family.Integrates.outputRequestTarget_positive firstPositive)
    let secondState := program.output.name.process.refine firstState secondOutput
      (Family.Integrates.outputRequestTarget_positive secondPositive)
    let firstBall := program.output.name.process.ball firstState
    let secondBall := program.output.name.process.ball secondState
    firstBall.radiusSq < firstOutput ∧
      Norm.Basic.normSq (firstBall.center - (⟨firstObservation.total, 0⟩ : Canonical)) < first ∧
      secondBall.radiusSq < secondOutput ∧
      Norm.Basic.normSq (secondBall.center - (⟨secondObservation.total, 0⟩ : Canonical)) < second := by
  let program := (nativeTwoAreas quarter).get cell
  let firstState := program.output.name.process.refine state
    (Family.Integrates.outputRequestTarget first) (Family.Integrates.outputRequestTarget_positive firstPositive)
  have firstPaid := ((nativeTwoChartArea quarter).integrates_ofSources
    (nativeTwoChartArea quarter).sources cell).output_request first firstPositive state
  have secondPaid := ((nativeTwoChartArea quarter).integrates_ofSources
    (nativeTwoChartArea quarter).sources cell).output_request second secondPositive firstState
  exact ⟨firstPaid.1, firstPaid.2, secondPaid.1, secondPaid.2⟩

/-- The four original triangle sides retain their own curve indices and prepared edges. -/
public abbrev NativeTrianglePreparations (quarter : Quadrant) :=
  DependentVector (fun side : Fin 4 => Prepared ((nativeTriangleCurves quarter).get side) 0 1)

/-- Adopt the two saved radial preparations and prepare only the missing chord and collapsed edges.

The two new preparations consume the original retained differentials. They
do not replace either original curve or rebuild the radial preparations.
-/
@[expose] public def nativeTriangleSidePreparations (quarter : Quadrant) : NativeTrianglePreparations quarter :=
  .cons (nativeSide quarter 0).2.1
    (.cons (Prepared.ofDifferential ((nativeTriangleDifferentials quarter).get 1) 0 1)
      (.cons (nativeSide quarter 2).2.1
        (.cons (Prepared.ofDifferential ((nativeTriangleDifferentials quarter).get 3) 0 1) .nil)))

/-- Each prepared side uses the differential retained by its original triangle occurrence. -/
public theorem nativeTriangleSidePreparations_differential (quarter : Quadrant) (side : Fin 4) :
    ((nativeTriangleSidePreparations quarter).get side).differential =
      (nativeTriangleDifferentials quarter).get side := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl <;> rfl

/-- Every original triangle side has its true quotient domain throughout its unit occurrence. -/
public theorem nativeTriangleSide_defined (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTriangleCurves quarter).get side).denominatorAt time ≠ 0 := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · exact native_side_defined quarter 0 time
  · exact (innerChords.get quarter).horizontal.defined time
      (inner_domains quarter (innerChords.get quarter) time lower upper).2.2
  · exact native_side_defined quarter 2 time
  · exact Line.segment_defined 0 0 time

/-- Every original triangle side stays in its same native chart domain, including the collapsed side. -/
public theorem nativeTriangleSide_inside (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter (((nativeTriangleSidePreparations quarter).get side).chartPoint time) := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · exact native_side_inside quarter 0 time lower upper
  · exact inner_inside quarter (innerChords.get quarter) time lower upper
  · exact native_side_inside quarter 2 time lower upper
  · have origin : Sector.Triangle.parameterize quarter 0 0 = (⟨0, 0⟩ : Point Rational) := by
      apply Point.ext <;> dsimp only [Sector.Triangle.parameterize, Point.Affine.affineCombinationThree] <;> ring1
    have inside := Sector.Triangle.parameterize_contains quarter 0 0 (by decide) (by decide) (by decide)
    rewrite [origin] at inside
    have center : (Line.segment 0 0).point time = (0 : Canonical) := by
      rewrite [Line.segment_point]
      apply Canonical.ext <;> simp only [Basic.zero_re, Basic.zero_im] <;> ring1
    change Sector.Triangle.Contains quarter
      (⟨((Line.segment 0 0).point time).re, ((Line.segment 0 0).point time).im⟩ : Point Rational)
    rewrite [center]
    exact inside

/-- The actual phi chart is defined at each retained triangle side point. -/
public theorem nativeTriangleSide_chartDefined (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTwoChartArea quarter).cells 0).chart.map.Defined
      (((nativeTriangleSidePreparations quarter).get side).chartPoint time) := by
  rewrite [(nativeTwoChartArea_triangle quarter).1]
  exact (row_admitted quarter (caches.2.get quarter) _
    (nativeTriangleSide_inside quarter side time lower upper)).1

/-- The chart image family remains indexed by the same four original preparations. -/
public abbrev NativeTriangleImages (quarter : Quadrant) (prepared : NativeTrianglePreparations quarter) :=
  DependentVector (fun side => (prepared.get side).Composition ((nativeTwoChartArea quarter).cells 0).chart.map)

/-- Both first-derivative banks remain attached to each original chart composition. -/
public abbrev NativeTriangleImageFirsts (quarter : Quadrant) (prepared : NativeTrianglePreparations quarter)
    (images : NativeTriangleImages quarter prepared) :=
  DependentVector (fun side =>
    (_source : {value : RationalMap.FirstDerivatives //
      RationalMap.FirstDerivatives.Equations (images.get side).coordinates.val value}) ×
    {value : RationalMap.FirstDerivatives //
      RationalMap.FirstDerivatives.Equations (images.get side).actual.1 value})

/-- Construct the actual triangle chart compositions and their source and target first banks once.

The original two radial preparations are adopted, and the remaining
preparations use the exact saved differentials. Each composition is built
from that same stored preparation and the original phi chart. The retained
first banks describe its actual source coordinate map and composite map.
-/
public def nativeTriangleImageCaches (quarter : Quadrant) :
    (prepared : {value : NativeTrianglePreparations quarter // value = nativeTriangleSidePreparations quarter}) ×
    (images : {value : NativeTriangleImages quarter prepared.val // ∀ side,
      value.get side = Prepared.Composition.prepare (prepared.val.get side)
        ((nativeTwoChartArea quarter).cells 0).chart.map}) ×
      NativeTriangleImageFirsts quarter prepared.val images.val := by
  let prepared := nativeTriangleSidePreparations quarter
  let image := fun side : Fin 4 =>
    Prepared.Composition.prepare (prepared.get side) ((nativeTwoChartArea quarter).cells 0).chart.map
  let images := DependentVector.ofFn image
  let firsts : NativeTriangleImageFirsts quarter prepared images := DependentVector.ofFn fun side : Fin 4 =>
    let source := (images.get side).coordinates.val
    let target := (images.get side).actual.1
    ⟨⟨RationalMap.FirstDerivatives.ofMap source, RationalMap.FirstDerivatives.ofMap_equations source⟩,
      ⟨RationalMap.FirstDerivatives.ofMap target, RationalMap.FirstDerivatives.ofMap_equations target⟩⟩
  exact ⟨⟨prepared, rfl⟩, ⟨images, DependentVector.ofFn_get image⟩, firsts⟩

/-- Collect the target curves of the supplied original triangle image compositions. -/
@[expose] public def nativeTriangleImageCurves (quarter : Quadrant)
    {prepared : NativeTrianglePreparations quarter} (images : NativeTriangleImages quarter prepared) :
    VectorData RationalCurve 4 :=
  vectorOfFn fun side => (images.get side).target.curve

/-- Each collected curve is the target of the same supplied composition. -/
public theorem nativeTriangleImageCurves_original (quarter : Quadrant)
    {prepared : NativeTrianglePreparations quarter} (images : NativeTriangleImages quarter prepared) (side : Fin 4) :
    (nativeTriangleImageCurves quarter images).get side = (images.get side).target.curve :=
  vectorOfFn_apply (fun side => (images.get side).target.curve) side

/-- Collect each supplied image differential over its corresponding collected target curve.

The construction transports the differential already retained by each composition;
it does not prepare another curve or differential.
-/
public def nativeTriangleImageDifferentials (quarter : Quadrant)
    {prepared : NativeTrianglePreparations quarter} (images : NativeTriangleImages quarter prepared) :
    DependentVector (fun side => ((nativeTriangleImageCurves quarter images).get side).Differential) :=
  DependentVector.ofFn fun side =>
    cast (congrArg RationalCurve.Differential (nativeTriangleImageCurves_original quarter images side)).symm
      (images.get side).differential

/-- Each collected differential is the one retained by the same supplied composition. -/
public theorem nativeTriangleImageDifferentials_original (quarter : Quadrant)
    {prepared : NativeTrianglePreparations quarter} (images : NativeTriangleImages quarter prepared) (side : Fin 4) :
    HEq ((nativeTriangleImageDifferentials quarter images).get side) (images.get side).differential := by
  let data := fun index : Fin 4 =>
    cast (congrArg RationalCurve.Differential (nativeTriangleImageCurves_original quarter images index)).symm
      (images.get index).differential
  exact (heq_of_eq (DependentVector.ofFn_get data side)).trans (cast_heq _ _)

/-- The retained chart-image quotient has its true whole-occurrence denominator domain. -/
public theorem nativeTriangleImage_defined (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTriangleImageCaches quarter).2.1.val.get side).target.curve.denominatorAt time ≠ 0 := by
  let cached := nativeTriangleImageCaches quarter
  have chart : ((nativeTwoChartArea quarter).cells 0).chart.map.Defined
      ((cached.1.val.get side).chartPoint time) := by
    rewrite [cached.1.property]
    exact nativeTriangleSide_chartDefined quarter side time lower upper
  exact (cached.2.1.val.get side).defined time (nativeTriangleSide_defined quarter side time lower upper) chart

/-- The retained image curve reads the actual phi image of the same original prepared side point. -/
public theorem nativeTriangleImage_point (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTriangleImageCaches quarter).2.1.val.get side).target.curve.point time =
      ⟨(((nativeTwoChartArea quarter).cells 0).chart.map.eval
          (((nativeTriangleImageCaches quarter).1.val.get side).chartPoint time)).x,
        (((nativeTwoChartArea quarter).cells 0).chart.map.eval
          (((nativeTriangleImageCaches quarter).1.val.get side).chartPoint time)).y⟩ := by
  let cached := nativeTriangleImageCaches quarter
  let image := cached.2.1.val.get side
  have source := nativeTriangleSide_defined quarter side time lower upper
  have chart : ((nativeTwoChartArea quarter).cells 0).chart.map.Defined
      ((cached.1.val.get side).chartPoint time) := by
    rewrite [cached.1.property]
    exact nativeTriangleSide_chartDefined quarter side time lower upper
  exact (image.target.point time (image.result_defined time source chart)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
      (image.result_eval time source chart))

/-- The image tangent is the original chart Jacobian applied to the same retained side tangent. -/
public theorem nativeTriangleImage_tangent (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(((nativeTriangleImageCaches quarter).2.1.val.get side).differential.tangent time).re,
      (((nativeTriangleImageCaches quarter).2.1.val.get side).differential.tangent time).im⟩ : Point Rational) =
      Point.Vector.transform (Matrix.RationalFunctions.eval
        (Point.environment (((nativeTriangleImageCaches quarter).1.val.get side).chartPoint time))
          ((nativeTwoChartArea quarter).cells 0).chart.expressions.jacobian)
        (((nativeTriangleImageCaches quarter).1.val.get side).chartTangent time) := by
  have genericTangentJacobian
      {curve : Purelib.RationalFunctions.Curve.RationalCurve} {start stop : Rational}
      {prepared : Prepared curve start stop} {outer : RationalMap}
      (image : prepared.Composition outer) (expressions : RationalMap.Expressions outer)
      (sourceFirst : RationalMap.FirstDerivatives)
      (sourceEquations : RationalMap.FirstDerivatives.Equations image.coordinates.val sourceFirst)
      (targetFirst : RationalMap.FirstDerivatives)
      (targetEquations : RationalMap.FirstDerivatives.Equations image.actual.1 targetFirst)
      (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
      (chartDefined : outer.Defined (prepared.chartPoint time)) :
      (⟨(image.differential.tangent time).re, (image.differential.tangent time).im⟩ : Point Rational) =
        Point.Vector.transform (Matrix.RationalFunctions.eval
          (Point.environment (prepared.chartPoint time)) expressions.jacobian)
          (prepared.chartTangent time) := by
    have result := image.tangent expressions.first expressions.first_eq sourceFirst sourceEquations
      targetFirst targetEquations time sourceDefined chartDefined
    exact result.trans (congrArg
      (fun jacobian => Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time)) jacobian)
        (prepared.chartTangent time)) expressions.jacobian_eq.symm)
  let cached := nativeTriangleImageCaches quarter
  let image := cached.2.1.val.get side
  let firsts := cached.2.2.get side
  let chartExpressions := ((nativeTwoChartArea quarter).cells 0).chart.expressions
  have source := nativeTriangleSide_defined quarter side time lower upper
  have chart : ((nativeTwoChartArea quarter).cells 0).chart.map.Defined
      ((cached.1.val.get side).chartPoint time) := by
    rewrite [cached.1.property]
    exact nativeTriangleSide_chartDefined quarter side time lower upper
  exact genericTangentJacobian image chartExpressions firsts.1.val firsts.1.property
    firsts.2.val firsts.2.property time source chart

/-- The original triangle inner chord follows the right side of its retained parameter box.

The point and signed velocity are those of the original unit-box side. The
curve and differential are the saved inverse-chart chord, and the region
Jacobian is the original triangle preimage region's first-derivative bank.
-/
public theorem nativeTriangle_inner_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 1 ((nativeTriangleDifferentials quarter).get 1) := by
  intro time lower upper
  let point : Point Rational := ⟨1, time⟩
  let velocity : Point Rational := ⟨0, 1⟩
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    ⟨show (0 : Rational) ≤ 1 by decide, show (1 : Rational) ≤ 1 by decide, lower, upper⟩
  have domain := (nativeTwo_domain quarter 0 ⟨point.x, point.y⟩ inside).1
  refine ⟨point, velocity, domain, ?_, by decide, ?_, ?_⟩
  · apply Canonical.ext
    · change (1 : Rational) = 1 + (time * (1 - 1) - 0 * (1 - 0))
      ring1
    · change time = 0 + (time * (1 - 0) + 0 * (1 - 1))
      ring1
  · have reading := (inner_region_points quarter (innerChords.get quarter) time lower upper).1
    change (innerChords.get quarter).horizontal.curve.point time =
      (⟨((triangleRegion quarter).1.val.eval ⟨1, time⟩).x,
        ((triangleRegion quarter).1.val.eval ⟨1, time⟩).y⟩ : Canonical)
    have coordinates := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) reading
    exact coordinates
  · let expressions := (triangleRegion quarter).2
    have column : Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (⟨1, time⟩ : Point Rational)) expressions.jacobian)
          (⟨0, 1⟩ : Point Rational) =
        ⟨((expressions.first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
          ((expressions.first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩ := by
      rewrite [expressions.jacobian_eq]
      apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map] <;> ring1
    have reading := (inner_region_tangents quarter (innerChords.get quarter) time lower upper).1
    have actual := reading.symm.trans column.symm
    have coordinates := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) actual
    exact coordinates

/-- The original collapsed triangle side follows its retained left box side.

The original collapsed-side geometry supplies the signed velocity and its
zero Jacobian image. The constant native curve retains its own differential,
and its point is identified through the actual triangle region and chart.
-/
public theorem nativeTriangle_collapsed_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 3 ((nativeTriangleDifferentials quarter).get 3) := by
  intro time lower upper
  rcases nativeTwo_collapsed_geometry quarter (0, 3) (List.Mem.head _) time lower upper with
    ⟨point, velocity, domain, onSide, direction, zero⟩
  have pointEq : point = (⟨0, 1 - time⟩ : Point Rational) := by
    have first := congrArg Canonical.re onSide
    have second := congrArg Canonical.im onSide
    apply Point.ext
    · change point.x = 0 + (time * (0 - 0) - 0 * (0 - 1)) at first
      exact first.trans (by ring1)
    · change point.y = 1 + (time * (0 - 1) + 0 * (0 - 0)) at second
      exact second.trans (by ring1)
  have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have remainingUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have inside : Box.unit.Contains (⟨0, 1 - time⟩ : Canonical) :=
    ⟨show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide, remaining, remainingUpper⟩
  have regionInside : Sector.Triangle.Contains quarter ((triangleRegion quarter).1.val.eval ⟨0, 1 - time⟩) :=
    (nativeTwo_domain quarter 0 ⟨0, 1 - time⟩ inside).2
  have targetZero : (Curvature.triangleMaps.get quarter).eval ⟨0, 1 - time⟩ = (⟨0, 0⟩ : Point Rational) := by
    rewrite [Curvature.triangle_original, Sector.Triangle.Radial.Map.eval, Sector.Triangle.Radial.parameterize_zero]
    rfl
  have mapped := (nativeTwo_target_geometry quarter 0 ⟨0, 1 - time⟩ inside).1.trans
    (nativeTwo_chart_data quarter 0 ⟨0, 1 - time⟩ inside).image_eq
  change (Curvature.triangleMaps.get quarter).eval ⟨0, 1 - time⟩ =
    (caches.2.get quarter).map.eval ((triangleRegion quarter).1.val.eval ⟨0, 1 - time⟩) at mapped
  have rowReading := congrArg (fun chart : RationalMap =>
    chart.eval ((triangleRegion quarter).1.val.eval ⟨0, 1 - time⟩)) (caches.2.get quarter).map_eq
  have chartZero : (Sector.Triangle.toSector quarter).eval ((triangleRegion quarter).1.val.eval ⟨0, 1 - time⟩) =
      (⟨0, 0⟩ : Point Rational) := rowReading.symm.trans (mapped.symm.trans targetZero)
  have origin : Sector.Triangle.parameterize quarter 0 0 = (⟨0, 0⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [Sector.Triangle.parameterize, Point.Affine.affineCombinationThree] <;> ring1
  have originInside := Sector.Triangle.parameterize_contains quarter 0 0 (by decide) (by decide) (by decide)
  rewrite [origin] at originInside
  have inverseOrigin := Sector.Triangle.fromSector_toSector quarter (⟨0, 0⟩ : Point Rational) originInside
  rewrite [(Sector.Triangle.toSector_vertices quarter).1] at inverseOrigin
  have inverseRegion := Sector.Triangle.fromSector_toSector quarter
    ((triangleRegion quarter).1.val.eval ⟨0, 1 - time⟩) regionInside
  have regionZero : ((triangleRegion quarter).1.val.eval point) = (⟨0, 0⟩ : Point Rational) := by
    rewrite [pointEq]
    exact inverseRegion.symm.trans ((congrArg (Sector.Triangle.fromSector quarter).eval chartZero).trans inverseOrigin)
  refine ⟨point, velocity, domain, onSide, direction, ?_, ?_⟩
  · have center : (Line.segment 0 0).point time = (0 : Canonical) := by
      rewrite [Line.segment_point]
      apply Canonical.ext <;> simp only [Basic.zero_re, Basic.zero_im] <;> ring1
    change (Line.segment 0 0).point time =
      (⟨((triangleRegion quarter).1.val.eval point).x,
        ((triangleRegion quarter).1.val.eval point).y⟩ : Canonical)
    rewrite [center, regionZero]
    rfl
  · change Signed.SideSources.centerDifferential.tangent time = _
    have centerTangent : Signed.SideSources.centerDifferential.tangent time = (0 : Canonical) - 0 :=
      Line.segment_tangent 0 0 Signed.SideSources.centerDifferential time
    have targetZero :
        (⟨(Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) (triangleRegion quarter).2.jacobian) velocity).x,
          (Point.Vector.transform
            (Matrix.RationalFunctions.eval (Point.environment point) (triangleRegion quarter).2.jacobian) velocity).y⟩ :
              Canonical) = 0 := Canonical.ext (congrArg Point.x zero) (congrArg Point.y zero)
    exact centerTangent.trans ((by decide : (0 : Canonical) - 0 = 0) |>.trans targetZero.symm)

/-- The outgoing radial preparation reads the original triangle region on its bottom side.

The point is recovered through the original physical triangle map and the
forward chart inverse, retaining both the side preparation and region owner.
-/
public theorem nativeTriangle_outgoing_region_point (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeSide quarter 0).2.1.chartPoint time =
      (triangleRegion quarter).1.val.eval (Signed.SideSources.parameters.get 0 time) := by
  let point := Signed.SideSources.parameters.get 0 time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 0 time lower upper
  let native := (nativeSide quarter 0).2.1.chartPoint time
  have nativeInside : Sector.Triangle.Contains quarter native :=
    native_side_inside quarter 0 time lower upper
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions native
    (row_admitted quarter (caches.2.get quarter) native nativeInside)
  have jets := side_chart_jets quarter (caches.2.get quarter) 0 time data
  have physical := Signed.SideSources.triangle_positions quarter 0 time
  change (Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 0⟩).point time = _ at physical
  change (boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 0).point time = _ at physical
  rewrite [Cells.quadrant_primary] at physical
  have physicalPoint : (targetSide quarter 0).2.1.chartPoint time =
      (Curvature.triangleMaps.get quarter).eval point := by
    apply Point.ext
    · exact congrArg Canonical.re physical
    · exact congrArg Canonical.im physical
  have nativeImage : (caches.2.get quarter).map.eval native =
      (Curvature.triangleMaps.get quarter).eval point :=
    data.image_eq.symm.trans (jets.1.symm.trans physicalPoint)
  have regionImage := (nativeTwo_target_geometry quarter 0 ⟨point.x, point.y⟩ inside).1.trans
    (nativeTwo_chart_data quarter 0 ⟨point.x, point.y⟩ inside).image_eq
  change (Curvature.triangleMaps.get quarter).eval point =
    (caches.2.get quarter).map.eval ((triangleRegion quarter).1.val.eval point) at regionImage
  have sameImage := nativeImage.trans regionImage
  have nativeRow := congrArg (fun chart : RationalMap => chart.eval native)
    (caches.2.get quarter).map_eq
  have regionRow := congrArg (fun chart : RationalMap => chart.eval ((triangleRegion quarter).1.val.eval point))
    (caches.2.get quarter).map_eq
  have sameSector : (Sector.Triangle.toSector quarter).eval native =
      (Sector.Triangle.toSector quarter).eval ((triangleRegion quarter).1.val.eval point) :=
    nativeRow.symm.trans (sameImage.trans regionRow)
  have regionInside : Sector.Triangle.Contains quarter ((triangleRegion quarter).1.val.eval point) :=
    (nativeTwo_domain quarter 0 ⟨point.x, point.y⟩ inside).2
  exact (Sector.Triangle.fromSector_toSector quarter native nativeInside).symm.trans
    ((congrArg (Sector.Triangle.fromSector quarter).eval sameSector).trans
      (Sector.Triangle.fromSector_toSector quarter _ regionInside))

/-- The outgoing radial has the actual signed tangent of its triangle region.

The native and physical differentials remain distinct. Their readings are
compared through the original chart Jacobian and the signed box velocity.
-/
public theorem nativeTriangle_outgoing_region_tangent (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeSide quarter 0).2.1.chartTangent time =
      Point.Vector.transform (Matrix.RationalFunctions.eval
        (Point.environment (Signed.SideSources.parameters.get 0 time)) (triangleRegion quarter).2.jacobian)
        (Signed.SideSources.velocities.get 0) := by
  let point := Signed.SideSources.parameters.get 0 time
  let velocity := Signed.SideSources.velocities.get 0
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 0 time lower upper
  let native := (nativeSide quarter 0).2.1.chartPoint time
  have nativeInside : Sector.Triangle.Contains quarter native := native_side_inside quarter 0 time lower upper
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions native
    (row_admitted quarter (caches.2.get quarter) native nativeInside)
  let regionData := nativeTwo_chart_data quarter 0 ⟨point.x, point.y⟩ inside
  have points : native = (triangleRegion quarter).1.val.eval point :=
    nativeTriangle_outgoing_region_point quarter time lower upper
  have jacobians : data.jacobian = regionData.jacobian := by
    rw [data.jacobian_eq, regionData.jacobian_eq, points]
    change Matrix.RationalFunctions.eval
        (Point.environment ((triangleRegion quarter).1.val.eval point)) _ =
      Matrix.RationalFunctions.eval
        (Point.environment ((triangleRegion quarter).1.val.eval ⟨point.x, point.y⟩)) _
    have eta : (⟨point.x, point.y⟩ : Point Rational) = point := Point.ext rfl rfl
    rw [eta]
  have jets := side_chart_jets quarter (caches.2.get quarter) 0 time data
  have curveEq : ((Signed.SideSources.triangleCurves quarter).get 0) =
      Line.segment 0 (Sector.base quarter) := by
    change Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 0⟩ = _
    change boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 0 = _
    rewrite [Cells.quadrant_primary]
    exact boundaries.radial_out_curve quarter
  have signed := Signed.SideSources.segment_tangent 0 (Sector.base quarter) curveEq
    ((Signed.SideSources.triangleDifferentials quarter).get 0) time
  have physical : (targetSide quarter 0).2.1.differential.tangent time = Sector.base quarter := by
    change (positions.get quarter).1.differential.tangent time = _
    exact boundaries.radial_out_tangent quarter _ time
  have equalTangents : ((Signed.SideSources.triangleDifferentials quarter).get 0).tangent time =
      (targetSide quarter 0).2.1.differential.tangent time := by
    rw [signed, physical]
    apply Canonical.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.zero_re, Basic.zero_im] <;> ring1
  have physicalRead := Signed.SideSources.triangle_tangents quarter 0 time
  have physicalVector : (targetSide quarter 0).2.1.chartTangent time =
      Point.Vector.transform (Matrix.RationalFunctions.eval (Point.environment point)
        (Curvature.trianglePartials.get quarter).jacobian) velocity := by
    apply Point.ext
    · exact (congrArg Canonical.re equalTangents).symm.trans (congrArg Canonical.re physicalRead)
    · exact (congrArg Canonical.im equalTangents).symm.trans (congrArg Canonical.im physicalRead)
  have targetJacobian := (nativeTwo_target_geometry quarter 0 ⟨point.x, point.y⟩ inside).2
  change Matrix.RationalFunctions.eval (Point.environment point) (Curvature.trianglePartials.get quarter).jacobian =
    Matrix.mul regionData.jacobian
      (Matrix.RationalFunctions.eval (Point.environment point) (triangleRegion quarter).2.jacobian) at targetJacobian
  rw [targetJacobian, Point.Vector.transform_mul, ← jacobians] at physicalVector
  have pushed := jets.2.1.symm.trans physicalVector
  exact (Point.Vector.transform_inverse_after data.invertible _).symm.trans
    ((congrArg (Point.Vector.transform data.invertible.inverse.matrix) pushed).trans
      (Point.Vector.transform_inverse_after data.invertible _))

/-- The original outgoing radial follows the bottom of its triangle parameter box.

Its native point and differential are the retained outgoing preparation;
the signed velocity is read from the original box-side data.
-/
public theorem nativeTriangle_outgoing_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 0 ((nativeTriangleDifferentials quarter).get 0) := by
  intro time lower upper
  let point := Signed.SideSources.parameters.get 0 time
  let velocity := Signed.SideSources.velocities.get 0
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 0 time lower upper
  refine ⟨point, velocity, (nativeTwo_domain quarter 0 ⟨point.x, point.y⟩ inside).1,
    Signed.SideSources.parameters_original 0 time, Signed.SideSources.velocities_original 0, ?_, ?_⟩
  · have reading := nativeTriangle_outgoing_region_point quarter time lower upper
    exact Canonical.ext (congrArg Point.x reading) (congrArg Point.y reading)
  · have reading := nativeTriangle_outgoing_region_tangent quarter time lower upper
    have coordinates := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) reading
    exact coordinates

/-- The returning radial preparation reads the original triangle region on its top side.

The point is recovered through the original physical triangle map and the
forward chart inverse, retaining both the side preparation and region owner.
-/
public theorem nativeTriangle_returning_region_point (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeSide quarter 2).2.1.chartPoint time =
      (triangleRegion quarter).1.val.eval (Signed.SideSources.parameters.get 2 time) := by
  let point := Signed.SideSources.parameters.get 2 time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 2 time lower upper
  let native := (nativeSide quarter 2).2.1.chartPoint time
  have nativeInside : Sector.Triangle.Contains quarter native :=
    native_side_inside quarter 2 time lower upper
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions native
    (row_admitted quarter (caches.2.get quarter) native nativeInside)
  have jets := side_chart_jets quarter (caches.2.get quarter) 2 time data
  have physical := Signed.SideSources.triangle_positions quarter 2 time
  change (Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 2⟩).point time = _ at physical
  change (boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 2).point time = _ at physical
  rewrite [Cells.quadrant_primary] at physical
  have physicalPoint : (targetSide quarter 2).2.1.chartPoint time =
      (Curvature.triangleMaps.get quarter).eval point := by
    apply Point.ext
    · exact congrArg Canonical.re physical
    · exact congrArg Canonical.im physical
  have nativeImage : (caches.2.get quarter).map.eval native =
      (Curvature.triangleMaps.get quarter).eval point :=
    data.image_eq.symm.trans (jets.1.symm.trans physicalPoint)
  have regionImage := (nativeTwo_target_geometry quarter 0 ⟨point.x, point.y⟩ inside).1.trans
    (nativeTwo_chart_data quarter 0 ⟨point.x, point.y⟩ inside).image_eq
  change (Curvature.triangleMaps.get quarter).eval point =
    (caches.2.get quarter).map.eval ((triangleRegion quarter).1.val.eval point) at regionImage
  have sameImage := nativeImage.trans regionImage
  have nativeRow := congrArg (fun chart : RationalMap => chart.eval native)
    (caches.2.get quarter).map_eq
  have regionRow := congrArg (fun chart : RationalMap => chart.eval ((triangleRegion quarter).1.val.eval point))
    (caches.2.get quarter).map_eq
  have sameSector : (Sector.Triangle.toSector quarter).eval native =
      (Sector.Triangle.toSector quarter).eval ((triangleRegion quarter).1.val.eval point) :=
    nativeRow.symm.trans (sameImage.trans regionRow)
  have regionInside : Sector.Triangle.Contains quarter ((triangleRegion quarter).1.val.eval point) :=
    (nativeTwo_domain quarter 0 ⟨point.x, point.y⟩ inside).2
  exact (Sector.Triangle.fromSector_toSector quarter native nativeInside).symm.trans
    ((congrArg (Sector.Triangle.fromSector quarter).eval sameSector).trans
      (Sector.Triangle.fromSector_toSector quarter _ regionInside))

/-- The returning radial has the actual signed tangent of its triangle region.

The native and physical differentials remain distinct. Their readings are
compared through the original chart Jacobian and the signed box velocity.
-/
public theorem nativeTriangle_returning_region_tangent (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeSide quarter 2).2.1.chartTangent time =
      Point.Vector.transform (Matrix.RationalFunctions.eval
        (Point.environment (Signed.SideSources.parameters.get 2 time)) (triangleRegion quarter).2.jacobian)
        (Signed.SideSources.velocities.get 2) := by
  let point := Signed.SideSources.parameters.get 2 time
  let velocity := Signed.SideSources.velocities.get 2
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 2 time lower upper
  let native := (nativeSide quarter 2).2.1.chartPoint time
  have nativeInside : Sector.Triangle.Contains quarter native := native_side_inside quarter 2 time lower upper
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions native
    (row_admitted quarter (caches.2.get quarter) native nativeInside)
  let regionData := nativeTwo_chart_data quarter 0 ⟨point.x, point.y⟩ inside
  have points : native = (triangleRegion quarter).1.val.eval point :=
    nativeTriangle_returning_region_point quarter time lower upper
  have jacobians : data.jacobian = regionData.jacobian := by
    rw [data.jacobian_eq, regionData.jacobian_eq, points]
    change Matrix.RationalFunctions.eval
        (Point.environment ((triangleRegion quarter).1.val.eval point)) _ =
      Matrix.RationalFunctions.eval
        (Point.environment ((triangleRegion quarter).1.val.eval ⟨point.x, point.y⟩)) _
    have eta : (⟨point.x, point.y⟩ : Point Rational) = point := Point.ext rfl rfl
    rw [eta]
  have jets := side_chart_jets quarter (caches.2.get quarter) 2 time data
  have curveEq : ((Signed.SideSources.triangleCurves quarter).get 2) =
      Line.segment (Sector.base (Quadrant.next quarter)) 0 := by
    change Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 2⟩ = _
    change boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 2 = _
    rewrite [Cells.quadrant_primary]
    exact boundaries.radial_in_curve quarter
  have signed := Signed.SideSources.segment_tangent (Sector.base (Quadrant.next quarter)) 0 curveEq
    ((Signed.SideSources.triangleDifferentials quarter).get 2) time
  have physical : (targetSide quarter 2).2.1.differential.tangent time = -Sector.base (Quadrant.next quarter) := by
    change (positions.get quarter).2.2.differential.tangent time = _
    exact boundaries.radial_in_tangent quarter _ time
  have equalTangents : ((Signed.SideSources.triangleDifferentials quarter).get 2).tangent time =
      (targetSide quarter 2).2.1.differential.tangent time := by
    rw [signed, physical]
    apply Canonical.ext <;>
      simp only [Basic.sub_re, Basic.sub_im, Basic.neg_re, Basic.neg_im, Basic.zero_re, Basic.zero_im] <;> ring1
  have physicalRead := Signed.SideSources.triangle_tangents quarter 2 time
  have physicalVector : (targetSide quarter 2).2.1.chartTangent time =
      Point.Vector.transform (Matrix.RationalFunctions.eval (Point.environment point)
        (Curvature.trianglePartials.get quarter).jacobian) velocity := by
    apply Point.ext
    · exact (congrArg Canonical.re equalTangents).symm.trans (congrArg Canonical.re physicalRead)
    · exact (congrArg Canonical.im equalTangents).symm.trans (congrArg Canonical.im physicalRead)
  have targetJacobian := (nativeTwo_target_geometry quarter 0 ⟨point.x, point.y⟩ inside).2
  change Matrix.RationalFunctions.eval (Point.environment point) (Curvature.trianglePartials.get quarter).jacobian =
    Matrix.mul regionData.jacobian
      (Matrix.RationalFunctions.eval (Point.environment point) (triangleRegion quarter).2.jacobian) at targetJacobian
  rw [targetJacobian, Point.Vector.transform_mul, ← jacobians] at physicalVector
  have pushed := jets.2.1.symm.trans physicalVector
  exact (Point.Vector.transform_inverse_after data.invertible _).symm.trans
    ((congrArg (Point.Vector.transform data.invertible.inverse.matrix) pushed).trans
      (Point.Vector.transform_inverse_after data.invertible _))

/-- The original returning radial follows the top of its triangle parameter box.

Its native point and differential are the retained returning preparation;
the signed velocity is read from the original box-side data.
-/
public theorem nativeTriangle_returning_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 2 ((nativeTriangleDifferentials quarter).get 2) := by
  intro time lower upper
  let point := Signed.SideSources.parameters.get 2 time
  let velocity := Signed.SideSources.velocities.get 2
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 2 time lower upper
  refine ⟨point, velocity, (nativeTwo_domain quarter 0 ⟨point.x, point.y⟩ inside).1,
    Signed.SideSources.parameters_original 2 time, Signed.SideSources.velocities_original 2, ?_, ?_⟩
  · have reading := nativeTriangle_returning_region_point quarter time lower upper
    exact Canonical.ext (congrArg Point.x reading) (congrArg Point.y reading)
  · have reading := nativeTriangle_returning_region_tangent quarter time lower upper
    have coordinates := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) reading
    exact coordinates

/-- Every original triangle side retains its own mapped-side geometry.

The four cases select the existing signed witnesses without replacing their
curves, differentials, parameter paths or region expression bank.
-/
public theorem nativeTriangle_geometry (quarter : Quadrant) (side : Fin 4) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 side ((nativeTriangleDifferentials quarter).get side) := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · exact nativeTriangle_outgoing_geometry quarter
  · exact nativeTriangle_inner_geometry quarter
  · exact nativeTriangle_returning_geometry quarter
  · exact nativeTriangle_collapsed_geometry quarter

/-- The outer cap preparation reads the original cap region on its right side.

The point is recovered through the original physical cap map and the
forward chart inverse, retaining both the side preparation and region owner.
-/
public theorem nativeCap_outer_region_point (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeSide quarter 1).2.1.chartPoint time =
      (capRegion quarter).1.val.eval (Signed.SideSources.parameters.get 1 time) := by
  let point := Signed.SideSources.parameters.get 1 time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 1 time lower upper
  let native := (nativeSide quarter 1).2.1.chartPoint time
  have nativeInside : Sector.Triangle.Contains quarter native :=
    native_side_inside quarter 1 time lower upper
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions native
    (row_admitted quarter (caches.2.get quarter) native nativeInside)
  have jets := side_chart_jets quarter (caches.2.get quarter) 1 time data
  have physical := Signed.SideSources.cap_positions quarter 1 time
  change (Cells.boundaryCurve boundaries ⟨Cells.primaryFace quarter, 1⟩).point time = _ at physical
  change (boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 1).point time = _ at physical
  rewrite [Cells.quadrant_primary] at physical
  have physicalPoint : (targetSide quarter 1).2.1.chartPoint time =
      (capMaps quarter).eval point := by
    apply Point.ext
    · exact congrArg Canonical.re physical
    · exact congrArg Canonical.im physical
  have nativeImage : (caches.2.get quarter).map.eval native =
      (capMaps quarter).eval point :=
    data.image_eq.symm.trans (jets.1.symm.trans physicalPoint)
  have regionImage := (nativeTwo_target_geometry quarter 1 ⟨point.x, point.y⟩ inside).1.trans
    (nativeTwo_chart_data quarter 1 ⟨point.x, point.y⟩ inside).image_eq
  change (capMaps quarter).eval point =
    (caches.2.get quarter).map.eval ((capRegion quarter).1.val.eval point) at regionImage
  have sameImage := nativeImage.trans regionImage
  have nativeRow := congrArg (fun chart : RationalMap => chart.eval native)
    (caches.2.get quarter).map_eq
  have regionRow := congrArg (fun chart : RationalMap => chart.eval ((capRegion quarter).1.val.eval point))
    (caches.2.get quarter).map_eq
  have sameSector : (Sector.Triangle.toSector quarter).eval native =
      (Sector.Triangle.toSector quarter).eval ((capRegion quarter).1.val.eval point) :=
    nativeRow.symm.trans (sameImage.trans regionRow)
  have regionInside : Sector.Triangle.Contains quarter ((capRegion quarter).1.val.eval point) :=
    (nativeTwo_domain quarter 1 ⟨point.x, point.y⟩ inside).2
  exact (Sector.Triangle.fromSector_toSector quarter native nativeInside).symm.trans
    ((congrArg (Sector.Triangle.fromSector quarter).eval sameSector).trans
      (Sector.Triangle.fromSector_toSector quarter _ regionInside))

/-- The outer cap side has the actual signed tangent of its cap region.

The native and physical differentials remain distinct. Their readings are
compared through the original chart Jacobian and the signed box velocity.
-/
public theorem nativeCap_outer_region_tangent (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (nativeSide quarter 1).2.1.chartTangent time =
      Point.Vector.transform (Matrix.RationalFunctions.eval
        (Point.environment (Signed.SideSources.parameters.get 1 time)) (capRegion quarter).2.jacobian)
        (Signed.SideSources.velocities.get 1) := by
  let point := Signed.SideSources.parameters.get 1 time
  let velocity := Signed.SideSources.velocities.get 1
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 1 time lower upper
  let native := (nativeSide quarter 1).2.1.chartPoint time
  have nativeInside : Sector.Triangle.Contains quarter native := native_side_inside quarter 1 time lower upper
  let data := RationalMap.Differential.ofPoint (caches.2.get quarter).expressions native
    (row_admitted quarter (caches.2.get quarter) native nativeInside)
  let regionData := nativeTwo_chart_data quarter 1 ⟨point.x, point.y⟩ inside
  have points : native = (capRegion quarter).1.val.eval point :=
    nativeCap_outer_region_point quarter time lower upper
  have jacobians : data.jacobian = regionData.jacobian := by
    rw [data.jacobian_eq, regionData.jacobian_eq, points]
    change Matrix.RationalFunctions.eval
        (Point.environment ((capRegion quarter).1.val.eval point)) _ =
      Matrix.RationalFunctions.eval
        (Point.environment ((capRegion quarter).1.val.eval ⟨point.x, point.y⟩)) _
    have eta : (⟨point.x, point.y⟩ : Point Rational) = point := Point.ext rfl rfl
    rw [eta]
  have jets := side_chart_jets quarter (caches.2.get quarter) 1 time data
  have equalTangents : ((Signed.SideSources.capDifferentials quarter).get 1).tangent time =
      (targetSide quarter 1).2.1.differential.tangent time := by
    change (Faces.faceDifferential ⟨Cells.primaryFace quarter, 1⟩).tangent time = _
    rewrite [Faces.arc_differential]
    change (preparations.get (Cells.quadrant (Cells.primaryFace quarter))).differential.tangent time = _
    rewrite [Cells.quadrant_primary]
    rfl
  have physicalRead := Signed.SideSources.cap_tangents quarter 1 time
  have physicalVector : (targetSide quarter 1).2.1.chartTangent time =
      Point.Vector.transform (Matrix.RationalFunctions.eval (Point.environment point)
        (capPartials.get quarter).jacobian) velocity := by
    apply Point.ext
    · exact (congrArg Canonical.re equalTangents).symm.trans (congrArg Canonical.re physicalRead)
    · exact (congrArg Canonical.im equalTangents).symm.trans (congrArg Canonical.im physicalRead)
  have targetJacobian := (nativeTwo_target_geometry quarter 1 ⟨point.x, point.y⟩ inside).2
  change Matrix.RationalFunctions.eval (Point.environment point) (capPartials.get quarter).jacobian =
    Matrix.mul regionData.jacobian
      (Matrix.RationalFunctions.eval (Point.environment point) (capRegion quarter).2.jacobian) at targetJacobian
  rw [targetJacobian, Point.Vector.transform_mul, ← jacobians] at physicalVector
  have pushed := jets.2.1.symm.trans physicalVector
  exact (Point.Vector.transform_inverse_after data.invertible _).symm.trans
    ((congrArg (Point.Vector.transform data.invertible.inverse.matrix) pushed).trans
      (Point.Vector.transform_inverse_after data.invertible _))

/-- The original outer cap side follows the right of its cap parameter box.

Its native point and differential are the retained outer preparation;
the signed velocity is read from the original box-side data.
-/
public theorem nativeCap_outer_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 1 ((nativeCapDifferentials quarter).get 1) := by
  intro time lower upper
  let point := Signed.SideSources.parameters.get 1 time
  let velocity := Signed.SideSources.velocities.get 1
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside 1 time lower upper
  refine ⟨point, velocity, (nativeTwo_domain quarter 1 ⟨point.x, point.y⟩ inside).1,
    Signed.SideSources.parameters_original 1 time, Signed.SideSources.velocities_original 1, ?_, ?_⟩
  · have reading := nativeCap_outer_region_point quarter time lower upper
    exact Canonical.ext (congrArg Point.x reading) (congrArg Point.y reading)
  · have reading := nativeCap_outer_region_tangent quarter time lower upper
    have coordinates := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) reading
    exact coordinates

/-- A cap parameter mapping to the axis has that same axis as its native preimage. -/
private theorem nativeCap_region_axis (quarter : Quadrant) (point : Canonical)
    (inside : Box.unit.Contains point)
    (target : (capMaps quarter).eval ⟨point.re, point.im⟩ = Quadrant.axis quarter) :
    (capRegion quarter).1.val.eval ⟨point.re, point.im⟩ = Quadrant.axis quarter := by
  have regionInside := (nativeTwo_domain quarter 1 point inside).2
  have mapped := (nativeTwo_target_geometry quarter 1 point inside).1.trans
    (nativeTwo_chart_data quarter 1 point inside).image_eq
  change (capMaps quarter).eval ⟨point.re, point.im⟩ =
    (caches.2.get quarter).map.eval ((capRegion quarter).1.val.eval ⟨point.re, point.im⟩) at mapped
  have row := congrArg (fun chart : RationalMap =>
    chart.eval ((capRegion quarter).1.val.eval ⟨point.re, point.im⟩)) (caches.2.get quarter).map_eq
  have image : (Sector.Triangle.toSector quarter).eval ((capRegion quarter).1.val.eval ⟨point.re, point.im⟩) =
      Quadrant.axis quarter := row.symm.trans (mapped.symm.trans target)
  have axisInside := Sector.Triangle.parameterize_contains quarter 1 0 (by decide) (by decide) (by decide)
  have axisEq : Sector.Triangle.parameterize quarter 1 0 = Quadrant.axis quarter := by
    rewrite [Sector.Triangle.parameterize_readback]
    rfl
  rewrite [axisEq] at axisInside
  have inverseAxis := Sector.Triangle.fromSector_toSector quarter (Quadrant.axis quarter) axisInside
  rewrite [(Sector.Triangle.toSector_vertices quarter).2.1] at inverseAxis
  exact (Sector.Triangle.fromSector_toSector quarter _ regionInside).symm.trans
    ((congrArg (Sector.Triangle.fromSector quarter).eval image).trans inverseAxis)

/-- The original collapsed cap side 0 retains its signed box velocity and axis curve. -/
public theorem nativeCap_collapsed0_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 0 ((nativeCapDifferentials quarter).get 0) := by
  intro time lower upper
  rcases nativeTwo_collapsed_geometry quarter (1, 0) (List.Mem.tail _ (List.Mem.head _)) time lower upper with
    ⟨point, velocity, domain, onSide, direction, zero⟩
  have pointEq : point = (⟨time, 0⟩ : Point Rational) := by
    have first := congrArg Canonical.re onSide
    have second := congrArg Canonical.im onSide
    apply Point.ext
    · change point.x = 0 + (time * (1 - 0) - 0 * (0 - 0)) at first
      exact first.trans (by ring1)
    · change point.y = 0 + (time * (0 - 0) + 0 * (1 - 0)) at second
      exact second.trans (by ring1)
  have inside : Box.unit.Contains (⟨time, 0⟩ : Canonical) :=
    ⟨lower, upper, show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide⟩
  have target : (capMaps quarter).eval ⟨time, 0⟩ = Quadrant.axis quarter := by
    rewrite [cap_original, Sector.Cap.Map.eval, Sector.Cap.parameterize_initial]
    rfl
  have regionAxis : (capRegion quarter).1.val.eval point = Quadrant.axis quarter := by
    rewrite [pointEq]
    exact nativeCap_region_axis quarter _ inside target
  have curve : Signed.SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter) :=
    vectorOfFn_apply _ quarter
  refine ⟨point, velocity, domain, onSide, direction, ?_, ?_⟩
  · have axis : (Signed.SideSources.axes quarter).point time = Sector.base quarter := by
      rewrite [curve, Line.segment_point]
      apply Canonical.ext <;> ring1
    change (Signed.SideSources.axes quarter).point time =
      (⟨((capRegion quarter).1.val.eval point).x, ((capRegion quarter).1.val.eval point).y⟩ : Canonical)
    rewrite [axis, regionAxis]
    rfl
  · change (Signed.SideSources.axisDifferentials.get quarter).tangent time = _
    have tangent := Signed.SideSources.segment_tangent (Sector.base quarter) (Sector.base quarter)
      curve (Signed.SideSources.axisDifferentials.get quarter) time
    have tangentZero : (Signed.SideSources.axisDifferentials.get quarter).tangent time = (0 : Canonical) := by
      rw [tangent]
      apply Canonical.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.zero_re, Basic.zero_im] <;> ring1
    have targetZero :
        (⟨(Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) (capRegion quarter).2.jacobian) velocity).x,
          (Point.Vector.transform
            (Matrix.RationalFunctions.eval (Point.environment point) (capRegion quarter).2.jacobian) velocity).y⟩ :
              Canonical) = 0 := Canonical.ext (congrArg Point.x zero) (congrArg Point.y zero)
    exact tangentZero.trans targetZero.symm

/-- The original collapsed cap side 3 retains its signed box velocity and axis curve. -/
public theorem nativeCap_collapsed3_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 3 ((nativeCapDifferentials quarter).get 3) := by
  intro time lower upper
  rcases nativeTwo_collapsed_geometry quarter (1, 3)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) time lower upper with
    ⟨point, velocity, domain, onSide, direction, zero⟩
  have pointEq : point = (⟨0, 1 - time⟩ : Point Rational) := by
    have first := congrArg Canonical.re onSide
    have second := congrArg Canonical.im onSide
    apply Point.ext
    · change point.x = 0 + (time * (0 - 0) - 0 * (0 - 1)) at first
      exact first.trans (by ring1)
    · change point.y = 1 + (time * (0 - 1) + 0 * (0 - 0)) at second
      exact second.trans (by ring1)
  have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have remainingUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have inside : Box.unit.Contains (⟨0, 1 - time⟩ : Canonical) :=
    ⟨show (0 : Rational) ≤ 0 by decide, show (0 : Rational) ≤ 1 by decide, remaining, remainingUpper⟩
  have target : (capMaps quarter).eval ⟨0, 1 - time⟩ = Quadrant.axis quarter := by
    rewrite [cap_original, Sector.Cap.Map.eval, Sector.Cap.parameterize_zero]
    rfl
  have regionAxis : (capRegion quarter).1.val.eval point = Quadrant.axis quarter := by
    rewrite [pointEq]
    exact nativeCap_region_axis quarter _ inside target
  have curve : Signed.SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter) :=
    vectorOfFn_apply _ quarter
  refine ⟨point, velocity, domain, onSide, direction, ?_, ?_⟩
  · have axis : (Signed.SideSources.axes quarter).point time = Sector.base quarter := by
      rewrite [curve, Line.segment_point]
      apply Canonical.ext <;> ring1
    change (Signed.SideSources.axes quarter).point time =
      (⟨((capRegion quarter).1.val.eval point).x, ((capRegion quarter).1.val.eval point).y⟩ : Canonical)
    rewrite [axis, regionAxis]
    rfl
  · change (Signed.SideSources.axisDifferentials.get quarter).tangent time = _
    have tangent := Signed.SideSources.segment_tangent (Sector.base quarter) (Sector.base quarter)
      curve (Signed.SideSources.axisDifferentials.get quarter) time
    have tangentZero : (Signed.SideSources.axisDifferentials.get quarter).tangent time = (0 : Canonical) := by
      rw [tangent]
      apply Canonical.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.zero_re, Basic.zero_im] <;> ring1
    have targetZero :
        (⟨(Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) (capRegion quarter).2.jacobian) velocity).x,
          (Point.Vector.transform
            (Matrix.RationalFunctions.eval (Point.environment point) (capRegion quarter).2.jacobian) velocity).y⟩ :
              Canonical) = 0 := Canonical.ext (congrArg Point.x zero) (congrArg Point.y zero)
    exact tangentZero.trans targetZero.symm

/-- The cap's original reversed inner occurrence follows the top side of its parameter box.

The native curve and differential remain those of the retained reversed chord.
The negative box velocity accounts for reversal of the original inner occurrence.
-/
public theorem nativeCap_inner_geometry (quarter : Quadrant) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 2 ((nativeCapDifferentials quarter).get 2) := by
  intro time lower upper
  let point : Point Rational := ⟨1 - time, 1⟩
  let velocity : Point Rational := ⟨-1, 0⟩
  have first : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have last : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    ⟨first, last, show (0 : Rational) ≤ 1 by decide, show (1 : Rational) ≤ 1 by decide⟩
  have domain := (nativeTwo_domain quarter 1 ⟨point.x, point.y⟩ inside).1
  refine ⟨point, velocity, domain, ?_, by decide, ?_, ?_⟩
  · apply Canonical.ext
    · change 1 - time = 1 + (time * (0 - 1) - 0 * (1 - 1))
      ring1
    · change (1 : Rational) = 1 + (time * (1 - 1) + 0 * (0 - 1))
      ring1
  · have reverse := inner_reverse_point quarter (innerChords.get quarter) (innerPhases.get quarter)
      (innerPhaseSources.get quarter) (innerConnections.get quarter) (innerReverses.get quarter) time
    have reading := (inner_region_points quarter (innerChords.get quarter) (1 - time) first last).2
    change (innerReverses.get quarter).curve.point time =
      (⟨((capRegion quarter).1.val.eval point).x, ((capRegion quarter).1.val.eval point).y⟩ : Canonical)
    exact reverse.trans (Canonical.ext (congrArg Point.x reading) (congrArg Point.y reading))
  · let expressions := (capRegion quarter).2
    have column : Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity =
        ⟨-((expressions.first.get 0).get 0).eval (Point.environment point),
          -((expressions.first.get 0).get 1).eval (Point.environment point)⟩ := by
      rewrite [expressions.jacobian_eq]
      apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map] <;> ring1
    have reading := (inner_region_tangents quarter (innerChords.get quarter) (1 - time) first last).2
    have reverse := inner_reverse_tangent quarter (innerChords.get quarter) (innerPhases.get quarter)
      (innerPhaseSources.get quarter) (innerConnections.get quarter) (innerReverses.get quarter) time lower upper
    change (innerReverses.get quarter).differential.tangent time =
      (⟨(Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).x,
        (Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).y⟩ : Canonical)
    rw [reverse, column]
    apply Canonical.ext
    · change -((innerChords.get quarter).differential.tangent (1 - time)).re = _
      exact congrArg Neg.neg (congrArg Point.x reading).symm
    · change -((innerChords.get quarter).differential.tangent (1 - time)).im = _
      exact congrArg Neg.neg (congrArg Point.y reading).symm

/-- Each original cap side follows its own retained region occurrence and signed velocity.

The two collapsed sides, outer side and reversed inner side keep their
original curve and differential owners and the cap region's expression bank.
-/
public theorem nativeCap_geometry (quarter : Quadrant) (side : Fin 4) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 side ((nativeCapDifferentials quarter).get side) := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · exact nativeCap_collapsed0_geometry quarter
  · exact nativeCap_outer_geometry quarter
  · exact nativeCap_inner_geometry quarter
  · exact nativeCap_collapsed3_geometry quarter

/-- Each original cap programme admits its actual chart-pullback side coefficient.

The original curve and differential are retained with their signed region
geometry and the same two curvature caches used by the chart view.
-/
public theorem nativeCap_pullback_admitted (quarter : Quadrant) (side : Fin 4) :
    ((nativeCapPrograms quarter).get side).Admits
      (RationalForm.coefficient ((nativeTwoChartArea quarter).cells 1).localMetric.scaled.forms
        ((nativeCapCurves quarter).get side) ((nativeCapDifferentials quarter).get side)) := by
  exact (nativeTwoChartArea quarter).side_admitted 1 side ((nativeCapDifferentials quarter).get side)
    (nativeCap_geometry quarter side) (nativeCap_admitted quarter side)

/-- Each original triangle programme admits its actual chart-pullback side coefficient.

The original programme, curve and differential are retained. The conversion
uses the genuine mapped-side geometry and the two metric curvature caches.
-/
public theorem nativeTriangle_pullback_admitted (quarter : Quadrant) (side : Fin 4) :
    ((nativeTrianglePrograms quarter).get side).Admits
      (RationalForm.coefficient ((nativeTwoChartArea quarter).cells 0).localMetric.scaled.forms
        ((nativeTriangleCurves quarter).get side) ((nativeTriangleDifferentials quarter).get side)) := by
  exact (nativeTwoChartArea quarter).side_admitted 0 side ((nativeTriangleDifferentials quarter).get side)
    (nativeTriangle_geometry quarter side) (nativeTriangle_admitted quarter side)

/-- The retained chart image reads the original physical triangle side point.

The original image and physical curves remain distinct. Their point readings
are compared through the original region map and its chart composition.
-/
public theorem nativeTriangleImage_physical_point (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTriangleImageCaches quarter).2.1.val.get side).target.curve.point time =
      ((Signed.SideSources.triangleCurves quarter).get side).point time := by
  let cached := nativeTriangleImageCaches quarter
  let prepared := cached.1.val.get side
  let point := Signed.SideSources.parameters.get side time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside side time lower upper
  have geometry : Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 side prepared.differential := by
    change Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      0 side ((cached.1.val.get side).differential)
    rw [cached.1.property, nativeTriangleSidePreparations_differential]
    exact nativeTriangle_geometry quarter side
  have sourceDefined := nativeTriangleSide_defined quarter side time lower upper
  have coordinatePoint : (prepared.rationalMap 0).eval (⟨time, 0⟩ : Point Rational) =
      prepared.chartPoint time := prepared.rationalMap_eval 0 _ sourceDefined
  have basePoint := Sources.TransportGeometry.base_eval prepared 0 side geometry time lower upper sourceDefined
  have parameter := Signed.SideSources.parameters_original side time
  have nativePoint : prepared.chartPoint time = (triangleRegion quarter).1.val.eval point := by
    have sample := congrArg (fun value : Canonical =>
      (triangleRegion quarter).1.val.eval ⟨value.re, value.im⟩) parameter.symm
    exact coordinatePoint.symm.trans (basePoint.trans sample)
  have regionImage := (nativeTwo_target_geometry quarter 0 ⟨point.x, point.y⟩ inside).1.trans
    (nativeTwo_chart_data quarter 0 ⟨point.x, point.y⟩ inside).image_eq
  change (Curvature.triangleMaps.get quarter).eval point =
    (caches.2.get quarter).map.eval ((triangleRegion quarter).1.val.eval point) at regionImage
  have chartPoint : ((nativeTwoChartArea quarter).cells 0).chart.map.eval (prepared.chartPoint time) =
      (Curvature.triangleMaps.get quarter).eval point :=
    (congrArg ((nativeTwoChartArea quarter).cells 0).chart.map.eval nativePoint).trans
      ((congrArg (fun chart : RationalMap => chart.eval ((triangleRegion quarter).1.val.eval point))
        (nativeTwoChartArea_triangle quarter).1).trans regionImage.symm)
  exact (nativeTriangleImage_point quarter side time lower upper).trans
    ((congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) chartPoint).trans
      (Signed.SideSources.triangle_positions quarter side time).symm)

/-- Every original physical triangle side has a nonzero denominator at every parameter. -/
public theorem nativeTrianglePhysical_defined (quarter : Quadrant) (side : Fin 4) (time : Rational) :
    ((Signed.SideSources.triangleCurves quarter).get side).denominatorAt time ≠ 0 := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · change (boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 0).denominatorAt time ≠ 0
    rw [Cells.quadrant_primary, boundaries.radial_out_curve quarter]
    exact Line.segment_defined _ _ time
  · exact Signed.SideSources.chord_defined quarter time
  · change (boundaries.curve (Cells.quadrant (Cells.primaryFace quarter)) 2).denominatorAt time ≠ 0
    rw [Cells.quadrant_primary, boundaries.radial_in_curve quarter]
    exact Line.segment_defined _ _ time
  · exact Line.segment_defined 0 0 time

/-- The retained image and physical sides have the same signed tangent at every unit parameter.

The original image and physical differentials remain distinct. The genuine
whole-interval point agreement and both denominator domains imply the finite
cross-polynomial identity, whose formal derivative gives this equality.
-/
public theorem nativeTriangleImage_physical_tangent (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTriangleImageCaches quarter).2.1.val.get side).differential.tangent time =
      ((Signed.SideSources.triangleDifferentials quarter).get side).tangent time := by
  apply RationalCurve.Differential.tangent_eq_of_interval
    ((Signed.SideSources.triangleDifferentials quarter).get side)
    ((nativeTriangleImageCaches quarter).2.1.val.get side).differential 0 1 (by decide)
  · intro sample sampleLower sampleUpper
    exact ⟨nativeTrianglePhysical_defined quarter side sample,
      nativeTriangleImage_defined quarter side sample sampleLower sampleUpper,
      nativeTriangleImage_physical_point quarter side sample sampleLower sampleUpper⟩
  · exact nativeTrianglePhysical_defined quarter side time
  · exact nativeTriangleImage_defined quarter side time lower upper

/-- The original physical triangle programme admits its retained chart-image coefficient.

The image and physical sides keep their distinct curve and differential
owners. Whole-side point and signed-tangent agreement transports the original
programme's admission to the physical form of the triangle chart view.
-/
public theorem nativeTriangleImage_physical_admitted (quarter : Quadrant) (side : Fin 4) :
    ((Signed.PhysicalSources.triangleRows.get quarter).get side).Admits
      (RationalForm.coefficient ((nativeTwoChartArea quarter).cells 0).physical.scaled.forms
        ((nativeTriangleImageCaches quarter).2.1.val.get side).target.curve
        ((nativeTriangleImageCaches quarter).2.1.val.get side).differential) := by
  apply (Signed.PhysicalSources.triangle_admitted quarter side).congr
  intro time lower upper
  exact RationalForm.coefficient_eq_of_point_tangent_eq _
    ((Signed.SideSources.triangleDifferentials quarter).get side)
    ((nativeTriangleImageCaches quarter).2.1.val.get side).differential time time
    (nativeTriangleImage_physical_point quarter side time lower upper).symm
    (nativeTriangleImage_physical_tangent quarter side time lower upper).symm

/-- Positive unit orientation preserves a programme's original form admission. -/
public theorem oriented_admitted (program : RefinementProgram) (forms : VectorData (RationalFunction 2) 2)
    (curve : RationalCurve) (differential : curve.Differential) (orientation : Rational)
    (positive : orientation = 1) (admitted : program.Admits (RationalForm.coefficient forms curve differential)) :
    program.Admits (fun time =>
      ⟨orientation * RationalForm.value forms ⟨(curve.point time).re, (curve.point time).im⟩
        ⟨(differential.tangent time).re, (differential.tangent time).im⟩, 0⟩) := by
  apply admitted.congr
  intro time _ _
  dsimp only [RationalForm.coefficient]
  rewrite [positive, Fraction.Field.one_mul]
  rfl

/-- The original physical programme admits the positively oriented triangle chart image.

The orientation is read from the original chart view. The programme, form,
image curve and differential remain those of the retained physical source.
-/
public theorem nativeTriangleImage_oriented_admitted (quarter : Quadrant) (side : Fin 4) :
    let image := (nativeTriangleImageCaches quarter).2.1.val.get side
    ((Signed.PhysicalSources.triangleRows.get quarter).get side).Admits (fun time =>
      ⟨((nativeTwoChartArea quarter).cells 0).orientation.sign * RationalForm.value
        ((nativeTwoChartArea quarter).cells 0).physical.scaled.forms
        ⟨(image.target.curve.point time).re, (image.target.curve.point time).im⟩
        ⟨(image.differential.tangent time).re, (image.differential.tangent time).im⟩, 0⟩) := by
  exact oriented_admitted _ _ _ _ _ (nativeTwoChartArea_triangle quarter).2.2
    (nativeTriangleImage_physical_admitted quarter side)

/-- Construct the original triangle's physical source comparison from its saved chart images.

The native source, image preparations and negative correction bank are used once.
The resulting comparison retains the native area and original physical side whole.
-/
public def nativeTriangleChartSource (quarter : Quadrant) :
    (cached : {value : _ // value = nativeTriangleImageCaches quarter}) ×
    (_correction : {value : NegativeTriangleBank quarter // value = negativeTriangleCorrectionBank quarter}) ×
    {original : (nativeTwoChartArea quarter).Source // original = (nativeTwoChartArea quarter).sources} ×
    {original : NativeTrianglePreparations quarter // original = cached.val.1.val} ×
    {original : NativeTriangleImages quarter cached.val.1.val // original = cached.val.2.1.val} ×
    {result : Family.SourceComparison ((nativeTwoAreas quarter).get 0)
      (Signed.PhysicalSources.triangleRows.get quarter) //
      result.area = ((nativeTwoChartArea quarter).sources.bank.get 0).area ∧
      result.sides = (Signed.PhysicalSources.triangleSources.bank.get quarter).sides} := by
  let view := nativeTwoChartArea quarter
  let cached := nativeTriangleImageCaches quarter
  let prepared := cached.1.val
  let images := cached.2.1.val
  let firsts := cached.2.2
  let curves := nativeTriangleImageCurves quarter images
  let diffs := nativeTriangleImageDifferentials quarter images
  let change := (sourceForms.get quarter).2.2
  let region := (regionCorrections.get quarter).1
  let correction := negativeTriangleCorrectionBank quarter
  have original : ∀ side, (prepared.get side).differential = (nativeTriangleDifferentials quarter).get side := by
    intro side
    change (cached.1.val.get side).differential = (nativeTriangleDifferentials quarter).get side
    rw [cached.1.property]
    exact nativeTriangleSidePreparations_differential quarter side
  have tangent {first last : RationalCurve} (same : first = last)
      {firstData : first.Differential} {lastData : last.Differential} (dataSame : HEq firstData lastData)
      (time : Rational) : firstData.tangent time = lastData.tangent time := by
    cases same
    have equal : firstData = lastData := eq_of_heq dataSame
    cases equal
    rfl
  have imageAdmission : ∀ side, ((Signed.PhysicalSources.triangleRows.get quarter).get side).Admits
      (fun time => ⟨(view.cells 0).orientation.sign * RationalForm.value (view.cells 0).physical.scaled.forms
        ⟨(((curves.get side).point time).re), (((curves.get side).point time).im)⟩
        ⟨(((diffs.get side).tangent time).re), (((diffs.get side).tangent time).im)⟩, 0⟩) := by
    intro side
    apply (nativeTriangleImage_oriented_admitted quarter side).congr
    intro time _ _
    have curveEq := nativeTriangleImageCurves_original quarter images side
    have tangentEq := tangent curveEq (nativeTriangleImageDifferentials_original quarter images side) time
    have pointEq := congrArg (fun curve : RationalCurve => curve.point time) curveEq
    exact congrArg₂ (fun (point velocity : Canonical) =>
      (⟨(view.cells 0).orientation.sign * RationalForm.value (view.cells 0).physical.scaled.forms
        ⟨point.re, point.im⟩ ⟨velocity.re, velocity.im⟩, 0⟩ : Canonical)) pointEq.symm tangentEq.symm
  have correctionAdmission : ∀ side, ((negativeTriangleCorrectionPrograms quarter).get side).Admits
      (fun time => ⟨(-(view.cells 0).orientation.sign) * RationalForm.value change.forms
        ⟨(((nativeTriangleCurves quarter).get side).point time).re,
          (((nativeTriangleCurves quarter).get side).point time).im⟩
        ⟨(((nativeTriangleDifferentials quarter).get side).tangent time).re,
          (((nativeTriangleDifferentials quarter).get side).tangent time).im⟩, 0⟩) := by
    intro side
    apply (negativeTriangleCorrection_admitted quarter side).congr
    intro time _ _
    rw [(nativeTwoChartArea_triangle quarter).2.2]
    apply Canonical.ext <;> ring1
  let domains := fun (point : Canonical) (inside : Box.unit.Contains point) =>
    correction_domains quarter (caches.2.get quarter) (sourceExpressions.get quarter) (sourceForms.get quarter)
      ((triangleRegion quarter).1.val.eval ⟨point.re, point.im⟩)
      (triangle_preimage_domain quarter ⟨point.re, point.im⟩ inside).2
  have oriented : negativeCorrectionArea =
      correctionAreaProgram.scale (⟨-(view.cells 0).orientation.sign, 0⟩ : Canonical) := by
    rw [(nativeTwoChartArea_triangle quarter).2.2]
    exact negativeCorrectionArea_original
  let result := view.sourceOfSides view.sources 0 (nativeTriangleCurves quarter)
    (nativeTriangleDifferentials quarter) (nativeTriangle_geometry quarter) prepared original
    (nativeTriangleSide_defined quarter) images
    (fun side => (firsts.get side).1.val) (fun side => (firsts.get side).1.property)
    (fun side => (firsts.get side).2.val) (fun side => (firsts.get side).2.property)
    curves diffs (nativeTriangleImageCurves_original quarter images)
    (nativeTriangleImageDifferentials_original quarter images) change (nativeTriangle_admitted quarter)
    (Signed.PhysicalSources.triangleRows.get quarter) (negativeTriangleCorrectionPrograms quarter)
    (Signed.PhysicalSources.triangleSources.bank.get quarter).sides
    (Signed.PhysicalSources.triangleSources.bank.get quarter).sides_eq imageAdmission correctionAdmission
    (nativeTwoObservations quarter 0) (triangleTargetObservations quarter) correction.observations
    correctionFamily (triangleRegion quarter).2 (fun _ => rfl) region.composed_eq
    (fun point inside => (triangle_preimage_domain quarter ⟨point.re, point.im⟩ inside).1)
    (fun point inside component => change.forms_defined_of_coordinates (domains point inside).1
      (domains point inside).2 component)
    change.derivatives change.derivatives_eq region.partials
    (region.partials_eq.1.trans (congrArg
      (fun value : VectorData (RationalFunction 2) 2 => (value.get 0).derivative 1) region.pulled_eq))
    (region.partials_eq.2.trans (congrArg
      (fun value : VectorData (RationalFunction 2) 2 => (value.get 1).derivative 0) region.pulled_eq))
    region.curl change.exterior region.curl_eq change.exterior_eq
    (fun point inside => (domains point inside).1) (fun point inside => (domains point inside).2)
    (triangle_correction_integrates quarter) negativeCorrectionArea oriented correction.image.1
    negativeCorrectionArea.geometric rfl
  exact ⟨⟨cached, rfl⟩, ⟨correction, rfl⟩, result⟩

/-- The cap side preparations retain the original curve indices and saved outer preparation. -/
public abbrev NativeCapPreparations (quarter : Quadrant) :=
  DependentVector (fun side : Fin 4 => Prepared ((nativeCapCurves quarter).get side) 0 1)

/-- Adopt the outer preparation and prepare the saved axis and reversed-inner differentials. -/
@[expose] public def nativeCapSidePreparations (quarter : Quadrant) : NativeCapPreparations quarter :=
  .cons (Prepared.ofDifferential ((nativeCapDifferentials quarter).get 0) 0 1)
    (.cons (nativeSide quarter 1).2.1
      (.cons (Prepared.ofDifferential ((nativeCapDifferentials quarter).get 2) 0 1)
        (.cons (Prepared.ofDifferential ((nativeCapDifferentials quarter).get 3) 0 1) .nil)))

/-- Every cap preparation uses its original retained differential. -/
public theorem nativeCapSidePreparations_differential (quarter : Quadrant) (side : Fin 4) :
    ((nativeCapSidePreparations quarter).get side).differential =
      (nativeCapDifferentials quarter).get side := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl <;> rfl

/-- Each retained cap curve is defined throughout its original unit occurrence. -/
public theorem nativeCapSide_defined (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeCapCurves quarter).get side).denominatorAt time ≠ 0 := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · change (Signed.SideSources.axes quarter).denominatorAt time ≠ 0
    rw [show Signed.SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter)
      from vectorOfFn_apply _ quarter]
    exact Line.segment_defined _ _ time
  · exact native_side_defined quarter 1 time
  · have first : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have last : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
    have defined := (innerChords.get quarter).horizontal.defined (1 - time)
      (inner_domains quarter (innerChords.get quarter) (1 - time) first last).2.2
    change (innerReverses.get quarter).curve.denominatorAt time ≠ 0
    rw [(innerReverses.get quarter).curve_eq]
    exact (innerChords.get quarter).horizontal.curve.denominatorAt_precompose_ne
      Signed.SideSources.reflection time (1 - time) (Signed.SideSources.reflection_value time) defined
  · change (Signed.SideSources.axes quarter).denominatorAt time ≠ 0
    rw [show Signed.SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter)
      from vectorOfFn_apply _ quarter]
    exact Line.segment_defined _ _ time

/-- The cap preparation reads the original region point at its signed box parameter. -/
public theorem nativeCapSide_region_point (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeCapSidePreparations quarter).get side).chartPoint time =
      (capRegion quarter).1.val.eval (Signed.SideSources.parameters.get side time) := by
  let prepared := (nativeCapSidePreparations quarter).get side
  have geometry : Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 side prepared.differential := by
    change Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun cell => ((nativeTwoRegions quarter).get cell).1)
      (expressions := fun cell => ((nativeTwoRegions quarter).get cell).2)
      1 side ((nativeCapSidePreparations quarter).get side).differential
    rw [nativeCapSidePreparations_differential]
    exact nativeCap_geometry quarter side
  have sourceDefined := nativeCapSide_defined quarter side time lower upper
  have coordinatePoint : (prepared.rationalMap 0).eval (⟨time, 0⟩ : Point Rational) =
      prepared.chartPoint time := prepared.rationalMap_eval 0 _ sourceDefined
  have basePoint := Sources.TransportGeometry.base_eval prepared 1 side geometry time lower upper sourceDefined
  have parameter := Signed.SideSources.parameters_original side time
  have sample := congrArg (fun value : Canonical =>
    (capRegion quarter).1.val.eval ⟨value.re, value.im⟩) parameter.symm
  exact coordinatePoint.symm.trans (basePoint.trans sample)

/-- The original chart is defined on each cap side at every unit parameter. -/
public theorem nativeCapSide_chartDefined (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTwoChartArea quarter).cells 1).chart.map.Defined
      (((nativeCapSidePreparations quarter).get side).chartPoint time) := by
  let point := Signed.SideSources.parameters.get side time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside side time lower upper
  rw [(nativeTwoChartArea_cap quarter).1, nativeCapSide_region_point quarter side time lower upper]
  exact (row_admitted quarter (caches.2.get quarter) _ (nativeTwo_domain quarter 1 ⟨point.x, point.y⟩ inside).2).1

/-- The chart image family remains indexed by the same four original preparations. -/
public abbrev NativeCapImages (quarter : Quadrant) (prepared : NativeCapPreparations quarter) :=
  DependentVector (fun side => (prepared.get side).Composition ((nativeTwoChartArea quarter).cells 1).chart.map)

/-- Both first-derivative banks remain attached to each original chart composition. -/
public abbrev NativeCapImageFirsts (quarter : Quadrant) (prepared : NativeCapPreparations quarter)
    (images : NativeCapImages quarter prepared) :=
  DependentVector (fun side =>
    (_source : {value : RationalMap.FirstDerivatives //
      RationalMap.FirstDerivatives.Equations (images.get side).coordinates.val value}) ×
    {value : RationalMap.FirstDerivatives //
      RationalMap.FirstDerivatives.Equations (images.get side).actual.1 value})

/-- Construct the actual cap chart compositions and their source and target first banks once.

The original outer preparation is adopted, and the remaining
preparations use the exact saved differentials. Each composition is built
from that same stored preparation and the original phi chart. The retained
first banks describe its actual source coordinate map and composite map.
-/
public def nativeCapImageCaches (quarter : Quadrant) :
    (prepared : {value : NativeCapPreparations quarter // value = nativeCapSidePreparations quarter}) ×
    (images : {value : NativeCapImages quarter prepared.val // ∀ side,
      value.get side = Prepared.Composition.prepare (prepared.val.get side)
        ((nativeTwoChartArea quarter).cells 1).chart.map}) ×
      NativeCapImageFirsts quarter prepared.val images.val := by
  let prepared := nativeCapSidePreparations quarter
  let image := fun side : Fin 4 =>
    Prepared.Composition.prepare (prepared.get side) ((nativeTwoChartArea quarter).cells 1).chart.map
  let images := DependentVector.ofFn image
  let firsts : NativeCapImageFirsts quarter prepared images := DependentVector.ofFn fun side : Fin 4 =>
    let source := (images.get side).coordinates.val
    let target := (images.get side).actual.1
    ⟨⟨RationalMap.FirstDerivatives.ofMap source, RationalMap.FirstDerivatives.ofMap_equations source⟩,
      ⟨RationalMap.FirstDerivatives.ofMap target, RationalMap.FirstDerivatives.ofMap_equations target⟩⟩
  exact ⟨⟨prepared, rfl⟩, ⟨images, DependentVector.ofFn_get image⟩, firsts⟩

/-- Collect the target curves of the supplied original cap image compositions. -/
@[expose] public def nativeCapImageCurves (quarter : Quadrant)
    {prepared : NativeCapPreparations quarter} (images : NativeCapImages quarter prepared) :
    VectorData RationalCurve 4 :=
  vectorOfFn fun side => (images.get side).target.curve

/-- Each collected curve is the target of the same supplied composition. -/
public theorem nativeCapImageCurves_original (quarter : Quadrant)
    {prepared : NativeCapPreparations quarter} (images : NativeCapImages quarter prepared) (side : Fin 4) :
    (nativeCapImageCurves quarter images).get side = (images.get side).target.curve :=
  vectorOfFn_apply (fun side => (images.get side).target.curve) side

/-- Collect each supplied image differential over its corresponding collected target curve.

The construction transports the differential already retained by each composition;
it does not prepare another curve or differential.
-/
public def nativeCapImageDifferentials (quarter : Quadrant)
    {prepared : NativeCapPreparations quarter} (images : NativeCapImages quarter prepared) :
    DependentVector (fun side => ((nativeCapImageCurves quarter images).get side).Differential) :=
  DependentVector.ofFn fun side =>
    cast (congrArg RationalCurve.Differential (nativeCapImageCurves_original quarter images side)).symm
      (images.get side).differential

/-- Each collected differential is the one retained by the same supplied composition. -/
public theorem nativeCapImageDifferentials_original (quarter : Quadrant)
    {prepared : NativeCapPreparations quarter} (images : NativeCapImages quarter prepared) (side : Fin 4) :
    HEq ((nativeCapImageDifferentials quarter images).get side) (images.get side).differential := by
  let data := fun index : Fin 4 =>
    cast (congrArg RationalCurve.Differential (nativeCapImageCurves_original quarter images index)).symm
      (images.get index).differential
  exact (heq_of_eq (DependentVector.ofFn_get data side)).trans (cast_heq _ _)

/-- The retained chart-image quotient has its true whole-occurrence denominator domain. -/
public theorem nativeCapImage_defined (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeCapImageCaches quarter).2.1.val.get side).target.curve.denominatorAt time ≠ 0 := by
  let cached := nativeCapImageCaches quarter
  have chart : ((nativeTwoChartArea quarter).cells 1).chart.map.Defined
      ((cached.1.val.get side).chartPoint time) := by
    rewrite [cached.1.property]
    exact nativeCapSide_chartDefined quarter side time lower upper
  exact (cached.2.1.val.get side).defined time (nativeCapSide_defined quarter side time lower upper) chart

/-- The retained image curve reads the actual phi image of the same original prepared side point. -/
public theorem nativeCapImage_point (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeCapImageCaches quarter).2.1.val.get side).target.curve.point time =
      ⟨(((nativeTwoChartArea quarter).cells 1).chart.map.eval
          (((nativeCapImageCaches quarter).1.val.get side).chartPoint time)).x,
        (((nativeTwoChartArea quarter).cells 1).chart.map.eval
          (((nativeCapImageCaches quarter).1.val.get side).chartPoint time)).y⟩ := by
  let cached := nativeCapImageCaches quarter
  let image := cached.2.1.val.get side
  have source := nativeCapSide_defined quarter side time lower upper
  have chart : ((nativeTwoChartArea quarter).cells 1).chart.map.Defined
      ((cached.1.val.get side).chartPoint time) := by
    rewrite [cached.1.property]
    exact nativeCapSide_chartDefined quarter side time lower upper
  exact (image.target.point time (image.result_defined time source chart)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
      (image.result_eval time source chart))

/-- The retained cap image reads the distinct original physical side point. -/
public theorem nativeCapImage_physical_point (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeCapImageCaches quarter).2.1.val.get side).target.curve.point time =
      ((Signed.SideSources.capCurves quarter).get side).point time := by
  let cached := nativeCapImageCaches quarter
  let prepared := cached.1.val.get side
  let point := Signed.SideSources.parameters.get side time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside side time lower upper
  have nativePoint : prepared.chartPoint time = (capRegion quarter).1.val.eval point := by
    change (cached.1.val.get side).chartPoint time = _
    rw [cached.1.property]
    exact nativeCapSide_region_point quarter side time lower upper
  have regionImage := (nativeTwo_target_geometry quarter 1 ⟨point.x, point.y⟩ inside).1.trans
    (nativeTwo_chart_data quarter 1 ⟨point.x, point.y⟩ inside).image_eq
  change (capMaps quarter).eval point =
    (caches.2.get quarter).map.eval ((capRegion quarter).1.val.eval point) at regionImage
  have chartPoint : ((nativeTwoChartArea quarter).cells 1).chart.map.eval (prepared.chartPoint time) =
      (capMaps quarter).eval point :=
    (congrArg ((nativeTwoChartArea quarter).cells 1).chart.map.eval nativePoint).trans
      ((congrArg (fun chart : RationalMap => chart.eval ((capRegion quarter).1.val.eval point))
        (nativeTwoChartArea_cap quarter).1).trans regionImage.symm)
  exact (nativeCapImage_point quarter side time lower upper).trans
    ((congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) chartPoint).trans
      (Signed.SideSources.cap_positions quarter side time).symm)

/-- The retained image and physical sides have the same signed tangent at every unit parameter.

The original image and physical differentials remain distinct. The genuine
whole-interval point agreement and both denominator domains imply the finite
cross-polynomial identity, whose formal derivative gives this equality.
-/
public theorem nativeCapImage_physical_tangent (quarter : Quadrant) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeCapImageCaches quarter).2.1.val.get side).differential.tangent time =
      ((Signed.SideSources.capDifferentials quarter).get side).tangent time := by
  apply RationalCurve.Differential.tangent_eq_of_interval
    ((Signed.SideSources.capDifferentials quarter).get side)
    ((nativeCapImageCaches quarter).2.1.val.get side).differential 0 1 (by decide)
  · intro sample sampleLower sampleUpper
    exact ⟨Signed.PhysicalSources.cap_source_defined quarter side sample,
      nativeCapImage_defined quarter side sample sampleLower sampleUpper,
      nativeCapImage_physical_point quarter side sample sampleLower sampleUpper⟩
  · exact Signed.PhysicalSources.cap_source_defined quarter side time
  · exact nativeCapImage_defined quarter side time lower upper

/-- The original physical cap programme admits its retained chart-image coefficient.

The image and physical sides keep their distinct curve and differential
owners. Whole-side point and signed-tangent agreement transports the original
programme's admission to the physical form of the cap chart view.
-/
public theorem nativeCapImage_physical_admitted (quarter : Quadrant) (side : Fin 4) :
    ((Signed.PhysicalSources.capRows.get quarter).get side).Admits
      (RationalForm.coefficient ((nativeTwoChartArea quarter).cells 1).physical.scaled.forms
        ((nativeCapImageCaches quarter).2.1.val.get side).target.curve
        ((nativeCapImageCaches quarter).2.1.val.get side).differential) := by
  apply (Signed.PhysicalSources.cap_admitted quarter side).congr
  intro time lower upper
  exact RationalForm.coefficient_eq_of_point_tangent_eq _
    ((Signed.SideSources.capDifferentials quarter).get side)
    ((nativeCapImageCaches quarter).2.1.val.get side).differential time time
    (nativeCapImage_physical_point quarter side time lower upper).symm
    (nativeCapImage_physical_tangent quarter side time lower upper).symm

/-- The original physical programme admits the positively oriented cap chart image.

The orientation is read from the original chart view. The programme, form,
image curve and differential remain those of the retained physical source.
-/
public theorem nativeCapImage_oriented_admitted (quarter : Quadrant) (side : Fin 4) :
    let image := (nativeCapImageCaches quarter).2.1.val.get side
    ((Signed.PhysicalSources.capRows.get quarter).get side).Admits (fun time =>
      ⟨((nativeTwoChartArea quarter).cells 1).orientation.sign * RationalForm.value
        ((nativeTwoChartArea quarter).cells 1).physical.scaled.forms
        ⟨(image.target.curve.point time).re, (image.target.curve.point time).im⟩
        ⟨(image.differential.tangent time).re, (image.differential.tangent time).im⟩, 0⟩) := by
  exact oriented_admitted _ _ _ _ _ (nativeTwoChartArea_cap quarter).2.2
    (nativeCapImage_physical_admitted quarter side)

/-- Construct the original cap's physical source comparison from its saved chart images.

The native source, image preparations and negative correction bank are used once.
The resulting comparison retains the native area and original physical side whole.
-/
public def nativeCapChartSource (quarter : Quadrant) :
    (cached : {value : _ // value = nativeCapImageCaches quarter}) ×
    (_correction : {value : NegativeCapBank quarter // value = negativeCapCorrectionBank quarter}) ×
    {original : (nativeTwoChartArea quarter).Source // original = (nativeTwoChartArea quarter).sources} ×
    {original : NativeCapPreparations quarter // original = cached.val.1.val} ×
    {original : NativeCapImages quarter cached.val.1.val // original = cached.val.2.1.val} ×
    {result : Family.SourceComparison ((nativeTwoAreas quarter).get 1)
      (Signed.PhysicalSources.capRows.get quarter) //
      result.area = ((nativeTwoChartArea quarter).sources.bank.get 1).area ∧
      result.sides = (Signed.PhysicalSources.capSources.bank.get quarter).sides} := by
  let view := nativeTwoChartArea quarter
  let cached := nativeCapImageCaches quarter
  let prepared := cached.1.val
  let images := cached.2.1.val
  let firsts := cached.2.2
  let curves := nativeCapImageCurves quarter images
  let diffs := nativeCapImageDifferentials quarter images
  let change := (sourceForms.get quarter).2.2
  let region := (regionCorrections.get quarter).2
  let correction := negativeCapCorrectionBank quarter
  have original : ∀ side, (prepared.get side).differential = (nativeCapDifferentials quarter).get side := by
    intro side
    change (cached.1.val.get side).differential = (nativeCapDifferentials quarter).get side
    rw [cached.1.property]
    exact nativeCapSidePreparations_differential quarter side
  have tangent {first last : RationalCurve} (same : first = last)
      {firstData : first.Differential} {lastData : last.Differential} (dataSame : HEq firstData lastData)
      (time : Rational) : firstData.tangent time = lastData.tangent time := by
    cases same
    have equal : firstData = lastData := eq_of_heq dataSame
    cases equal
    rfl
  have imageAdmission : ∀ side, ((Signed.PhysicalSources.capRows.get quarter).get side).Admits
      (fun time => ⟨(view.cells 1).orientation.sign * RationalForm.value (view.cells 1).physical.scaled.forms
        ⟨(((curves.get side).point time).re), (((curves.get side).point time).im)⟩
        ⟨(((diffs.get side).tangent time).re), (((diffs.get side).tangent time).im)⟩, 0⟩) := by
    intro side
    apply (nativeCapImage_oriented_admitted quarter side).congr
    intro time _ _
    have curveEq := nativeCapImageCurves_original quarter images side
    have tangentEq := tangent curveEq (nativeCapImageDifferentials_original quarter images side) time
    have pointEq := congrArg (fun curve : RationalCurve => curve.point time) curveEq
    exact congrArg₂ (fun (point velocity : Canonical) =>
      (⟨(view.cells 1).orientation.sign * RationalForm.value (view.cells 1).physical.scaled.forms
        ⟨point.re, point.im⟩ ⟨velocity.re, velocity.im⟩, 0⟩ : Canonical)) pointEq.symm tangentEq.symm
  have correctionAdmission : ∀ side, ((negativeCapCorrectionPrograms quarter).get side).Admits
      (fun time => ⟨(-(view.cells 1).orientation.sign) * RationalForm.value change.forms
        ⟨(((nativeCapCurves quarter).get side).point time).re,
          (((nativeCapCurves quarter).get side).point time).im⟩
        ⟨(((nativeCapDifferentials quarter).get side).tangent time).re,
          (((nativeCapDifferentials quarter).get side).tangent time).im⟩, 0⟩) := by
    intro side
    apply (negativeCapCorrection_admitted quarter side).congr
    intro time _ _
    rw [(nativeTwoChartArea_cap quarter).2.2]
    apply Canonical.ext <;> ring1
  let domains := fun (point : Canonical) (inside : Box.unit.Contains point) =>
    correction_domains quarter (caches.2.get quarter) (sourceExpressions.get quarter) (sourceForms.get quarter)
      ((capRegion quarter).1.val.eval ⟨point.re, point.im⟩)
      (cap_preimage_domain quarter ⟨point.re, point.im⟩ inside).2
  have oriented : negativeCorrectionArea =
      correctionAreaProgram.scale (⟨-(view.cells 1).orientation.sign, 0⟩ : Canonical) := by
    rw [(nativeTwoChartArea_cap quarter).2.2]
    exact negativeCorrectionArea_original
  let result := view.sourceOfSides view.sources 1 (nativeCapCurves quarter)
    (nativeCapDifferentials quarter) (nativeCap_geometry quarter) prepared original
    (nativeCapSide_defined quarter) images
    (fun side => (firsts.get side).1.val) (fun side => (firsts.get side).1.property)
    (fun side => (firsts.get side).2.val) (fun side => (firsts.get side).2.property)
    curves diffs (nativeCapImageCurves_original quarter images)
    (nativeCapImageDifferentials_original quarter images) change (nativeCap_admitted quarter)
    (Signed.PhysicalSources.capRows.get quarter) (negativeCapCorrectionPrograms quarter)
    (Signed.PhysicalSources.capSources.bank.get quarter).sides
    (Signed.PhysicalSources.capSources.bank.get quarter).sides_eq imageAdmission correctionAdmission
    (nativeTwoObservations quarter 1) (capTargetObservations quarter) correction.observations
    correctionFamily (capRegion quarter).2 (fun _ => rfl) region.composed_eq
    (fun point inside => (cap_preimage_domain quarter ⟨point.re, point.im⟩ inside).1)
    (fun point inside component => change.forms_defined_of_coordinates (domains point inside).1
      (domains point inside).2 component)
    change.derivatives change.derivatives_eq region.partials
    (region.partials_eq.1.trans (congrArg
      (fun value : VectorData (RationalFunction 2) 2 => (value.get 0).derivative 1) region.pulled_eq))
    (region.partials_eq.2.trans (congrArg
      (fun value : VectorData (RationalFunction 2) 2 => (value.get 1).derivative 0) region.pulled_eq))
    region.curl change.exterior region.curl_eq change.exterior_eq
    (fun point inside => (domains point inside).1) (fun point inside => (domains point inside).2)
    (cap_correction_integrates quarter) negativeCorrectionArea oriented correction.image.1
    negativeCorrectionArea.geometric rfl
  exact ⟨⟨cached, rfl⟩, ⟨correction, rfl⟩, result⟩

/-- The original physical programme rows retain triangle then cap order. -/
@[expose] public def nativeTwoImagePrograms (quarter : Quadrant) : VectorData (VectorData RefinementProgram 4) 2 :=
  .cons (Signed.PhysicalSources.triangleRows.get quarter) (.cons (Signed.PhysicalSources.capRows.get quarter) .nil)

/-- Each physical row keeps its original independently observed side whole. -/
public def nativeTwoImageOutputs (quarter : Quadrant) (cell : Fin 2) : CoherentNamed :=
  Fin.cases (Signed.PhysicalSources.triangleSources.bank.get quarter).sides
    (fun _ => (Signed.PhysicalSources.capSources.bank.get quarter).sides) cell

/-- The original physical observations retain their triangle and cap programme owners. -/
public def nativeTwoImageObservations (quarter : Quadrant) (cell : Fin 2) (side : Fin 4) :
    (((nativeTwoImagePrograms quarter).get cell).get side).Observation :=
  Fin.cases (triangleTargetObservations quarter side)
    (fun last => Fin.cases (capTargetObservations quarter side) (fun empty => Fin.elim0 empty) last) cell

/-- The saved physical face row supplies its original ordered eight-side whole. -/
public def nativeTwoImageWhole (quarter : Quadrant) : CoherentNamed :=
  (Signed.PhysicalSources.physical_face_rows.get (Cells.primaryFace quarter)).last

/-- The saved image whole is the original physical face row's target. -/
public theorem nativeTwoImageWhole_reference (quarter : Quadrant) :
    nativeTwoImageWhole quarter =
      (Signed.PhysicalSources.physical_face_rows.get (Cells.primaryFace quarter)).last := (rfl)

/-- The saved physical whole reads the same original triangle/cap observations in cell order. -/
public theorem nativeTwoImageWhole_original (quarter : Quadrant) :
    nativeTwoImageWhole quarter = Sum.sumList
      ((([0, 1] : List (Fin 2)).flatMap fun cell => [(cell, 0), (cell, 1), (cell, 2), (cell, 3)]).map
        (fun occurrence => (nativeTwoImageObservations quarter occurrence.1 occurrence.2).output)) := by
  let face := Cells.primaryFace quarter
  have heads (cell : Fin 2) (side : Fin 4) :
      Signed.PhysicalSources.sideHead ((face, cell), side) =
        (nativeTwoImageObservations quarter cell side).output := by
    rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
    · change (Signed.PhysicalSources.triangleHeadRows.get (Cells.quadrant face)).get side = _
      rw [Cells.quadrant_primary]
      exact (Signed.PhysicalSources.triangle_heads_original quarter side).trans
        (triangleTargetObservations quarter side).output_original.symm
    · change (Signed.PhysicalSources.capHeadRows.get (Cells.quadrant face)).get side = _
      rw [Cells.quadrant_primary]
      exact (Signed.PhysicalSources.cap_heads_original quarter side).trans
        (capTargetObservations quarter side).output_original.symm
  have saved := (Signed.PhysicalSources.physical_face_rows.get face).target_eq
  have savedWord := congrArg (fun word => Sum.sumList (word.map Signed.PhysicalSources.sideHead))
    (Signed.PhysicalSources.physicalSideRows_original face)
  have word : ([((face, (0 : Fin 2)), (0 : Fin 4)), ((face, 0), 1), ((face, 0), 2), ((face, 0), 3),
      ((face, 1), 0), ((face, 1), 1), ((face, 1), 2), ((face, 1), 3)].map
      Signed.PhysicalSources.sideHead) =
      ((([0, 1] : List (Fin 2)).flatMap fun cell => [(cell, 0), (cell, 1), (cell, 2), (cell, 3)]).map
        (fun occurrence => (nativeTwoImageObservations quarter occurrence.1 occurrence.2).output)) := by
    change ([((0 : Fin 2), (0 : Fin 4)), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]).map
        (fun occurrence => Signed.PhysicalSources.sideHead ((face, occurrence.1), occurrence.2)) = _
    apply Purelib.Data.List.Map.map_congr_left
    intro occurrence _
    exact heads occurrence.1 occurrence.2
  exact saved.trans (savedWord.trans (congrArg Sum.sumList word))

/-- The two native cell preparations keep their original dependent curve indices. -/
public abbrev NativeTwoPreparations (quarter : Quadrant) :=
  DependentVector (fun cell => DependentVector
    (fun side => Prepared (((nativeTwoCurves quarter).get cell).get side) 0 1))

/-- The two image rows remain indexed by their supplied original preparations. -/
public abbrev NativeTwoImages (quarter : Quadrant) (prepared : NativeTwoPreparations quarter) :=
  DependentVector (fun cell => DependentVector
    (fun side => ((prepared.get cell).get side).Composition ((nativeTwoChartArea quarter).cells cell).chart.map))

/-- The supplied two-cell preparations retain their original side differentials.

The row equalities identify the supplied preparations with the triangle and
cap preparations; no side preparation is rebuilt.
-/
public theorem nativeTwoPreparations_differential (quarter : Quadrant)
    (prepared : NativeTwoPreparations quarter)
    (triangle : prepared.get 0 = nativeTriangleSidePreparations quarter)
    (cap : prepared.get 1 = nativeCapSidePreparations quarter)
    (cell : Fin 2) (side : Fin 4) :
    ((prepared.get cell).get side).differential = ((nativeTwoDifferentials quarter).get cell).get side := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · rw [triangle]
    exact nativeTriangleSidePreparations_differential quarter side
  · rw [cap]
    exact nativeCapSidePreparations_differential quarter side

/-- The source and target first banks of each supplied two-cell image. -/
public abbrev NativeTwoImageFirsts (quarter : Quadrant) (prepared : NativeTwoPreparations quarter)
    (images : NativeTwoImages quarter prepared) :=
  DependentVector (fun cell => DependentVector (fun side =>
    (_source : {value : RationalMap.FirstDerivatives //
      RationalMap.FirstDerivatives.Equations ((images.get cell).get side).coordinates.val value}) ×
    {value : RationalMap.FirstDerivatives //
      RationalMap.FirstDerivatives.Equations ((images.get cell).get side).actual.1 value}))

/-- Assemble the original triangle and cap first banks without rebuilding either bank. -/
public def nativeTwoImageFirsts (quarter : Quadrant) (prepared : NativeTwoPreparations quarter)
    (images : NativeTwoImages quarter prepared)
    (triangle : NativeTriangleImageFirsts quarter (prepared.get 0) (images.get 0))
    (cap : NativeCapImageFirsts quarter (prepared.get 1) (images.get 1)) :
    NativeTwoImageFirsts quarter prepared images :=
  .cons triangle (.cons cap .nil)

/-- The first entry is the supplied triangle derivative bank. -/
public theorem nativeTwoImageFirsts_triangle (quarter : Quadrant) (prepared : NativeTwoPreparations quarter)
    (images : NativeTwoImages quarter prepared)
    (triangle : NativeTriangleImageFirsts quarter (prepared.get 0) (images.get 0))
    (cap : NativeCapImageFirsts quarter (prepared.get 1) (images.get 1)) :
    (nativeTwoImageFirsts quarter prepared images triangle cap).get 0 = triangle := (rfl)

/-- The second entry is the supplied cap derivative bank. -/
public theorem nativeTwoImageFirsts_cap (quarter : Quadrant) (prepared : NativeTwoPreparations quarter)
    (images : NativeTwoImages quarter prepared)
    (triangle : NativeTriangleImageFirsts quarter (prepared.get 0) (images.get 0))
    (cap : NativeCapImageFirsts quarter (prepared.get 1) (images.get 1)) :
    (nativeTwoImageFirsts quarter prepared images triangle cap).get 1 = cap := (rfl)

/-- Collect the supplied image target curves without preparing new compositions. -/
@[expose] public def nativeTwoImageCurves (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) : VectorData (VectorData RationalCurve 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun side => ((images.get cell).get side).target.curve

/-- Every collected image curve is the target of the same supplied composition. -/
public theorem nativeTwoImageCurves_original (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) :
    ((nativeTwoImageCurves quarter images).get cell).get side = ((images.get cell).get side).target.curve := by
  let row : Fin 2 → VectorData RationalCurve 4 := fun selected =>
    vectorOfFn fun slot => ((images.get selected).get slot).target.curve
  change ((vectorOfFn row).get cell).get side = _
  exact (congrArg (fun values : VectorData RationalCurve 4 => values.get side)
    (vectorOfFn_apply row cell)).trans
      (vectorOfFn_apply (fun slot : Fin 4 => ((images.get cell).get slot).target.curve) side)

/-- Collect the supplied image differentials over the same collected curve owners. -/
public def nativeTwoImageDifferentials (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) :
    Family.SourceComparison.Differentials (nativeTwoImageCurves quarter images) :=
  DependentVector.ofFn fun cell => DependentVector.ofFn fun side =>
    cast (congrArg RationalCurve.Differential (nativeTwoImageCurves_original quarter images cell side)).symm
      ((images.get cell).get side).differential

/-- Every collected differential is the one retained by its supplied composition. -/
public theorem nativeTwoImageDifferentials_original (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) :
    HEq (((nativeTwoImageDifferentials quarter images).get cell).get side)
      ((images.get cell).get side).differential := by
  let row := fun selected : Fin 2 => DependentVector.ofFn fun slot : Fin 4 =>
    cast (congrArg RationalCurve.Differential (nativeTwoImageCurves_original quarter images selected slot)).symm
      ((images.get selected).get slot).differential
  have first := congrArg (fun values => values.get side) (DependentVector.ofFn_get row cell)
  have second := DependentVector.ofFn_get (fun slot : Fin 4 =>
    cast (congrArg RationalCurve.Differential (nativeTwoImageCurves_original quarter images cell slot)).symm
      ((images.get cell).get slot).differential) side
  exact (heq_of_eq (first.trans second)).trans (cast_heq _ _)

/-- The original two-cell curves retain their whole-side quotient domains. -/
public theorem nativeTwoSide_defined (quarter : Quadrant) (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((nativeTwoCurves quarter).get cell).get side).denominatorAt time ≠ 0 := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · exact nativeTriangleSide_defined quarter side time lower upper
  · exact nativeCapSide_defined quarter side time lower upper

/-- Any preparation of the same original side reads a point in the actual chart domain. -/
public theorem nativeTwoSide_chartDefined (quarter : Quadrant) (cell : Fin 2) (side : Fin 4)
    (prepared : Prepared (((nativeTwoCurves quarter).get cell).get side) 0 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((nativeTwoChartArea quarter).cells cell).chart.map.Defined (prepared.chartPoint time) := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · exact nativeTriangleSide_chartDefined quarter side time lower upper
  · exact nativeCapSide_chartDefined quarter side time lower upper

/-- A supplied image composition has its true original denominator domain on its side. -/
public theorem nativeTwoImage_defined (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((nativeTwoImageCurves quarter images).get cell).get side).denominatorAt time ≠ 0 := by
  rw [nativeTwoImageCurves_original]
  exact ((images.get cell).get side).defined time (nativeTwoSide_defined quarter cell side time lower upper)
    (nativeTwoSide_chartDefined quarter cell side ((prepared.get cell).get side) time lower upper)

/-- A supplied image reads the actual chart at the same original native point. -/
public theorem nativeTwoImage_point (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((nativeTwoImageCurves quarter images).get cell).get side).point time =
      ⟨(((nativeTwoChartArea quarter).cells cell).chart.map.eval
          (((prepared.get cell).get side).chartPoint time)).x,
        (((nativeTwoChartArea quarter).cells cell).chart.map.eval
          (((prepared.get cell).get side).chartPoint time)).y⟩ := by
  let image := (images.get cell).get side
  have source := nativeTwoSide_defined quarter cell side time lower upper
  have chart := nativeTwoSide_chartDefined quarter cell side ((prepared.get cell).get side) time lower upper
  rw [nativeTwoImageCurves_original]
  exact (image.target.point time (image.result_defined time source chart)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
      (image.result_eval time source chart))

/-- The original paired seam remains opposite after the two supplied chart compositions.

Whole-side native positions and domains, not endpoint coincidence, give the
image positions. Finite polynomial extensionality derives the signed image tangent.
-/
public theorem nativeTwoImage_opposite (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) :
    Family.SourceComparison.Opposite nativeTwoCells (nativeTwoImageCurves quarter images)
      (nativeTwoImageDifferentials quarter images) ((0, 1), (1, 2)) := by
  apply Family.SourceComparison.opposite_of_reversed_positions
  · exact (native_inner_opposite quarter).1
  · intro time lower upper
    have first : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have last : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
    exact ⟨nativeTwoImage_defined quarter images 0 1 (1 - time) first last,
      nativeTwoImage_defined quarter images 1 2 time lower upper⟩
  · intro time lower upper
    have first : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have last : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
    rw [nativeTwoImage_point quarter images 1 2 time lower upper,
      nativeTwoImage_point quarter images 0 1 (1 - time) first last]
    have native := ((native_inner_opposite quarter).2 time lower upper).1
    have points : ((prepared.get 1).get 2).chartPoint time =
        ((prepared.get 0).get 1).chartPoint (1 - time) := by
      dsimp only [Prepared.chartPoint]
      exact Point.ext (congrArg Canonical.re native) (congrArg Canonical.im native)
    rw [(nativeTwoChartArea_cap quarter).1, (nativeTwoChartArea_triangle quarter).1, points]

/-- The distinct physical target curves retain triangle and cap side order. -/
@[expose] public def nativeTwoPhysicalCurves (quarter : Quadrant) : VectorData (VectorData RationalCurve 4) 2 :=
  .cons (Signed.SideSources.triangleCurves quarter) (.cons (Signed.SideSources.capCurves quarter) .nil)

/-- The physical target differentials retain their original curve owners. -/
@[expose] public def nativeTwoPhysicalDifferentials (quarter : Quadrant) :
    Family.SourceComparison.Differentials (nativeTwoPhysicalCurves quarter) :=
  .cons (Signed.SideSources.triangleDifferentials quarter) (.cons (Signed.SideSources.capDifferentials quarter) .nil)

/-- The original native sides follow their own region maps. -/
public theorem nativeTwo_geometry (quarter : Quadrant) (cell : Fin 2) (side : Fin 4) :
    Sources.TransportGeometry (boxes := fun _ : Fin 2 => Box.unit)
      (maps := fun index => ((nativeTwoRegions quarter).get index).1)
      (expressions := fun index => ((nativeTwoRegions quarter).get index).2)
      cell side (((nativeTwoDifferentials quarter).get cell).get side) := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · exact nativeTriangle_geometry quarter side
  · exact nativeCap_geometry quarter side

/-- Any preparation of an original native side reads the original mapped box point. -/
public theorem nativeTwoSide_region_point (quarter : Quadrant) (cell : Fin 2) (side : Fin 4)
    (prepared : Prepared (((nativeTwoCurves quarter).get cell).get side) 0 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    prepared.chartPoint time = ((nativeTwoRegions quarter).get cell).1.eval
      (Signed.SideSources.parameters.get side time) := by
  rcases nativeTwo_geometry quarter cell side time lower upper with
    ⟨point, _, _, onSide, _, reading, _⟩
  have parameter := Signed.SideSources.parameters_original side time
  have pointEq : point = Signed.SideSources.parameters.get side time := by
    have same := onSide.trans parameter.symm
    exact Point.ext (congrArg Canonical.re same) (congrArg Canonical.im same)
  dsimp only [Prepared.chartPoint]
  rw [reading, pointEq]

/-- Every physical target side keeps its original nonzero denominator. -/
public theorem nativeTwoPhysical_defined (quarter : Quadrant) (cell : Fin 2) (side : Fin 4) (time : Rational) :
    (((nativeTwoPhysicalCurves quarter).get cell).get side).denominatorAt time ≠ 0 := by
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · exact nativeTrianglePhysical_defined quarter side time
  · exact Signed.PhysicalSources.cap_source_defined quarter side time

/-- The retained image and physical side have the same original point on the whole unit interval. -/
public theorem nativeTwoImage_physical_point (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((nativeTwoImageCurves quarter images).get cell).get side).point time =
      (((nativeTwoPhysicalCurves quarter).get cell).get side).point time := by
  let point := Signed.SideSources.parameters.get side time
  have inside : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) :=
    Signed.SideSources.parameters_inside side time lower upper
  have chart : ((nativeTwoChartArea quarter).cells cell).chart.map = (caches.2.get quarter).map := by
    rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
    · exact (nativeTwoChartArea_triangle quarter).1
    · exact (nativeTwoChartArea_cap quarter).1
  have target : (((nativeTwoPhysicalCurves quarter).get cell).get side).point time =
      (⟨((nativeTwoTargets quarter cell).eval point).x, ((nativeTwoTargets quarter cell).eval point).y⟩ :
        Canonical) := by
    rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
    · exact Signed.SideSources.triangle_positions quarter side time
    · exact Signed.SideSources.cap_positions quarter side time
  have mapped := (nativeTwo_target_geometry quarter cell ⟨point.x, point.y⟩ inside).1.trans
    (nativeTwo_chart_data quarter cell ⟨point.x, point.y⟩ inside).image_eq
  have native := nativeTwoSide_region_point quarter cell side ((prepared.get cell).get side) time lower upper
  have pointEq : ((nativeTwoChartArea quarter).cells cell).chart.map.eval
        (((prepared.get cell).get side).chartPoint time) =
      (nativeTwoTargets quarter cell).eval point := by
    rw [native, chart]
    exact mapped.symm
  exact (nativeTwoImage_point quarter images cell side time lower upper).trans
    ((congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) pointEq).trans target.symm)

/-- The retained image and physical differentials have the same signed whole-side tangent. -/
public theorem nativeTwoImage_physical_tangent (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((nativeTwoImageDifferentials quarter images).get cell).get side).tangent time =
      (((nativeTwoPhysicalDifferentials quarter).get cell).get side).tangent time := by
  apply RationalCurve.Differential.tangent_eq_of_interval
    (((nativeTwoPhysicalDifferentials quarter).get cell).get side)
    (((nativeTwoImageDifferentials quarter images).get cell).get side) 0 1 (by decide)
  · intro sample sampleLower sampleUpper
    exact ⟨nativeTwoPhysical_defined quarter cell side sample,
      nativeTwoImage_defined quarter images cell side sample sampleLower sampleUpper,
      nativeTwoImage_physical_point quarter images cell side sample sampleLower sampleUpper⟩
  · exact nativeTwoPhysical_defined quarter cell side time
  · exact nativeTwoImage_defined quarter images cell side time lower upper

/-- The original physical programmes admit one common form on the supplied chart images. -/
public theorem nativeTwoImage_common_admitted (quarter : Quadrant) {prepared : NativeTwoPreparations quarter}
    (images : NativeTwoImages quarter prepared) (cell : Fin 2) (side : Fin 4) :
    (((nativeTwoImagePrograms quarter).get cell).get side).Admits
      (RationalForm.coefficient scaled.forms (((nativeTwoImageCurves quarter images).get cell).get side)
        (((nativeTwoImageDifferentials quarter images).get cell).get side)) := by
  have physical : (((nativeTwoImagePrograms quarter).get cell).get side).Admits
      (RationalForm.coefficient scaled.forms (((nativeTwoPhysicalCurves quarter).get cell).get side)
        (((nativeTwoPhysicalDifferentials quarter).get cell).get side)) := by
    rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
    · exact Signed.PhysicalSources.triangle_admitted quarter side
    · exact Signed.PhysicalSources.cap_admitted quarter side
  apply physical.congr
  intro time lower upper
  exact RationalForm.coefficient_eq_of_point_tangent_eq _
    (((nativeTwoPhysicalDifferentials quarter).get cell).get side)
    (((nativeTwoImageDifferentials quarter images).get cell).get side) time time
    (nativeTwoImage_physical_point quarter images cell side time lower upper).symm
    (nativeTwoImage_physical_tangent quarter images cell side time lower upper).symm

/-- The original physical observation heads retain their two-cell occurrence indices. -/
@[expose] public def nativeTwoImageHeads (quarter : Quadrant) : VectorData (VectorData CoherentNamed 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun side => (nativeTwoImageObservations quarter cell side).output

/-- Each physical observation head reads its original side programme output. -/
public theorem nativeTwoImageHeads_original (quarter : Quadrant) (cell : Fin 2) (side : Fin 4) :
    ((nativeTwoImageHeads quarter).get cell).get side =
      (((nativeTwoImagePrograms quarter).get cell).get side).output := by
  change (vectorOfFn (fun selected => vectorOfFn fun slot =>
    (nativeTwoImageObservations quarter selected slot).output) cell) side = _
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  exact (nativeTwoImageObservations quarter cell side).output_original

/-- The original outer occurrence word folds the same saved physical observation heads. -/
public def nativeTwoImageOuter (quarter : Quadrant) : CoherentNamed :=
  Sum.sumList (nativeOuter.map fun occurrence => (nativeTwoImageObservations quarter occurrence.1 occurrence.2).output)

/-- The saved outer-head fold has the original outer programme word. -/
public theorem nativeTwoImageOuter_original (quarter : Quadrant) :
    nativeTwoImageOuter quarter = RefinementProgram.outputSum
      (nativeOuter.map (Family.SourceComparison.occurrenceProgram (nativeTwoImagePrograms quarter))) :=
  RefinementProgram.OutputSumComparison.headWord_original
    (Family.SourceComparison.occurrenceProgram (nativeTwoImagePrograms quarter))
    (fun occurrence => (nativeTwoImageObservations quarter occurrence.1 occurrence.2).output)
    (fun occurrence => (nativeTwoImageObservations quarter occurrence.1 occurrence.2).output_original) nativeOuter

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
