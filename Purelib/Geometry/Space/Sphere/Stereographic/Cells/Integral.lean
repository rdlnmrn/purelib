module

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Data.List.Append

import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.RationalForm

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Boundary
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Logarithm
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Tactic.Ring

/-!
# Original sphere cell sources and exact circle-period sewing

The original map, derivative, boundary-family and source-program banks remain
retained throughout finite triangle/cap sewing. Actual nonlinear circle
comparison identifies one full source period per hemisphere and two on the
eight original curved chart faces. These source identities remain separate
from the whole-region density interpretation and independent Euler count.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Logarithm

/-- Retain the original twelve boundary curves before their preparations and cap maps. -/
def boundaries := Boundaries.ofQuadrants

/-- Retain the original four prepared arcs and their genuine derivative owners. -/
def preparations := Boundaries.Preparations.ofDifferentials (Boundaries.Differentials.ofCurves boundaries)

/-- Retain the actual cap maps on those same original prepared arc occurrences. -/
def capMaps := Cap.Map.ofPreparations preparations

/-- Each original cap map reads its supplied preparation without rebuilding it. -/
theorem capMaps_get (index : Quadrant) :
    capMaps.get index = Cap.Map.ofPrepared (preparations.get index) :=
  Cap.Map.ofPreparations_get preparations index

/-- Retain each original cap derivative bank on its same original map occurrence. -/
def capExpressions : DependentVector (fun index : Quadrant => RationalMap.Expressions (capMaps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (capMaps.get index))

/-- Store the actual four original triangle maps before their derivative banks and model caches. -/
def triangleMaps := Triangle.Radial.Map.ofQuadrants

/-- Each original map occurrence keeps its actual same quadrant construction. -/
theorem triangleMaps_get (index : Quadrant) :
    triangleMaps.get index = Triangle.Radial.Map.ofQuadrant index := Triangle.Radial.Map.ofQuadrants_get index

/-- Retain each original first/second/Jacobian bank on its same original map occurrence. -/
def triangleExpressions : DependentVector (fun index : Quadrant => RationalMap.Expressions (triangleMaps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (triangleMaps.get index))

/-- Adopt the genuine original four-side cache of the same pulled triangle coefficient bank. -/
def triangleBoundary (index : Quadrant) (stage : Nat) :=
  Triangle.Integral.boundary (triangleExpressions.get index) stage

/-- Retain the cap's own original four-side cache independently of the triangle construction. -/
@[expose] def capBoundary (stage : Nat) := Cap.Integral.boundary stage

/-- Materialize the original triangle initial boundary bank before any stage-producing closure. -/
def initialTriangles := DependentVector.ofFn (fun index : Quadrant => triangleBoundary index 0)

/-- Each supplied original triangle family reads its original stored initial boundary at zero. -/
def triangleFamilies : DependentVector (fun index : Quadrant =>
    Triangle.Integral.ModelFamily (triangleExpressions.get index)) :=
  DependentVector.ofFn (fun index =>
    fun
      | 0 => initialTriangles.get index
      | stage + 1 => triangleBoundary index (stage + 1))

/-- Capture the supplied original cap initial boundary before its shared stage-producing closure. -/
def capFamily : Cap.Integral.ModelFamily :=
  let initial := capBoundary 0
  fun
    | 0 => initial
    | stage + 1 => capBoundary (stage + 1)

/-- Each actual triangle program consumes its supplied original family and original map/derivative evidence. -/
def trianglePrograms := vectorOfFn (fun index : Quadrant =>
  Triangle.Integral.programOfFamily (triangleMaps_get index) (triangleExpressions.get index)
    (triangleFamilies.get index))

/-- Each actual cap program consumes the supplied original family and same retained map/derivative evidence. -/
def capPrograms := vectorOfFn (fun index : Quadrant =>
  Cap.Integral.programOfFamily (preparations.get index) (capMaps_get index)
    (capExpressions.get index) capFamily)

/-- The retained triangle program reads its actual same family-adoption constructor. -/
theorem trianglePrograms_get (index : Quadrant) : trianglePrograms.get index =
    Triangle.Integral.programOfFamily (triangleMaps_get index) (triangleExpressions.get index)
      (triangleFamilies.get index) := by
  dsimp only [trianglePrograms]
  rewrite [vectorOfFn_apply]
  rfl

/-- The retained cap program reads its actual same family-adoption constructor. -/
theorem capPrograms_get (index : Quadrant) : capPrograms.get index =
    Cap.Integral.programOfFamily (preparations.get index) (capMaps_get index)
      (capExpressions.get index) capFamily := by
  dsimp only [capPrograms]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual retained triangle program integrates the genuine density through its original map and derivative bank. -/
theorem triangle_integrates (index : Quadrant) : PolynomialBoundary.Family.Integrates (triangleFamilies.get index)
    (fun point => density.eval (Point.environment ((triangleMaps.get index).eval ⟨point.re, point.im⟩)) *
      (triangleExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 (trianglePrograms.get index) :=
  Triangle.Integral.integrates (triangleMaps_get index) (triangleExpressions.get index)
    (triangleFamilies.get index) (trianglePrograms.get index) (trianglePrograms_get index)

/-- The actual retained cap program integrates the genuine density through its same supplied map and derivative bank. -/
theorem cap_integrates (index : Quadrant) : PolynomialBoundary.Family.Integrates capFamily
    (fun point => density.eval (Point.environment ((capMaps.get index).eval ⟨point.re, point.im⟩)) *
      (capExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 (capPrograms.get index) :=
  Cap.Integral.integrates (preparations.get index) (capMaps_get index) (capExpressions.get index)
    capFamily (capPrograms.get index) (capPrograms_get index)

/-- Supplied original chart/face/inverse caches recover their ambient point through these same retained program maps.

The original coverage supplies the selected triangle or cap inverse and
its bounded coordinate. This law consumes that same original certificate
and the actual map banks already retained by both density programs.
-/
theorem cover_map_position {ambient} (covered : Cells.Dissection.Cover boundaries ambient) :
    Cells.position covered.2.face
      (Dissection.Parameters.mapPoint covered.2.2 (triangleMaps.get (Cells.quadrant covered.2.face))
        (capMaps.get (Cells.quadrant covered.2.face))) = ambient :=
  covered.2.map_position (preparations.get (Cells.quadrant covered.2.face))
    (triangleMaps_get (Cells.quadrant covered.2.face)) (capMaps_get (Cells.quadrant covered.2.face))

/-- The actual two programs' samples sew to the original outer source of the supplied cache family. -/
theorem program_samples_sew (index : Quadrant) (stage : Nat) :
    (trianglePrograms.get index).approximation.sample stage + (capPrograms.get index).approximation.sample stage =
      (capFamily stage).rightSource.integralSample := by
  rewrite [trianglePrograms_get, capPrograms_get]
  exact Dissection.Boundary.programOfFamily_samples_eq_outer (preparations.get index)
    (triangleMaps_get index) (capMaps_get index) (triangleExpressions.get index) (capExpressions.get index)
    (triangleFamilies.get index) capFamily stage

/-- The eight actual source programs on the four sectors read four copies of their retained outer-quarter sample. -/
theorem four_sector_samples (stage : Nat) :
    ((trianglePrograms.get 0).approximation.sample stage + (capPrograms.get 0).approximation.sample stage) +
      ((trianglePrograms.get 1).approximation.sample stage + (capPrograms.get 1).approximation.sample stage) +
      ((trianglePrograms.get 2).approximation.sample stage + (capPrograms.get 2).approximation.sample stage) +
      ((trianglePrograms.get 3).approximation.sample stage + (capPrograms.get 3).approximation.sample stage) =
        (4 : Canonical) * (capFamily stage).rightSource.integralSample := by
  rewrite [program_samples_sew 0 stage, program_samples_sew 1 stage,
    program_samples_sew 2 stage, program_samples_sew 3 stage]
  ring1

/-- The paired geometric source reads the same original two cached program stages. -/
def pairedSources (index : Quadrant) : GeometricApproximation :=
  (trianglePrograms.get index).geometric.add (capPrograms.get index).geometric

/-- Every actual pair has the same retained cap-family outer source at the original stage. -/
theorem pairedSources_sample (index : Quadrant) (stage : Nat) :
    (pairedSources index).sample stage = (capFamily stage).rightSource.integralSample :=
  program_samples_sew index stage

/-- Actual stateful addition of the two original outputs realizes their same retained outer sample stream. -/
def paired_output (index : Quadrant) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add (trianglePrograms.get index).output (capPrograms.get index).output).name
      (CoherentNamed.ofApproximation (pairedSources index).toApproximation).name :=
  Purelib.Integration.CertifiedProgram.Program.add_output_equivalent_geometric _ _

/-- The original sector source adapter consumes the actual supplied program caches and target stream. -/
def paired_output_from_sources (index : Quadrant) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add (trianglePrograms.get index).output (capPrograms.get index).output).name
      (CoherentNamed.ofApproximation (pairedSources index).toApproximation).name :=
  Dissection.Boundary.programOfFamily_output_equivalent (preparations.get index)
    (triangleMaps_get index) (capMaps_get index) (triangleExpressions.get index) (capExpressions.get index)
    (triangleFamilies.get index) capFamily (trianglePrograms.get index) (capPrograms.get index)
    (trianglePrograms_get index) (capPrograms_get index) (pairedSources index) (pairedSources_sample index)

/-- Retain the geometric sum of all eight original programs through their four original sector pairs. -/
def hemisphereSource : GeometricApproximation := GeometricApproximation.sum pairedSources

/-- The whole four-sector source samples four copies of its same retained original outer-quarter source. -/
theorem hemisphereSource_sample (stage : Nat) :
    hemisphereSource.sample stage = (4 : Canonical) * (capFamily stage).rightSource.integralSample := by
  change (pairedSources 0).sample stage + ((pairedSources 1).sample stage +
    ((pairedSources 2).sample stage + ((pairedSources 3).sample stage + 0))) = _
  rewrite [pairedSources_sample 0 stage, pairedSources_sample 1 stage,
    pairedSources_sample 2 stage, pairedSources_sample 3 stage]
  ring1

/-- The actual eight-output hemisphere sum realizes the same retained four-sector source samples.

The sum keeps every actual triangle and cap output. This source assembly
does not assign a period or curvature value to the hemisphere.
-/
def hemisphere_output : Equivalence.NamedEquivalent
    (PeriodMatrix.sumNamed fun index : Quadrant =>
      CoherentNamed.add (trianglePrograms.get index).output (capPrograms.get index).output).name
    (CoherentNamed.ofApproximation hemisphereSource.toApproximation).name :=
  PeriodMatrix.sumNamed_equivalent_geometricSum _ pairedSources paired_output_from_sources

/-- Retain the original unit anchor independently of the sphere density program banks. -/
def seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (1 : Canonical)) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- Retain one original three-program quarter for its independently constructed logarithm sources. -/
def quarter := Circle.Logarithm.quarter 1 (by decide) seed

/-- Retain the original complete twelve-program loop and its continued anchored terminal branch once. -/
def circleSource := Circle.Logarithm.unitLoop seed

/-- The same retained circle source has its original unit-loop construction. -/
theorem circleSource_eq : circleSource = Circle.Logarithm.unitLoop seed := by
  exact Eq.trans (show circleSource = Circle.Logarithm.unitLoop seed from rfl) (Eq.refl _)

/-- Adopt the stored first arc differential at its same actual canonical unit-circle index. -/
def differential : RationalCurve.Differential (Circle.circle 1) :=
  (show boundaries.curve 0 1 = Circle.circle 1 from boundaries.arc_curve 0) ▸
    (preparations.get 0).differential

/-- Materialize actual real-scaled original quarter programs before reading their model samples. -/
def realQuarterPrograms := quarter.2.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))

/-- Materialize the actual real-scaled original full-loop programs before any source comparison. -/
def realPeriodPrograms := circleSource.2.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))

/-- The stored real-period bank scales the same original loop program occurrences. -/
theorem realPeriodPrograms_eq :
    realPeriodPrograms = circleSource.2.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical)) := by
  exact Eq.trans (show realPeriodPrograms =
    circleSource.2.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical)) from rfl) (Eq.refl _)

/-- Read the actual equal-index samples of the three retained real-scaled original quarter programs. -/
def quarterSource := RefinementProgram.geometricSum realQuarterPrograms

/-- Read the actual equal-index samples of the twelve retained real-scaled original loop programs. -/
def periodSource := RefinementProgram.geometricSum realPeriodPrograms

/-- The retained period stream is the exact geometric fold of its original ordered source programs. -/
theorem periodSource_eq : periodSource = RefinementProgram.geometricSum realPeriodPrograms := by
  exact Eq.trans (show periodSource = RefinementProgram.geometricSum realPeriodPrograms from rfl) (Eq.refl _)

/-- The same retained period view reads the original ordered scaled-loop model samples. -/
theorem periodSource_samples_original (stage : Nat) :
    periodSource.sample stage = circleSource.2.programs.foldr (fun program total =>
      ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0 :=
  RefinementProgram.geometricSum_map_sample _ _ stage

/-- The retained quarter view reads those same original scaled program occurrences in order. -/
theorem quarterSource_samples (stage : Nat) :
    quarterSource.sample stage = quarter.2.programs.foldr (fun program total =>
      ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0 :=
  RefinementProgram.geometricSum_map_sample _ _ stage

/-- The actual nonlinear restoring comparison identifies every sewn sector pair with the retained original quarter. -/
def pair_quarter_equivalent (index : Quadrant) : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed (pairedSources index)).name (PeriodMatrix.geometricNamed quarterSource).name :=
  Cap.Boundary.quarter_geometric_equivalent capFamily 1 (by decide) seed quarter.2.programs rfl differential
    (pairedSources index) quarterSource (pairedSources_sample index) quarterSource_samples

/-- Genuine original source readbacks give four copies of the same actual quarter in the complete loop.

This uses each original program's finite Horner integral identity. No
winding, Euler value or requested integral equality determines the samples.
-/
theorem periodSource_samples (stage : Nat) :
    periodSource.sample stage = (4 : Canonical) * quarterSource.sample stage := by
  change (RefinementProgram.geometricSum
    (circleSource.2.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))).sample stage =
      (4 : Canonical) * (RefinementProgram.geometricSum
        (quarter.2.programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical)))).sample stage
  rewrite [RefinementProgram.geometricSum_scaled_sample, RefinementProgram.geometricSum_scaled_sample]
  have loopReading := Circle.Logarithm.unitLoop_samples seed stage
  change circleSource.2.programs.map (fun program => (program.model stage).integralSample) = _ at loopReading
  have quarterReading := Circle.Logarithm.quarter_samples 1 (by decide) seed stage
  change quarter.2.programs.map (fun program => (program.model stage).integralSample) = _ at quarterReading
  rewrite [loopReading, quarterReading]
  simp only [-eq_self, -iff_self, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
  ring1

/-- The geometric sum of four original quarter streams has the actual same samples as the full retained source loop. -/
def quarters_period_equivalent : Equivalence.NamedEquivalent
    (PeriodMatrix.sumNamed fun _ : Quadrant => PeriodMatrix.geometricNamed quarterSource).name
    (PeriodMatrix.geometricNamed periodSource).name := by
  have sum := PeriodMatrix.sumNamed_equivalent_geometricSum
    (fun _ : Quadrant => PeriodMatrix.geometricNamed quarterSource) (fun _ => quarterSource)
    (fun _ => Equivalence.NamedEquivalent.refl _)
  apply sum.trans
  exact Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change quarterSource.sample stage + (quarterSource.sample stage +
        (quarterSource.sample stage + (quarterSource.sample stage + 0))) = periodSource.sample stage
      rewrite [periodSource_samples]
      ring1))

/-- The actual eight-program hemisphere output agrees with the original twelve-program real circle source period.

Genuine triangle/cap source cancellation and the proved nonlinear circle
comparison identify each sector. The target is the actual output sum of
the retained original loop's scaled programs, not an assigned period value.
-/
def hemisphere_period : Equivalence.NamedEquivalent
    (PeriodMatrix.sumNamed fun index : Quadrant =>
      CoherentNamed.add (trianglePrograms.get index).output (capPrograms.get index).output).name
    (RefinementProgram.outputSum realPeriodPrograms).name :=
  hemisphere_output.trans
    ((PeriodMatrix.sumNamed_equivalent_geometricSum
      (fun index : Quadrant => PeriodMatrix.geometricNamed (pairedSources index)) pairedSources
      (fun _ => Equivalence.NamedEquivalent.refl _)).symm.trans
      ((PeriodMatrix.sumNamed_respects _ _ pair_quarter_equivalent).trans
        (quarters_period_equivalent.trans
          (RefinementProgram.outputSum_equivalent_geometricSum realPeriodPrograms).symm)))

/-- Read both original chart hemispheres at the same eight original curved-face occurrences. -/
def sphereSource : GeometricApproximation :=
  GeometricApproximation.sum (fun face : Fin 8 => pairedSources (Cells.quadrant face))

/-- Each of the eight original face occurrences reads its own same supplied quadrant source pair. -/
def sphere_output : Equivalence.NamedEquivalent
    (PeriodMatrix.sumNamed fun face : Fin 8 => CoherentNamed.add
      (trianglePrograms.get (Cells.quadrant face)).output (capPrograms.get (Cells.quadrant face)).output).name
    (PeriodMatrix.geometricNamed sphereSource).name :=
  PeriodMatrix.sumNamed_equivalent_geometricSum _ _ (fun face => paired_output_from_sources (Cells.quadrant face))

/-- The actual sixteen-program face sum reads eight retained outer-quarter samples at every original stage. -/
theorem sphereSource_sample (stage : Nat) :
    sphereSource.sample stage = (8 : Canonical) * (capFamily stage).rightSource.integralSample := by
  change (pairedSources (Cells.quadrant 0)).sample stage + ((pairedSources (Cells.quadrant 1)).sample stage +
    ((pairedSources (Cells.quadrant 2)).sample stage + ((pairedSources (Cells.quadrant 3)).sample stage +
      ((pairedSources (Cells.quadrant 4)).sample stage + ((pairedSources (Cells.quadrant 5)).sample stage +
        ((pairedSources (Cells.quadrant 6)).sample stage +
          ((pairedSources (Cells.quadrant 7)).sample stage + 0))))))) = _
  rewrite [pairedSources_sample (Cells.quadrant 0) stage, pairedSources_sample (Cells.quadrant 1) stage,
    pairedSources_sample (Cells.quadrant 2) stage, pairedSources_sample (Cells.quadrant 3) stage,
    pairedSources_sample (Cells.quadrant 4) stage, pairedSources_sample (Cells.quadrant 5) stage,
    pairedSources_sample (Cells.quadrant 6) stage, pairedSources_sample (Cells.quadrant 7) stage]
  ring1

/-- The eight original curved-face sources agree with two actual retained hemisphere source streams. -/
def sphere_hemispheres : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed sphereSource).name
    (PeriodMatrix.geometricNamed (hemisphereSource.add hemisphereSource)).name :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change sphereSource.sample stage = hemisphereSource.sample stage + hemisphereSource.sample stage
      rewrite [sphereSource_sample, hemisphereSource_sample]
      ring1))

/-- The actual sixteen source programs on the original eight chart faces give two original circle source periods.

Both hemispheres use their original face occurrences and the same retained
map families. Finite coefficient sewing and genuine nonlinear source
comparison prove this equality; neither Euler nor a prescribed curvature
integral defines any output. Whole-region density interpretation is separate.
-/
def sphere_two_periods : Equivalence.NamedEquivalent
    (PeriodMatrix.sumNamed fun face : Fin 8 => CoherentNamed.add
      (trianglePrograms.get (Cells.quadrant face)).output (capPrograms.get (Cells.quadrant face)).output).name
    (CoherentNamed.add (RefinementProgram.outputSum realPeriodPrograms)
      (RefinementProgram.outputSum realPeriodPrograms)).name := by
  let hemisphere := PeriodMatrix.sumNamed fun index : Quadrant =>
    CoherentNamed.add (trianglePrograms.get index).output (capPrograms.get index).output
  have double := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    hemisphere hemisphere hemisphereSource hemisphereSource hemisphere_output hemisphere_output
  exact sphere_output.trans (sphere_hemispheres.trans (double.symm.trans
    (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _ hemisphere_period hemisphere_period)))

section

open Purelib.Geometry

variable {partials : Field.Expressions Stereographic.metric}
    {connection : Connection.Expressions Stereographic.metric partials}
    {curvature : Curvature.Expressions connection}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
    (values : ∀ point : Point Rational, Curvature.Values connection point (metric_admitted point))

include values

/-- The original retained triangle source integrates its actual sphere curvature coefficient on the same forward map.

The supplied metric-to-curvature cache at each genuine image proves the
sphere coefficient reading. The original area program, family, sample,
residual scale and every selected request remain unchanged. No source
metric inverse is required at the collapsed radial boundary.
-/
theorem triangle_curvature_integrates (index : Quadrant) :
    PolynomialBoundary.Family.Integrates (triangleFamilies.get index)
      (fun point => scaled.curvatureCoefficient.eval
        (Point.environment ((triangleMaps.get index).eval ⟨point.re, point.im⟩)) *
          (triangleExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩))
      64 (trianglePrograms.get index) :=
  Triangle.Integral.curvature_integrates scaled values (triangleMaps_get index)
    (triangleExpressions.get index) (triangleFamilies.get index)
    (trianglePrograms.get index) (trianglePrograms_get index)

/-- The original retained cap source integrates its genuine sphere curvature on the same curved-region map.

The original family and program keep their actual caches, doubled-depth
models and request payments. Only the integrand meaning is derived from
the supplied original curvature chain; the forward signed Jacobian remains
literal, including collapsed parameter edges.
-/
theorem cap_curvature_integrates (index : Quadrant) :
    PolynomialBoundary.Family.Integrates capFamily
      (fun point => scaled.curvatureCoefficient.eval
        (Point.environment ((capMaps.get index).eval ⟨point.re, point.im⟩)) *
          (capExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩))
      64 (capPrograms.get index) :=
  Cap.Integral.curvature_integrates scaled values (preparations.get index) (capMaps_get index)
    (capExpressions.get index) capFamily (capPrograms.get index) (capPrograms_get index)

/-- The exact cap scale coefficient is the negative physical sphere connection on its same supplied map variation.

The same original cap preparation and derivative bank identify the actual
forward tangent. Genuine sphere connection data at that image supplies the
form reading; no inverse Jacobian or source-metric admission is used.
-/
theorem cap_scale_connection (index : Quadrant) (point : Point Rational) :
    (Primitive.Pullback.coefficients (capExpressions.get index) 0).eval (Point.environment point) =
      -Plane.RationalForm.value scaled.forms ((capMaps.get index).eval point)
        (Cap.Differential.scalePartial (preparations.get index) point.y) := by
  rewrite [scaled_primitive_value scaled (values ((capMaps.get index).eval point)).differential]
  have original := Cap.Pullback.scale_eval (preparations.get index) (capMaps_get index)
    (capExpressions.get index) point
  have image := (congrArg (fun actual : RationalMap => actual.eval point) (capMaps_get index)).trans
    (Cap.Map.eval (preparations.get index) point)
  rewrite [image]
  exact original.trans (by ring1)

/-- The exact cap time coefficient is the negative physical sphere connection on the original scaled arc tangent.

Its same retained time partial vanishes on the collapsed scale-zero edge.
The forward coefficient equality remains valid there without promoting the
degenerate pullback to an admitted source metric.
-/
theorem cap_time_connection (index : Quadrant) (point : Point Rational) :
    (Primitive.Pullback.coefficients (capExpressions.get index) 1).eval (Point.environment point) =
      -Plane.RationalForm.value scaled.forms ((capMaps.get index).eval point)
        (Cap.Differential.timePartial (preparations.get index) point.x point.y) := by
  rewrite [scaled_primitive_value scaled (values ((capMaps.get index).eval point)).differential]
  have original := Cap.Pullback.time_eval (preparations.get index) (capMaps_get index)
    (capExpressions.get index) point
  have image := (congrArg (fun actual : RationalMap => actual.eval point) (capMaps_get index)).trans
    (Cap.Map.eval (preparations.get index) point)
  rewrite [image]
  exact original.trans (by ring1)

end


namespace Surface

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- Read the original four quadrant rows in their chronological order. -/
@[expose] def hemisphereCells {Cell : Type} (rows : VectorData (List Cell) 4) : List Cell :=
  ([0, 1, 2, 3] : List Quadrant).flatMap fun quarter => rows quarter

/-- Read both original chart hemispheres with the same retained quadrant-row owners. -/
@[expose] def cells {Cell : Type} (rows : VectorData (List Cell) 4) : List Cell :=
  hemisphereCells rows ++ hemisphereCells rows

/-- The doubled quadrant traversal is precisely the original eight-face order. -/
theorem cells_faces {Cell : Type} (rows : VectorData (List Cell) 4) :
    cells rows = ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).flatMap
      (fun face => rows (Cells.quadrant face)) := by
  change (rows 0 ++ (rows 1 ++ (rows 2 ++ (rows 3 ++ [])))) ++
    (rows 0 ++ (rows 1 ++ (rows 2 ++ (rows 3 ++ [])))) =
    rows 0 ++ (rows 1 ++ (rows 2 ++ (rows 3 ++
      (rows 0 ++ (rows 1 ++ (rows 2 ++ (rows 3 ++ [])))))))
  rewrite [Append.append_assoc, Append.append_assoc, Append.append_assoc, Append.append_assoc]
  rfl

/-- The mixed original programme words retain both complete output folds and their actual comparison.

The curvature sources remain certified cached programmes. The circle
sources remain their independent refinement programmes. Their common
productive-head carrier permits comparison without replacing either
programme owner or constructing an inverse programme adapter.
-/
abbrev ProgramComparison (source : List CachedProgram) (target : List RefinementProgram) :=
  Sum.OutputComparison (source.map fun program => program.output) (target.map fun program => program.output)

/-- Exact saved-head equations identify an ordered original programme output word. -/
private theorem headWord_original {Cell Program : Type} (program : Cell → Program)
    (output : Program → CoherentNamed) (heads : Cell → CoherentNamed)
    (original : ∀ cell, heads cell = output (program cell)) :
    ∀ word : List Cell,
      Sum.sumList (word.map heads) = Sum.sumList ((word.map program).map output)
  | [] => rfl
  | cell :: remaining => congrArg₂ CoherentNamed.add (original cell)
      (headWord_original program output heads original remaining)

section

variable {SourceCell TargetCell : Type}
variable (source : VectorData (List SourceCell) 4) (target : VectorData (List TargetCell) 4)
variable (sourceProgram : SourceCell → CachedProgram) (targetProgram : TargetCell → RefinementProgram)
variable (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
variable (sourceOriginal : ∀ cell, sourceHeads cell = (sourceProgram cell).output)
variable (targetOriginal : ∀ cell, targetHeads cell = (targetProgram cell).output)
variable (rows : DependentVector (fun quarter : Quadrant =>
    Sum.OutputComparison ((source quarter).map sourceHeads) ((target quarter).map targetHeads)))
variable (hemisphere circle first last : CoherentNamed)
variable (hemisphereOriginal : hemisphere = Sum.sumList ((hemisphereCells source).map sourceHeads))
variable (circleOriginal : circle = Sum.sumList ((hemisphereCells target).map targetHeads))
variable (firstOriginal : first = Sum.sumList ((cells source).map sourceHeads))
variable (lastOriginal : last = Sum.sumList ((cells target).map targetHeads))

/-- Assemble the two genuine chart hemispheres from saved row comparisons and both supplied whole folds.

The first level adopts the original complete circle whole. The second
level retains that completed hemisphere comparison twice and adopts the
supplied surface and doubled-circle wholes. Every source and target head
is read from its supplied bank. Only missing proper tails are materialized;
no programme, geometric model, preparation or observation is replayed.
-/
def ofRows : ProgramComparison ((cells source).map sourceProgram) ((cells target).map targetProgram) :=
  let half := Sum.flatMap_ofObservations source target sourceHeads targetHeads rows
    [0, 1, 2, 3] hemisphere circle hemisphereOriginal circleOriginal
  let sourceCells := hemisphereCells source
  let targetCells := hemisphereCells target
  let sourceHalves : VectorData (List SourceCell) 2 := .cons sourceCells (.cons sourceCells .nil)
  let targetHalves : VectorData (List TargetCell) 2 := .cons targetCells (.cons targetCells .nil)
  let halves : DependentVector (fun index : Fin 2 => Sum.OutputComparison
      ((sourceHalves index).map sourceHeads) ((targetHalves index).map targetHeads)) :=
    .cons half (.cons half .nil)
  have firstFold : first = Sum.sumList
      ((([0, 1] : List (Fin 2)).flatMap fun index => sourceHalves index).map sourceHeads) := by
    change first = Sum.sumList ((sourceCells ++ (sourceCells ++ [])).map sourceHeads)
    rewrite [Append.append_nil]
    exact firstOriginal
  have lastFold : last = Sum.sumList
      ((([0, 1] : List (Fin 2)).flatMap fun index => targetHalves index).map targetHeads) := by
    change last = Sum.sumList ((targetCells ++ (targetCells ++ [])).map targetHeads)
    rewrite [Append.append_nil]
    exact lastOriginal
  let kept := Sum.flatMap_ofObservations sourceHalves targetHalves sourceHeads targetHeads halves
    [0, 1] first last firstFold lastFold
  have firstHead : kept.1 = first := (Sum.flatMap_ofObservations_original sourceHalves targetHalves
    sourceHeads targetHeads halves [0, 1] first last firstFold lastFold).1
  have lastHead : kept.2.1 = last := (Sum.flatMap_ofObservations_original sourceHalves targetHalves
    sourceHeads targetHeads halves [0, 1] first last firstFold lastFold).2
  ⟨kept.1, kept.2.1, ⟨kept.2.2.val,
    firstHead.trans (firstOriginal.trans (headWord_original sourceProgram (fun program => program.output)
      sourceHeads sourceOriginal (cells source))),
    lastHead.trans (lastOriginal.trans (headWord_original targetProgram (fun program => program.output)
      targetHeads targetOriginal (cells target)))⟩⟩

/-- The mixed source assembly retains both supplied complete surface whole heads literally. -/
theorem ofRows_original :
    (ofRows source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal
      rows hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal).1 = first ∧
    (ofRows source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal
      rows hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal).2.1 = last := by
  exact Sum.flatMap_ofObservations_original _ _ _ _ _ _ _ _ _ _

section

variable {boundaries : Boundaries}
variable (arcs : Boundaries.Preparations boundaries)
variable (triangles caps : Quadrant → RationalMap)
variable (triangleOriginal : ∀ quarter, triangles quarter = Triangle.Radial.Map.ofQuadrant quarter)
variable (capOriginal : ∀ quarter, caps quarter = Cap.Map.ofPrepared (arcs.get quarter))
variable (triangleExpressions : ∀ quarter, RationalMap.Expressions (triangles quarter))
variable (capExpressions : ∀ quarter, RationalMap.Expressions (caps quarter))
variable (triangleFamilies : ∀ quarter, Triangle.Integral.ModelFamily (triangleExpressions quarter))
variable (capFamilies : Quadrant → Cap.Integral.ModelFamily)
variable (trianglePrograms capPrograms : Quadrant → CachedProgram)
variable (triangleFactory : ∀ quarter, trianglePrograms quarter = Triangle.Integral.programOfFamily
    (triangleOriginal quarter) (triangleExpressions quarter) (triangleFamilies quarter))
variable (capFactory : ∀ quarter, capPrograms quarter = Cap.Integral.programOfFamily
    (arcs.get quarter) (capOriginal quarter) (capExpressions quarter) (capFamilies quarter))
variable (rowPrograms : ∀ quarter, (source quarter).map sourceProgram =
    [trianglePrograms quarter, capPrograms quarter])
variable {metricPartials : Field.Expressions Stereographic.metric}
variable {connection : Connection.Expressions Stereographic.metric metricPartials}
variable {curvature : Curvature.Expressions connection}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
variable (values : ∀ point : Point Rational, Curvature.Values connection point (metric_admitted point))

/-- Adopt the sixteen original sources with their curvature-integral meanings and saved circle comparisons.

Each source row is the supplied original triangle/cap programme pair on the
same quadrant. Its genuine factory equations derive the scale-64 integral
claims at every original face; retained metric curvature values determine
the integrands with their actual forward Jacobians. The erased certificates
retain both source words and all original programme/family owners. No Euler,
period, desired source balance or inverse-metric premise is supplied.
-/
def ofPrograms :
    { _compared : ProgramComparison ((cells source).map sourceProgram) ((cells target).map targetProgram) //
      (∀ quarter, (source quarter).map sourceProgram = [trianglePrograms quarter, capPrograms quarter]) ∧
      (∀ face : Fin 8, PolynomialBoundary.Family.Integrates (triangleFamilies (Cells.quadrant face))
        (fun point => scaled.curvatureCoefficient.eval
          (Point.environment ((triangles (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
            (triangleExpressions (Cells.quadrant face)).determinant.eval
              (Point.environment ⟨point.re, point.im⟩)) 64 (trianglePrograms (Cells.quadrant face))) ∧
      (∀ face : Fin 8, PolynomialBoundary.Family.Integrates (capFamilies (Cells.quadrant face))
        (fun point => scaled.curvatureCoefficient.eval
          (Point.environment ((caps (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
            (capExpressions (Cells.quadrant face)).determinant.eval
              (Point.environment ⟨point.re, point.im⟩)) 64 (capPrograms (Cells.quadrant face))) } :=
  ⟨ofRows source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows
      hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal,
    rowPrograms,
    fun face => Triangle.Integral.curvature_integrates scaled values (triangleOriginal (Cells.quadrant face))
      (triangleExpressions (Cells.quadrant face)) (triangleFamilies (Cells.quadrant face))
      (trianglePrograms (Cells.quadrant face)) (triangleFactory (Cells.quadrant face)),
    fun face => Cap.Integral.curvature_integrates scaled values (arcs.get (Cells.quadrant face))
      (capOriginal (Cells.quadrant face)) (capExpressions (Cells.quadrant face))
      (capFamilies (Cells.quadrant face)) (capPrograms (Cells.quadrant face)) (capFactory (Cells.quadrant face))⟩

/-- The integral constructor retains the complete same mixed-word comparison value. -/
theorem ofPrograms_original :
    (ofPrograms source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows
      hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal arcs triangles caps
      triangleOriginal capOriginal triangleExpressions capExpressions triangleFamilies capFamilies trianglePrograms
      capPrograms triangleFactory capFactory rowPrograms scaled values).val =
    ofRows source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows
      hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal := by
  exact Eq.trans rfl rfl

end

end

end Surface

namespace Surface

open Purelib.Data renaming Vector → VectorData
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

section

variable {SourceCell TargetCell : Type}
variable (source : VectorData (List SourceCell) 4) (target : VectorData (List TargetCell) 4)
variable (sourceProgram : SourceCell → CachedProgram) (targetProgram : TargetCell → RefinementProgram)
variable (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
variable (sourceOriginal : ∀ cell, sourceHeads cell = (sourceProgram cell).output)
variable (targetOriginal : ∀ cell, targetHeads cell = (targetProgram cell).output)
variable (rows : DependentVector (fun quarter : Quadrant =>
    Sum.OutputComparison ((source quarter).map sourceHeads) ((target quarter).map targetHeads)))
variable (hemisphere circle first last : CoherentNamed)
variable (hemisphereOriginal : hemisphere = Sum.sumList ((hemisphereCells source).map sourceHeads))
variable (circleOriginal : circle = Sum.sumList ((hemisphereCells target).map targetHeads))
variable (firstOriginal : first = Sum.sumList ((cells source).map sourceHeads))
variable (lastOriginal : last = Sum.sumList ((cells target).map targetHeads))

variable {boundaries : Boundaries}
variable (arcs : Boundaries.Preparations boundaries)
variable (triangles caps : Quadrant → RationalMap)
variable (triangleOriginal : ∀ quarter, triangles quarter = Triangle.Radial.Map.ofQuadrant quarter)
variable (capOriginal : ∀ quarter, caps quarter = Cap.Map.ofPrepared (arcs.get quarter))
variable (triangleExpressions : ∀ quarter, RationalMap.Expressions (triangles quarter))
variable (capExpressions : ∀ quarter, RationalMap.Expressions (caps quarter))
variable (triangleFamilies : ∀ quarter, Triangle.Integral.ModelFamily (triangleExpressions quarter))
variable (capFamilies : Quadrant → Cap.Integral.ModelFamily)
variable (trianglePrograms capPrograms : Quadrant → CachedProgram)
variable (triangleFactory : ∀ quarter, trianglePrograms quarter = Triangle.Integral.programOfFamily
    (triangleOriginal quarter) (triangleExpressions quarter) (triangleFamilies quarter))
variable (capFactory : ∀ quarter, capPrograms quarter = Cap.Integral.programOfFamily
    (arcs.get quarter) (capOriginal quarter) (capExpressions quarter) (capFamilies quarter))
variable (rowPrograms : ∀ quarter, (source quarter).map sourceProgram =
    [trianglePrograms quarter, capPrograms quarter])
variable {metricPartials : Field.Expressions Stereographic.metric}
variable {connection : Connection.Expressions Stereographic.metric metricPartials}
variable {curvature : Curvature.Expressions connection}
variable (scaled : Connection.Scaled curvature densityFactor.factorization)
variable (values : ∀ point : Point Rational, Curvature.Values connection point (metric_admitted point))

/-- Retain the mixed programme comparison and its eight genuine signed curvature-integral meanings. -/
abbrev CurvatureComparison :=
{ _compared : ProgramComparison ((cells source).map sourceProgram) ((cells target).map targetProgram) //
      (∀ quarter, (source quarter).map sourceProgram = [trianglePrograms quarter, capPrograms quarter]) ∧
      (∀ face : Fin 8, PolynomialBoundary.Family.Integrates (triangleFamilies (Cells.quadrant face))
        (fun point => scaled.curvatureCoefficient.eval
          (Point.environment ((triangles (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
            (triangleExpressions (Cells.quadrant face)).determinant.eval
              (Point.environment ⟨point.re, point.im⟩)) 64 (trianglePrograms (Cells.quadrant face))) ∧
      (∀ face : Fin 8, PolynomialBoundary.Family.Integrates (capFamilies (Cells.quadrant face))
        (fun point => scaled.curvatureCoefficient.eval
          (Point.environment ((caps (Cells.quadrant face)).eval ⟨point.re, point.im⟩)) *
            (capExpressions (Cells.quadrant face)).determinant.eval
              (Point.environment ⟨point.re, point.im⟩)) 64 (capPrograms (Cells.quadrant face))) }

end

end Surface

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
