module

import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Geometry.Space.Sphere.Stereographic.Projective
public import Purelib.Data.CCL.Encoding.Cylinder.Projective
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Source
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.List.Map

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Original sphere atlas source balance

The original sixteen density programs and original twelve circle programs
remain retained in the sphere cell owner. The same original preparations
supply actual frame traces, partial banks and independent scans. Their
genuine admitted correction sources balance those original density outputs.
The independent original Euler count normalizes the resulting sphere
source identity; no period or curvature charge is defined from that count.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Atlas

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Space.Sphere.Stereographic.Cells
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Surface.Triangulation

/-- Two readings of a completed projective prefix enclose their sphere positions across both poles. -/
theorem prefix_position_quadrance {blocks : List Data.CCL.Encoding.Block}
    {x y : Projective.Line.GaussianLine}
    (left : Data.CCL.Encoding.Cylinder.Projective.ProjectiveRealizes blocks x)
    (right : Data.CCL.Encoding.Cylinder.Projective.ProjectiveRealizes blocks y) :
    ((projectivePosition x).sub (projectivePosition y)).quadrance ≤ 4 * (1 / 2 : Rational) ^ blocks.length := by
  rw [projectivePosition_quadrance left.valid right.valid]
  exact Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (left.chordalSq_le_half_pow right) (by decide +kernel)

/-- A common completed prefix bounds two ambient points read in independently selected hemisphere charts.
The prefix may realize rescaled representatives of the two original coordinate pairs. -/
theorem prefix_coverage_quadrance {blocks : List Data.CCL.Encoding.Block}
    {x y : Projective.Line.GaussianLine}
    (left : Data.CCL.Encoding.Cylinder.Projective.ProjectiveRealizes blocks x)
    (right : Data.CCL.Encoding.Cylinder.Projective.ProjectiveRealizes blocks y)
    {u v : Purelib.LinearAlgebra.Coordinates3.Vector Rational} (first : Coverage u) (last : Coverage v)
    (firstEq : x.Equivalent first.homogeneousCoordinates) (lastEq : y.Equivalent last.homogeneousCoordinates) :
    (u.sub v).quadrance ≤ 4 * (1 / 2 : Rational) ^ blocks.length := by
  have firstRead := (projectivePosition_eq_of_equivalent left.valid first.homogeneousCoordinates_valid firstEq).trans
    first.projectivePosition_coordinates
  have lastRead := (projectivePosition_eq_of_equivalent right.valid last.homogeneousCoordinates_valid lastEq).trans
    last.projectivePosition_coordinates
  exact firstRead ▸ lastRead ▸ prefix_position_quadrance left right

/-- Store the original sphere boundary preparations' actual quadratic frame traces once. -/
def frameEdges := FramePath.Edges.ofPreparations Integral.preparations

/-- Retain the actual dense coordinate derivatives of those same stored frame traces. -/
def framePartials := FramePath.Derivatives.ofEdges frameEdges

/-- Independently scan the same stored frame edges with their original circle clearance. -/
def frameComparisons := FramePath.Comparisons.ofEdges frameEdges

/-- Cache the independent original signed crossing count separately from every density and frame-source output. -/
def frameWinding := frameComparisons.wholeCrossings

/-- View each retained original quotient tangent at its equal canonical circle index without rebuilding it. -/
def circleDifferentials (index : Quadrant) : RationalCurve.Differential (Circle.circle (Sector.base index)) :=
  (Integral.preparations.get index).differential.cast (Integral.boundaries.arc_curve index)

/-- The original circle derivative view adopts the same retained preparation and its exact original curve-index cast. -/
theorem circleDifferentials_eq (index : Quadrant) : circleDifferentials index =
    (Integral.preparations.get index).differential.cast (Integral.boundaries.arc_curve index) := by
  exact Eq.trans (show circleDifferentials index =
    (Integral.preparations.get index).differential.cast (Integral.boundaries.arc_curve index) from rfl) (Eq.refl _)

/-- Materialize the actual physical frame-source bank from those same retained twelve circle occurrences. -/
def framePrograms := Integral.circleSource.2.programs.map (fun program => program.scale (⟨0, 2⟩ : Canonical))

/-- The original frame bank keeps its exact same original ordered integrand-scaling construction. -/
theorem framePrograms_eq : framePrograms =
    Integral.circleSource.2.programs.map (fun program => program.scale (⟨0, 2⟩ : Canonical)) := by
  exact Eq.trans (show framePrograms =
    Integral.circleSource.2.programs.map (fun program => program.scale (⟨0, 2⟩ : Canonical)) from rfl) (Eq.refl _)

/-- Retain the output sum of the actual admitted physical frame-source programs. -/
def frameOutput := RefinementProgram.outputSum framePrograms

/-- The actual retained frame output reads the same original ordered correction-program bank. -/
theorem frameOutput_eq : frameOutput = RefinementProgram.outputSum framePrograms := by
  exact Eq.trans (show frameOutput = RefinementProgram.outputSum framePrograms from rfl) (Eq.refl _)

/-- Retain the actual equal-stage geometric view of those same physical frame programs. -/
def frameSource := RefinementProgram.geometricSum framePrograms

/-- Retain the actual original real-circle source output sum independently of the density and frame outputs. -/
def circleOutput := RefinementProgram.outputSum Integral.realPeriodPrograms

/-- The stored period output adopts the same original ordered real-circle program bank. -/
theorem circleOutput_eq : circleOutput = RefinementProgram.outputSum Integral.realPeriodPrograms := by
  exact Eq.trans (show circleOutput = RefinementProgram.outputSum Integral.realPeriodPrograms from rfl) (Eq.refl _)

/-- Add the actual original two density-program outputs at each of the eight original curved chart faces. -/
def densityOutput := sumNamed fun face : Fin 8 => CoherentNamed.add
  (Integral.trianglePrograms.get (Cells.quadrant face)).output (Integral.capPrograms.get (Cells.quadrant face)).output

/-- Retain the original sphere metric partial bank before its actual connection and correction expressions. -/
def metricPartials := Field.Expressions.ofMetric metric

/-- The original metric partial bank supplies its actual rational Levi–Civita expressions. -/
def connectionExpressions := Connection.Expressions.ofPartials metricPartials

/-- Retain the genuine curvature expressions of that same original connection bank. -/
def curvatureExpressions := Curvature.Expressions.ofConnection connectionExpressions

/-- Retain the same original positive sphere density with those actual connection and curvature expressions. -/
def scaled := Connection.Scaled.ofCurvature curvatureExpressions densityFactor.factorization

/-- The original opposite-chart pullback and scaled bank supply the actual retained frame correction. -/
def frameChange := Connection.Scaled.FrameChange.ofPullback scaled Transition.pullback

/-- The stored frame-source bank contains the twelve actual original continued-circle program occurrences. -/
theorem framePrograms_length : framePrograms.length = 12 := by
  rewrite [framePrograms_eq, Purelib.Data.List.Map.length_map, Integral.circleSource_eq]
  exact Circle.Logarithm.unitLoop_programs_length Integral.seed

/-- All actual physical source occurrences admit their same four stored frame traces and genuine tangent banks. -/
theorem frame_admission : FramePath.LoopAdmission frameEdges framePartials framePrograms :=
  FramePath.unitLoop_admission frameEdges framePartials circleDifferentials (fun _ => rfl)
    Integral.seed Integral.circleSource Integral.circleSource_eq Integral.circleSource.2.programs framePrograms
    rfl framePrograms_eq

/-- Every actual source cell admits the same original atlas frame-correction bank. -/
theorem frame_source_admission : FramePath.FrameLoopAdmission frameChange Integral.preparations framePrograms :=
  FramePath.frame_loop_admission frameEdges framePartials frameChange frame_admission

/-- The supplied original curvature cache identifies the source density with its actual scaled curvature coefficient. -/
theorem curvature_density {point : Point Rational} {admitted : metric.Admitted point}
    {data : Field.Differential metric point admitted} {retained : data.expressions = metricPartials}
    {connection : Connection data}
    {differential : Connection.Differential connectionExpressions data retained connection}
    (curvature : Curvature differential) :
    scaled.curvatureCoefficient.eval (Point.environment point) = density.eval (Point.environment point) :=
  scaled_curvature_density scaled curvature

/-- The original circle output realizes the same already-retained original period sample stream. -/
private def circle_output : Equivalence.NamedEquivalent circleOutput.name
    (geometricNamed Integral.periodSource).name := by
  have original := RefinementProgram.outputSum_equivalent_geometricSum Integral.realPeriodPrograms
  have same := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (RefinementProgram.geometricSum Integral.realPeriodPrograms).toApproximation
      Integral.periodSource.toApproximation (by
        intro stage
        change (RefinementProgram.geometricSum Integral.realPeriodPrograms).sample stage =
          Integral.periodSource.sample stage
        rewrite [Integral.periodSource_samples_original, Integral.realPeriodPrograms_eq]
        exact RefinementProgram.geometricSum_map_sample _ _ stage))
  exact original.trans same

/-- Genuine admitted frame sources give minus twice the actual retained circle source output.

The same stored programs supply both actual scalar actions and original
weighted allowances. Their genuine physical frame admission is retained
separately above; exact model samples derive this operational signed factor
without a scanner, Euler count or prescribed period premise.
-/
def frame_period : Equivalence.NamedEquivalent frameOutput.name (intMultiple (-2) circleOutput).name :=
  FramePath.source_period Integral.circleSource.2.programs frameOutput circleOutput frameSource Integral.periodSource
    (RefinementProgram.outputSum_equivalent_geometricSum framePrograms) circle_output
    (RefinementProgram.geometricSum_map_sample _ _) Integral.periodSource_samples_original

/-- The actual source multiplier agrees with the separately retained original signed frame scan. -/
def scanned_frame_period : Equivalence.NamedEquivalent frameOutput.name (intMultiple frameWinding circleOutput).name :=
  FramePath.scanned_period frameComparisons frameWinding rfl Integral.circleSource.2.programs
    frameOutput circleOutput frameSource Integral.periodSource
    (RefinementProgram.outputSum_equivalent_geometricSum framePrograms) circle_output
    (RefinementProgram.geometricSum_map_sample _ _) Integral.periodSource_samples_original

/-- The actual sixteen density-program outputs give two actual original circle source outputs. -/
private def density_period : Equivalence.NamedEquivalent densityOutput.name
    (CoherentNamed.add circleOutput circleOutput).name := Integral.sphere_two_periods

/-- The same actual sphere density outputs give the finite operational multiple two of the original circle output. -/
def density_multiple : Equivalence.NamedEquivalent densityOutput.name (intMultiple 2 circleOutput).name := by
  have doubled := Congruence.coherentAdd_respects circleOutput circleOutput
    (CoherentNamed.add circleOutput (CoherentNamed.Coherence.exact 0)) circleOutput
    (Equivalence.NamedEquivalent.refl circleOutput.name) (Arithmetic.Add.coherentAdd_zero_right circleOutput)
  exact density_period.trans doubled.symm

/-- The actual sphere density sources and genuine frame-correction sources balance to the terminating exact zero output.

Original density-model residuals, finite Green source sewing and nonlinear
circle comparison supply the positive sphere source. Genuine original
frame derivatives and actual scaled source models supply its correction.
Their operational cancellation uses those computed source comparisons;
neither Euler nor an assumed Stokes law defines an integral or period.
-/
def source_balance : Equivalence.NamedEquivalent (CoherentNamed.add densityOutput frameOutput).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Congruence.coherentAdd_respects densityOutput (intMultiple 2 circleOutput)
    frameOutput (intMultiple (-2) circleOutput) density_multiple frame_period).trans
      (intMultiple_add circleOutput 2 (-2)).symm

/-- The independent original frame scan has negative the Euler count of the same actual finite sphere owner. -/
theorem frameWinding_euler : -frameWinding = Octahedron.owner.eulerCharacteristic := by
  have actual : frameWinding = frameComparisons.wholeTurn.winding := by
    change frameComparisons.wholeCrossings = frameComparisons.wholeTurn.winding
    rewrite [frameComparisons.wholeCrossings_eq, frameComparisons.wholeTurn_eq]
    rfl
  exact (congrArg (fun count : Int => -count) actual).trans frameComparisons.winding_euler

/-- The actual sphere density output has the independently computed original Euler multiplicity of its circle source.

The source value is derived first from genuine coefficient and model
comparisons. The original finite topology independently computes its Euler
count. This exact sphere client does not posit a general atlas integration
or global Stokes theorem.
-/
def euler_period : Equivalence.NamedEquivalent densityOutput.name
    (intMultiple Octahedron.owner.eulerCharacteristic circleOutput).name := by
  rewrite [Octahedron.euler]
  exact density_multiple

end Purelib.Geometry.Space.Sphere.Stereographic.Atlas
