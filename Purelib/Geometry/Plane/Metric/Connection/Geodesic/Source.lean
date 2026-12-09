module

public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Tactic.Ring

/-!
# Actual geodesic source admissions

Whole-cell admissions concern the same original intrinsic geodesic,
ordinary tangent and connection coefficients. The original metric point
and connection differential families justify the actual differential law.
Finite polynomial FTC derives program addition from those admissions, with
supplied output observations retained. No desired source balance is input.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

set_option genInjectivity false in
/-- Retained pointwise conformal metric and connection differential caches along an original curve.

The conformal metric expressions, original curve and curve differential
remain indices. The fields hold the unit-interval metric admissions,
pointwise metric and connection differential caches, curve denominator
domains and nonzero-tangent witnesses.
-/
structure ConformalCurveContext {coefficient : RationalFunction 2}
    {partials : Field.Expressions (Field.conformal coefficient)}
    (expressions : Expressions (Field.conformal coefficient) partials)
    {curve : RationalCurve} (source : curve.Differential) where
  /-- The conformal metric is admitted at every point of the curve on the unit interval. -/
  metricAdmitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
    (Field.conformal coefficient).Admitted ⟨(curve.point time).re, (curve.point time).im⟩
  /-- The pointwise conformal metric differential caches along the unit interval. -/
  data : ∀ time lower upper, Field.Differential (Field.conformal coefficient) _
    (metricAdmitted time lower upper)
  /-- Each pointwise metric differential retains the original partial expression bank. -/
  retained : ∀ time lower upper, (data time lower upper).expressions = partials
  /-- The pointwise metric-compatible connections along the unit interval. -/
  connections : ∀ time lower upper, Connection (data time lower upper)
  /-- The genuine pointwise connection differentials along the unit interval. -/
  differentials : ∀ time lower upper,
    Differential expressions (data time lower upper) (retained time lower upper) (connections time lower upper)
  /-- The original curve excludes its denominator throughout the unit interval. -/
  defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0
  /-- The original curve velocity excludes zero throughout the unit interval. -/
  nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → source.tangent time ≠ 0

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
variable {expressions : Expressions (Field.conformal coefficient) partials}
variable {curvature : Curvature.Expressions expressions}
variable {factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient}

/-- A proved zero ordinary tangent coefficient lets the same connection program admit genuine geodesic curvature.

The original metric/curve domains, genuine pointwise connection differential
and actual nonzero tangent derive the decomposition. Only its ordinary
coefficient is specialized to zero; no program or output equality is assumed.
-/
theorem admitted_of_ordinary_zero {curve tangentCurve : RationalCurve} (source : curve.Differential)
    (tangent : RationalCurve.Turning.Prepared tangentCurve 0 1)
    (original : tangentCurve = source.tangentCurve)
    (context : ConformalCurveContext expressions source)
    (scaled : Scaled curvature factor.factorization) (program : RefinementProgram)
    (admitted : program.Admits (RationalForm.coefficient scaled.forms curve source))
    (ordinaryZero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → tangent.turningCoefficient 1 time = 0) :
    program.Admits (Geodesic.curveCoefficient factor expressions source tangent original) := by
  apply admitted.congr
  intro time lower upper
  have actual := Geodesic.curve_decomposition (factor := factor) source tangent original time
    (context.differentials time lower upper) scaled (context.defined time lower upper)
    (context.nonzero time lower upper)
  rewrite [ordinaryZero time lower upper, Purelib.Data.Gaussian.Basic.zero_add] at actual
  exact actual.symm

/-- Genuine independent source admissions derive geodesic output as ordinary turning plus original connection output.

The differential identity is derived from the supplied original metric and
connection families. All three independently admitted programs and their
actual output observations are retained; finite polynomial FTC pays the
comparison, with no source balance or period reading premise.
-/
def addition {curve tangentCurve : RationalCurve} (source : curve.Differential)
    (tangent : RationalCurve.Turning.Prepared tangentCurve 0 1)
    (original : tangentCurve = source.tangentCurve)
    (context : ConformalCurveContext expressions source)
    (scaled : Scaled curvature factor.factorization)
    (geodesicProgram ordinaryProgram connectionProgram : RefinementProgram)
    (geodesicAdmitted : geodesicProgram.Admits
      (Geodesic.curveCoefficient factor expressions source tangent original))
    (ordinaryAdmitted : ordinaryProgram.Admits (tangent.turningCoefficient 1))
    (connectionAdmitted : connectionProgram.Admits (RationalForm.coefficient scaled.forms curve source))
    (geodesicOutput ordinaryOutput connectionOutput : CoherentNamed)
    (geodesic_eq : geodesicOutput = geodesicProgram.output)
    (ordinary_eq : ordinaryOutput = ordinaryProgram.output)
    (connection_eq : connectionOutput = connectionProgram.output) :
    Equivalence.NamedEquivalent geodesicOutput.name (CoherentNamed.add ordinaryOutput connectionOutput).name :=
  geodesicAdmitted.add_output_equivalent_ofOutputs ordinaryAdmitted connectionAdmitted
    (fun time lower upper => Geodesic.curve_decomposition (factor := factor) source tangent original time
      (context.differentials time lower upper) scaled (context.defined time lower upper)
      (context.nonzero time lower upper))
    geodesicOutput ordinaryOutput connectionOutput geodesic_eq ordinary_eq connection_eq

/-- Add the actual geodesic decompositions in an original ordered occurrence word.

Every occurrence retains its original curve, genuine differential and
tangent preparation, together with the pointwise metric and connection
witnesses. Independent whole-cell admissions derive each source comparison.
The three supplied whole folds and all per-occurrence observations are
adopted unchanged; only the needed comparison folds are constructed.
-/
def sum {Item : Type} (curves tangentCurves : Item → RationalCurve)
    (sources : ∀ item, (curves item).Differential)
    (tangents : ∀ item, RationalCurve.Turning.Prepared (tangentCurves item) 0 1)
    (originals : ∀ item, tangentCurves item = (sources item).tangentCurve)
    (metricDomains : ∀ item (time : Rational), 0 ≤ time → time ≤ 1 →
      (Field.conformal coefficient).Admitted ⟨((curves item).point time).re, ((curves item).point time).im⟩)
    (pointData : ∀ item time lower upper, Field.Differential (Field.conformal coefficient) _
      (metricDomains item time lower upper))
    (partialsRetained : ∀ item time lower upper, (pointData item time lower upper).expressions = partials)
    (pointConnections : ∀ item time lower upper, Connection (pointData item time lower upper))
    (pointDifferentials : ∀ item time lower upper, Differential expressions (pointData item time lower upper)
      (partialsRetained item time lower upper) (pointConnections item time lower upper))
    (domains : ∀ item (time : Rational), 0 ≤ time → time ≤ 1 → (curves item).denominatorAt time ≠ 0)
    (nonzeros : ∀ item (time : Rational), 0 ≤ time → time ≤ 1 → (sources item).tangent time ≠ 0)
    (scaled : Scaled curvature factor.factorization)
    (geodesicPrograms ordinaryPrograms connectionPrograms : Item → RefinementProgram)
    (geodesicAdmissions : ∀ item, (geodesicPrograms item).Admits
      (Geodesic.curveCoefficient factor expressions (sources item) (tangents item) (originals item)))
    (ordinaryAdmissions : ∀ item, (ordinaryPrograms item).Admits ((tangents item).turningCoefficient 1))
    (connectionAdmissions : ∀ item, (connectionPrograms item).Admits
      (RationalForm.coefficient scaled.forms (curves item) (sources item)))
    (geodesicObservations ordinaryObservations connectionObservations : Item → CoherentNamed)
    (geodesicOriginal : ∀ item, geodesicObservations item = (geodesicPrograms item).output)
    (ordinaryOriginal : ∀ item, ordinaryObservations item = (ordinaryPrograms item).output)
    (connectionOriginal : ∀ item, connectionObservations item = (connectionPrograms item).output)
    (word : List Item) (geodesicOutput ordinaryOutput connectionOutput : CoherentNamed)
    (geodesicOutputOriginal : geodesicOutput = RefinementProgram.outputSum (word.map geodesicPrograms))
    (ordinaryOutputOriginal : ordinaryOutput = RefinementProgram.outputSum (word.map ordinaryPrograms))
    (connectionOutputOriginal : connectionOutput = RefinementProgram.outputSum (word.map connectionPrograms)) :
    { retained : RefinementProgram.OutputSumAddition geodesicPrograms ordinaryPrograms connectionPrograms word //
      retained.first = geodesicOutput ∧ retained.second = ordinaryOutput ∧ retained.third = connectionOutput } :=
  let comparisons (item : Item) (_member : item ∈ word) : Equivalence.NamedEquivalent
      (geodesicObservations item).name
      (CoherentNamed.add (ordinaryObservations item) (connectionObservations item)).name :=
    addition (sources item) (tangents item) (originals item)
      { metricAdmitted := metricDomains item
        data := pointData item
        retained := partialsRetained item
        connections := pointConnections item
        differentials := pointDifferentials item
        defined := domains item
        nonzero := nonzeros item }
      scaled (geodesicPrograms item) (ordinaryPrograms item) (connectionPrograms item)
      (geodesicAdmissions item) (ordinaryAdmissions item) (connectionAdmissions item)
      (geodesicObservations item) (ordinaryObservations item) (connectionObservations item)
      (geodesicOriginal item) (ordinaryOriginal item) (connectionOriginal item)
  let compared := RefinementProgram.outputSum_add_ofWholeObservations
    geodesicPrograms ordinaryPrograms connectionPrograms
    geodesicObservations ordinaryObservations connectionObservations geodesicOriginal ordinaryOriginal
    connectionOriginal word comparisons geodesicOutput ordinaryOutput connectionOutput
    geodesicOutputOriginal ordinaryOutputOriginal connectionOutputOriginal
  ⟨compared, RefinementProgram.outputSum_add_ofWholeObservations_outputs
    geodesicPrograms ordinaryPrograms connectionPrograms
    geodesicObservations ordinaryObservations connectionObservations geodesicOriginal ordinaryOriginal
    connectionOriginal word comparisons geodesicOutput ordinaryOutput connectionOutput
    geodesicOutputOriginal ordinaryOutputOriginal connectionOutputOriginal⟩

end Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source.Framed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The same image position is the original velocity in its supplied metric frame at the actual interval time. -/
abbrev PositionEquation {curve imageCurve : RationalCurve} (source : curve.Differential)
    {start stop parameter : Rational} (image : Prepared imageCurve start stop)
    {form : Gram Rational} {change : Pair.ParameterMap Rational form.determinant parameter}
    (frame : Gram.Frame form change (⟨1, 0⟩ : Point Rational)) (unit : Rational) : Prop :=
  let time := start + (stop - start) * unit
  let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
  image.position parameter time =
    (⟨(transform frame.map.matrix velocity).x, (transform frame.map.matrix velocity).y⟩ : Pair Rational parameter)

/-- The same image first jet is the genuine moving-frame action on the retained velocity and acceleration. -/
abbrev TangentEquation {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
    {data : Field.Differential metric point admitted} {curve imageCurve : RationalCurve}
    (source : curve.Differential) (acceleration : source.tangentCurve.Differential)
    {start stop parameter : Rational} (image : Prepared imageCurve start stop) (connection : Connection data)
    {change : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational)) (unit : Rational) : Prop :=
  let time := start + (stop - start) * unit
  let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
  let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
  let first := transform (Frame.variation connection frame velocity) velocity
  let last := transform frame.map.matrix derivative
  image.tangent parameter time = (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational parameter)

set_option genInjectivity false in
/-- Retained pointwise metric and connection differential caches along a signed curve interval.

The metric, partial bank, connection expressions, curve differential and
signed interval endpoints remain indices. The fields store the physical
points, denominator domains, nonzero-tangent witnesses and pointwise
metric and connection differentials.
-/
structure PointContext {metric : Field} {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) {curve : RationalCurve}
    (source : curve.Differential) (start stop : Rational) where
  /-- The physical points along the retained signed interval. -/
  points : Rational → Point Rational
  /-- The actual curve point agrees with the retained physical point at every unit parameter. -/
  pointOriginal : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    (⟨(curve.point (start + (stop - start) * unit)).re,
      (curve.point (start + (stop - start) * unit)).im⟩ : Point Rational) = points unit
  /-- The original curve excludes its denominator throughout the signed interval. -/
  domains : ∀ unit, 0 ≤ unit → unit ≤ 1 → curve.denominatorAt (start + (stop - start) * unit) ≠ 0
  /-- The original curve velocity excludes zero throughout the signed interval. -/
  nonzero : ∀ unit, 0 ≤ unit → unit ≤ 1 → source.tangent (start + (stop - start) * unit) ≠ 0
  /-- The metric is admitted at every retained physical point. -/
  metricDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → metric.Admitted (points unit)
  /-- The pointwise metric differential caches at those physical points. -/
  data : ∀ unit lower upper, Field.Differential metric (points unit) (metricDomains unit lower upper)
  /-- Each pointwise metric differential retains the original partial expression bank. -/
  retained : ∀ unit lower upper, (data unit lower upper).expressions = partials
  /-- The pointwise metric-compatible connections along the interval. -/
  connections : ∀ unit lower upper, Connection (data unit lower upper)
  /-- The genuine pointwise connection differentials along the interval. -/
  differentials : ∀ unit lower upper, Differential expressions (data unit lower upper)
    (retained unit lower upper) (connections unit lower upper)

set_option genInjectivity false in
/-- Retained moving-frame parameter maps, frames and image jet equations over pointwise metric caches.

The quadratic parameter, density, acceleration, turning preparation and
pointwise metric context remain indices. The fields supply the image
domains, parameter maps, moving frames, density readbacks and framed
position and tangent equations.
-/
structure FrameContext {metric : Field} {partials : Field.Expressions metric}
    {expressions : Expressions metric partials} (parameter : Rational) (density : RationalFunction 2)
    {curve imageCurve : RationalCurve} {source : curve.Differential}
    (acceleration : source.tangentCurve.Differential) {start stop : Rational}
    (image : Prepared imageCurve start stop)
    (pointData : PointContext expressions source start stop) where
  /-- The image curve excludes its denominator throughout the signed interval. -/
  imageDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → imageCurve.denominatorAt (start + (stop - start) * unit) ≠ 0
  /-- The pointwise quadratic parameter maps for the local metric determinant. -/
  changes : ∀ unit lower upper,
    Pair.ParameterMap Rational (pointData.data unit lower upper).form.determinant parameter
  /-- The moving metric frames built from those parameter maps. -/
  frames : ∀ unit lower upper,
    Gram.Frame (pointData.data unit lower upper).form (changes unit lower upper) (⟨1, 0⟩ : Point Rational)
  /-- Each parameter-map factor reads the original density expression at the physical point. -/
  parameterOriginal : ∀ unit lower upper,
    (changes unit lower upper).factor = density.eval (Point.environment (pointData.points unit))
  /-- The image position obeys the moving-frame velocity equation at every unit parameter. -/
  positions : ∀ unit lower upper, PositionEquation source image (frames unit lower upper) unit
  /-- The image tangent obeys the moving-frame covariant acceleration equation at every unit parameter. -/
  tangents : ∀ unit lower upper,
    TangentEquation source acceleration image (pointData.connections unit lower upper)
      (frames unit lower upper) unit

set_option genInjectivity false in
/-- Combined pointwise metric and moving-frame context for a framed geodesic source addition. -/
structure CurveContext {metric : Field} {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) (parameter : Rational) (density : RationalFunction 2)
    {curve imageCurve : RationalCurve} (source : curve.Differential)
    (acceleration : source.tangentCurve.Differential) {start stop : Rational}
    (image : Prepared imageCurve start stop) where
  /-- The pointwise metric and connection differential caches along the signed interval. -/
  pointData : PointContext expressions source start stop
  /-- The moving-frame parameter maps, frames and image jet equations over those points. -/
  frameData : FrameContext parameter density acceleration image pointData

/-- Three complete original observations receive their genuine general-metric framed-source addition.

Actual curve and acceleration Differentials, the independent image jet,
local metric and connection caches and the original density parameter
derive the integrand identity. The signed source interval is retained.
All three programmes and complete observations remain the supplied owners;
no intrinsic-zero, period or source-balance equation is an input.
-/
def addition {metric : Field} {partials : Field.Expressions metric}
    {expressions : Expressions metric partials} {curvature : Curvature.Expressions expressions}
    {parameter : Rational} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    {curve imageCurve : RationalCurve} (source : curve.Differential)
    (acceleration : source.tangentCurve.Differential) {start stop : Rational}
    (image : Prepared imageCurve start stop)
    (context : CurveContext expressions parameter density source acceleration image)
    (scaled : Scaled curvature factor)
    (intrinsicProgram angularProgram connectionProgram : RefinementProgram)
    (intrinsicAdmitted : intrinsicProgram.Admits
      (Geodesic.curveExpression factor expressions source acceleration start stop))
    (angularAdmitted : angularProgram.Admits (image.turningCoefficient parameter))
    (connectionAdmitted : connectionProgram.Admits (fun unit =>
      RationalForm.coefficient scaled.forms curve source (start + (stop - start) * unit) *
        (⟨stop - start, 0⟩ : Canonical)))
    (intrinsicObservation : intrinsicProgram.Observation) (angularObservation : angularProgram.Observation)
    (connectionObservation : connectionProgram.Observation) :
    Equivalence.NamedEquivalent intrinsicObservation.output.name
      (CoherentNamed.add angularObservation.output connectionObservation.output).name :=
  intrinsicAdmitted.add_output_equivalent_ofObservations angularAdmitted connectionAdmitted
    (fun unit lower upper => by
      have actual := Geodesic.curve_frame_coefficient factor source acceleration image unit
        (start + (stop - start) * unit) rfl (context.pointData.points unit)
        (context.pointData.pointOriginal unit lower upper)
        (context.pointData.differentials unit lower upper) scaled
        (context.frameData.frames unit lower upper)
        (context.frameData.parameterOriginal unit lower upper)
        (context.pointData.domains unit lower upper)
        (context.frameData.imageDomains unit lower upper)
        (context.pointData.nonzero unit lower upper)
        (context.frameData.positions unit lower upper)
        (context.frameData.tangents unit lower upper)
      dsimp only [Geodesic.curveExpression]
      rewrite [context.pointData.pointOriginal unit lower upper]
      exact actual) intrinsicObservation angularObservation connectionObservation

/-- Sum genuine framed-source additions over the same finite word and its supplied whole outputs.

Every occurrence retains its own metric, rational expression banks,
density factorization, curve and acceleration Differentials and actual
image preparation. The quadratic parameter is common; physical points,
frames and local domains remain occurrence-specific. Complete original
observations and all three supplied whole outputs are adopted unchanged.
Only proper comparison tails are constructed; no intrinsic-zero, period,
Stokes or source-balance equation is an assumption.
-/
def sum {Item : Type} {parameter : Rational} (metrics : Item → Field)
    (partials : ∀ item, Field.Expressions (metrics item))
    (expressions : ∀ item, Expressions (metrics item) (partials item))
    (curvatures : ∀ item, Curvature.Expressions (expressions item))
    (densities : Item → RationalFunction 2)
    (factors : ∀ item, Field.DeterminantFactor.Factorization (metrics item) parameter (densities item))
    (curves imageCurves : Item → RationalCurve) (sources : ∀ item, (curves item).Differential)
    (accelerations : ∀ item, (sources item).tangentCurve.Differential) (starts stops : Item → Rational)
    (images : ∀ item, Prepared (imageCurves item) (starts item) (stops item))
    (points : Item → Rational → Point Rational)
    (pointOriginal : ∀ item unit, 0 ≤ unit → unit ≤ 1 →
      (⟨((curves item).point (starts item + (stops item - starts item) * unit)).re,
        ((curves item).point (starts item + (stops item - starts item) * unit)).im⟩ : Point Rational) =
        points item unit)
    (domains : ∀ item unit, 0 ≤ unit → unit ≤ 1 →
      (curves item).denominatorAt (starts item + (stops item - starts item) * unit) ≠ 0)
    (imageDomains : ∀ item unit, 0 ≤ unit → unit ≤ 1 →
      (imageCurves item).denominatorAt (starts item + (stops item - starts item) * unit) ≠ 0)
    (nonzeros : ∀ item unit, 0 ≤ unit → unit ≤ 1 →
      (sources item).tangent (starts item + (stops item - starts item) * unit) ≠ 0)
    (metricDomains : ∀ item unit, 0 ≤ unit → unit ≤ 1 → (metrics item).Admitted (points item unit))
    (pointData : ∀ item unit lower upper,
      Field.Differential (metrics item) (points item unit) (metricDomains item unit lower upper))
    (partialsRetained : ∀ item unit lower upper, (pointData item unit lower upper).expressions = partials item)
    (connections : ∀ item unit lower upper, Connection (pointData item unit lower upper))
    (differentials : ∀ item unit lower upper, Differential (expressions item) (pointData item unit lower upper)
      (partialsRetained item unit lower upper) (connections item unit lower upper))
    (changes : ∀ item unit lower upper,
      Pair.ParameterMap Rational (pointData item unit lower upper).form.determinant parameter)
    (frames : ∀ item unit lower upper,
      Gram.Frame (pointData item unit lower upper).form (changes item unit lower upper) (⟨1, 0⟩ : Point Rational))
    (parameterOriginal : ∀ item unit lower upper,
      (changes item unit lower upper).factor = (densities item).eval (Point.environment (points item unit)))
    (positions : ∀ item unit lower upper,
      PositionEquation (sources item) (images item) (frames item unit lower upper) unit)
    (tangents : ∀ item unit lower upper, TangentEquation (sources item) (accelerations item) (images item)
      (connections item unit lower upper) (frames item unit lower upper) unit)
    (scaled : ∀ item, Scaled (curvatures item) (factors item))
    (intrinsicPrograms angularPrograms connectionPrograms : Item → RefinementProgram)
    (intrinsicAdmissions : ∀ item, (intrinsicPrograms item).Admits
      (Geodesic.curveExpression (factors item) (expressions item) (sources item) (accelerations item)
        (starts item) (stops item)))
    (angularAdmissions : ∀ item, (angularPrograms item).Admits ((images item).turningCoefficient parameter))
    (connectionAdmissions : ∀ item, (connectionPrograms item).Admits (fun unit =>
      RationalForm.coefficient (scaled item).forms (curves item) (sources item)
        (starts item + (stops item - starts item) * unit) * (⟨stops item - starts item, 0⟩ : Canonical)))
    (intrinsicObservations : ∀ item, (intrinsicPrograms item).Observation)
    (angularObservations : ∀ item, (angularPrograms item).Observation)
    (connectionObservations : ∀ item, (connectionPrograms item).Observation)
    (word : List Item) (intrinsicOutput angularOutput connectionOutput : CoherentNamed)
    (intrinsicOriginal : intrinsicOutput = RefinementProgram.outputSum (word.map intrinsicPrograms))
    (angularOriginal : angularOutput = RefinementProgram.outputSum (word.map angularPrograms))
    (connectionOriginal : connectionOutput = RefinementProgram.outputSum (word.map connectionPrograms)) :
    { retained : RefinementProgram.OutputSumAddition intrinsicPrograms angularPrograms connectionPrograms word //
      retained.first = intrinsicOutput ∧ retained.second = angularOutput ∧ retained.third = connectionOutput } :=
  let compared (item : Item) (_member : item ∈ word) :=
    let pointContext : PointContext (expressions item) (sources item) (starts item) (stops item) :=
      { points := points item
        pointOriginal := pointOriginal item
        domains := domains item
        nonzero := nonzeros item
        metricDomains := metricDomains item
        data := pointData item
        retained := partialsRetained item
        connections := connections item
        differentials := differentials item }
    let context : CurveContext (expressions item) parameter (densities item)
        (sources item) (accelerations item) (images item) :=
      { pointData := pointContext
        frameData :=
          { imageDomains := imageDomains item
            changes := changes item
            frames := frames item
            parameterOriginal := parameterOriginal item
            positions := positions item
            tangents := tangents item } }
    addition (factors item) (sources item) (accelerations item) (images item) context (scaled item)
      (intrinsicPrograms item) (angularPrograms item) (connectionPrograms item)
      (intrinsicAdmissions item) (angularAdmissions item) (connectionAdmissions item)
      (intrinsicObservations item) (angularObservations item) (connectionObservations item)
  let retained := RefinementProgram.outputSum_add_ofWholeObservations
    intrinsicPrograms angularPrograms connectionPrograms
    (fun item => (intrinsicObservations item).output) (fun item => (angularObservations item).output)
    (fun item => (connectionObservations item).output) (fun item => (intrinsicObservations item).output_original)
    (fun item => (angularObservations item).output_original) (fun item => (connectionObservations item).output_original)
    word compared intrinsicOutput angularOutput connectionOutput intrinsicOriginal angularOriginal connectionOriginal
  ⟨retained, RefinementProgram.outputSum_add_ofWholeObservations_outputs
    intrinsicPrograms angularPrograms connectionPrograms
    (fun item => (intrinsicObservations item).output) (fun item => (angularObservations item).output)
    (fun item => (connectionObservations item).output) (fun item => (intrinsicObservations item).output_original)
    (fun item => (angularObservations item).output_original) (fun item => (connectionObservations item).output_original)
    word compared intrinsicOutput angularOutput connectionOutput intrinsicOriginal angularOriginal connectionOriginal⟩

end Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source.Framed

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

set_option genInjectivity false in
/-- Retained chart transition map, its partial bank and its pulled-back metric and density owners. -/
structure ChartedPullback (metric : Field) (parameter : Rational) where
  /-- The original chart transition along the paired physical curves. -/
  map : Point.RationalMap
  /-- The same transition's retained first and second partial bank. -/
  mapExpressions : Point.RationalMap.Expressions map
  /-- The actual pullback of the original target metric through that transition. -/
  pullback : Field.Pullback metric mapExpressions
  /-- The original pullback metric's retained partial expressions. -/
  pullbackPartials : Field.Expressions pullback.source
  /-- The same pullback's retained connection expressions. -/
  pullbackExpressions : Expressions pullback.source pullbackPartials
  /-- The retained pullback density expression in the same quadratic parameter. -/
  pullbackDensity : RationalFunction 2
  /-- The original pullback determinant factorization. -/
  pullbackFactor : Field.DeterminantFactor.Factorization pullback.source parameter pullbackDensity

set_option genInjectivity false in
/-- Parameterized curve times, physical base points and orientation-preserving pointwise chart differentials. -/
structure ChartedMapPoints {metric : Field} {parameter : Rational}
    (chart : ChartedPullback metric parameter) (sourceStart sourceStop targetStart targetStop : Rational)
    (unitMap : Rational → Rational) where
  /-- The source's actual mapped chronological parameter. -/
  sourceTimes : Rational → Rational
  /-- The target's actual forward chronological parameter. -/
  targetTimes : Rational → Rational
  /-- The original physical points in the source chart. -/
  points : Rational → Point Rational
  /-- The source parameter retains its actual interval and unit map. -/
  sourceTimeOriginal : ∀ unit, sourceStart + (sourceStop - sourceStart) * unitMap unit = sourceTimes unit
  /-- The target parameter retains its actual forward interval. -/
  targetTimeOriginal : ∀ unit, targetStart + (targetStop - targetStart) * unit = targetTimes unit
  /-- The actual transition is admitted at every retained source point. -/
  mapDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → chart.mapExpressions.Admitted (points unit)
  /-- The same transition's original pointwise Jacobian and second derivative caches. -/
  mapData : ∀ unit lower upper,
    Point.RationalMap.Differential chart.mapExpressions (points unit) (mapDomains unit lower upper)
  /-- The actual retained transition preserves orientation. -/
  orientation : ∀ unit lower upper, 0 < (mapData unit lower upper).factor

set_option genInjectivity false in
/-- Pointwise metric admission, differential, connection and retained partial caches along a unit-interval family. -/
structure MetricPointBank {metric : Field} (partials : Field.Expressions metric)
    (points : ∀ unit : Rational, 0 ≤ unit → unit ≤ 1 → Point Rational) where
  /-- The metric is admitted at every point of the retained family. -/
  domains : ∀ (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1), metric.Admitted (points unit lower upper)
  /-- The pointwise metric differential caches at those same points. -/
  data : ∀ unit lower upper, Field.Differential metric (points unit lower upper) (domains unit lower upper)
  /-- The pointwise metric-compatible connections at those same points. -/
  connections : ∀ unit lower upper, Connection (data unit lower upper)
  /-- Each pointwise metric differential retains the original partial expression bank. -/
  retained : ∀ unit lower upper, (data unit lower upper).expressions = partials

set_option genInjectivity false in
/-- Pointwise target, native and pullback metric caches together with native-to-pullback first-jet agreement. -/
structure ChartedMetricData {metric nativeMetric : Field} {parameter : Rational}
    (chart : ChartedPullback metric parameter)
    (targetPartials : Field.Expressions metric) (sourcePartials : Field.Expressions nativeMetric)
    {sourceStart sourceStop targetStart targetStop : Rational} {unitMap : Rational → Rational}
    (pointData : ChartedMapPoints chart sourceStart sourceStop targetStart targetStop unitMap) where
  /-- The pointwise target metric differentials, connections and retained partials at the chart images. -/
  target : MetricPointBank targetPartials (fun unit lower upper => (pointData.mapData unit lower upper).image)
  /-- The pointwise native metric differentials, connections and retained partials at the source points. -/
  source : MetricPointBank sourcePartials (fun unit _ _ => pointData.points unit)
  /-- The pointwise pullback metric differentials, connections and retained partials at the source points. -/
  pullback : MetricPointBank chart.pullbackPartials (fun unit _ _ => pointData.points unit)
  /-- The actual native and pullback metric forms agree at the same point. -/
  sourceForms : ∀ unit lower upper, (source.data unit lower upper).form = (pullback.data unit lower upper).form
  /-- Their actual first metric jets agree in each coordinate direction. -/
  sourceFirsts : ∀ unit lower upper direction,
    (source.data unit lower upper).first.get direction = (pullback.data unit lower upper).first.get direction

set_option genInjectivity false in
/-- Definedness and positivity of the target, native and pullback determinant densities along the unit interval. -/
structure ChartedDensityData {metric : Field} {parameter : Rational}
    (chart : ChartedPullback metric parameter)
    {sourceStart sourceStop targetStart targetStop : Rational} {unitMap : Rational → Rational}
    (pointData : ChartedMapPoints chart sourceStart sourceStop targetStart targetStop unitMap)
    (targetDensity sourceDensity : RationalFunction 2) where
  /-- The original target density is defined at every actual transition image. -/
  targetDefined : ∀ unit lower upper,
    targetDensity.Defined (Point.environment (pointData.mapData unit lower upper).image)
  /-- The original native density is defined at every actual source point. -/
  sourceDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceDensity.Defined (Point.environment (pointData.points unit))
  /-- The retained pullback density excludes its denominator at every actual source point. -/
  pullbackDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    chart.pullbackDensity.Defined (Point.environment (pointData.points unit))
  /-- The original target density is positive at every actual transition image. -/
  targetPositive : ∀ unit lower upper,
    0 < targetDensity.eval (Point.environment (pointData.mapData unit lower upper).image)
  /-- The original native density is positive at every actual source point. -/
  sourcePositive : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    0 < sourceDensity.eval (Point.environment (pointData.points unit))
  /-- The retained pullback density is positive at each actual source point. -/
  pullbackPositive : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    0 < chart.pullbackDensity.eval (Point.environment (pointData.points unit))

section

variable {metric : Field} {parameter : Rational} {chart : ChartedPullback metric parameter}
  {sourceCurve targetCurve : RationalCurve}

set_option genInjectivity false in
/-- Speed reparameterization, curve domains, point readbacks and first and second charted jet chain rules. -/
structure ChartedCurveJets
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
    (targetAcceleration : targetDifferential.tangentCurve.Differential)
    {sourceStart sourceStop targetStart targetStop : Rational} {unitMap : Rational → Rational}
    (pointData : ChartedMapPoints chart sourceStart sourceStop targetStart targetStop unitMap)
    (unitTangent : Rational → Rational) where
  /-- The original change of speed between the two retained curve parameters. -/
  speeds : Rational → Rational
  /-- Its genuine derivative in the source curve parameter. -/
  speedDerivatives : Rational → Rational
  /-- The original speed excludes zero throughout the retained interval. -/
  speedNonzero : ∀ unit, 0 ≤ unit → unit ≤ 1 → speeds unit ≠ 0
  /-- The two original signed interval widths satisfy the speed-change relation. -/
  widths : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    speeds unit * (targetStop - targetStart) = unitTangent unit * (sourceStop - sourceStart)
  /-- The original source curve excludes its denominator at the mapped parameter. -/
  sourceDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceCurve.denominatorAt (pointData.sourceTimes unit) ≠ 0
  /-- The original target curve excludes its denominator at the forward parameter. -/
  targetDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → targetCurve.denominatorAt (pointData.targetTimes unit) ≠ 0
  /-- The actual source curve reads the same retained source point. -/
  sourcePoint : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    (⟨(sourceCurve.point (pointData.sourceTimes unit)).re,
      (sourceCurve.point (pointData.sourceTimes unit)).im⟩ : Point Rational) = pointData.points unit
  /-- The actual target curve reads the same retained transition image. -/
  targetPoint : ∀ unit lower upper,
    (⟨(targetCurve.point (pointData.targetTimes unit)).re,
      (targetCurve.point (pointData.targetTimes unit)).im⟩ : Point Rational) =
      (pointData.mapData unit lower upper).image
  /-- The original first curve jets obey the actual chart and speed change. -/
  velocities : ∀ unit lower upper,
    (⟨(targetDifferential.tangent (pointData.targetTimes unit)).re,
      (targetDifferential.tangent (pointData.targetTimes unit)).im⟩ : Point Rational) =
      transform (pointData.mapData unit lower upper).jacobian
        ⟨speeds unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).re,
          speeds unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).im⟩
  /-- The original second curve jets obey the full chart and varying-speed chain rule. -/
  accelerations : ∀ unit lower upper,
    (⟨(targetAcceleration.tangent (pointData.targetTimes unit)).re,
      (targetAcceleration.tangent (pointData.targetTimes unit)).im⟩ : Point Rational) =
      (pointData.mapData unit lower upper).pushforwardDerivative
        ⟨speeds unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).re,
          speeds unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).im⟩
        ⟨speeds unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).re,
          speeds unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).im⟩
        ⟨speeds unit * speeds unit * (sourceAcceleration.tangent (pointData.sourceTimes unit)).re +
            speedDerivatives unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).re,
          speeds unit * speeds unit * (sourceAcceleration.tangent (pointData.sourceTimes unit)).im +
            speedDerivatives unit * (sourceDifferential.tangent (pointData.sourceTimes unit)).im⟩

end

section

variable {metric nativeMetric : Field} (parameter : Rational)
  (targetDensity sourceDensity : RationalFunction 2)
  (targetPartials : Field.Expressions metric) (sourcePartials : Field.Expressions nativeMetric)

set_option genInjectivity false in
/-- Retained chart pullback, pointwise metric caches, positive densities and curve jets for two arcs.

The original metric, partial bank, density, curve, acceleration, interval
and unit-clock owners are indices. The five sub-records separate the chart
pullback, pointwise map differentials, target/native/pullback metric
caches, density positivity witnesses and first/second curve jets.
-/
structure ChartedTransport
    {sourceCurve targetCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
    (targetAcceleration : targetDifferential.tangentCurve.Differential)
    (sourceStart sourceStop targetStart targetStop : Rational)
    (unitMap : Rational → Rational := fun unit => 1 - unit)
    (unitTangent : Rational → Rational := fun _ => -1) where
  /-- The chart transition map, its partial bank and its pulled-back metric and density owners. -/
  chart : ChartedPullback metric parameter
  /-- The parameterized curve times, base points and orientation-preserving chart differentials. -/
  pointData : ChartedMapPoints chart sourceStart sourceStop targetStart targetStop unitMap
  /-- The pointwise target, native and pullback metric differentials, connections and jet agreement. -/
  metricData : ChartedMetricData chart targetPartials sourcePartials pointData
  /-- Definedness and positivity of the target, native and pullback determinant densities. -/
  densityData : ChartedDensityData chart pointData targetDensity sourceDensity
  /-- The speed reparameterization, curve domains, point readbacks and first/second jet chain rules. -/
  curveJets : ChartedCurveJets sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    pointData unitTangent

end

section

variable {metric nativeMetric : Field} {parameter : Rational}
  {targetDensity sourceDensity : RationalFunction 2}
  {targetPartials : Field.Expressions metric} {sourcePartials : Field.Expressions nativeMetric}
  (targetExpressions : Expressions metric targetPartials)
  (sourceExpressions : Expressions nativeMetric sourcePartials)
  (targetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity)
  (sourceFactor : Field.DeterminantFactor.Factorization nativeMetric parameter sourceDensity)

set_option genInjectivity false in
/-- Retained charted reverse jets and admissions for two original intrinsic source programmes.

The original programme, curve, acceleration, metric and density owners are
indices. The data retain an actual chart pullback, independent native and
pullback pointwise metric caches, signed interval reversal and genuine first
and second curve jets. These inputs derive source cancellation; no zero
comparison is stored. Complete observations remain supplied operands.
-/
structure ChartedReversal
    {sourceCurve targetCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
    (targetAcceleration : targetDifferential.tangentCurve.Differential)
    (sourceStart sourceStop targetStart targetStop : Rational)
    (sourceProgram targetProgram : RefinementProgram)
    (unitMap : Rational → Rational := fun unit => 1 - unit)
    (unitTangent : Rational → Rational := fun _ => -1) where
  /-- The retained chart pullback, pointwise metric caches, densities and curve jets. -/
  transport : ChartedTransport parameter targetDensity sourceDensity targetPartials sourcePartials
    sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    sourceStart sourceStop targetStart targetStop unitMap unitTangent
  /-- The original source programme admits its actual native intrinsic coefficient. -/
  sourceAdmitted : sourceProgram.Admits
    (Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
      sourceStart sourceStop)
  /-- The original target programme admits its actual intrinsic coefficient. -/
  targetAdmitted : targetProgram.Admits
    (Geodesic.curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
      targetStart targetStop)

end

section Charted

variable {metric nativeMetric : Field} {parameter : Rational}
  {targetDensity sourceDensity : RationalFunction 2}
  {targetPartials : Field.Expressions metric} {sourcePartials : Field.Expressions nativeMetric}
  {targetExpressions : Expressions metric targetPartials} {sourceExpressions : Expressions nativeMetric sourcePartials}
  {targetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity}
  {sourceFactor : Field.DeterminantFactor.Factorization nativeMetric parameter sourceDensity}
  {sourceCurve targetCurve : RationalCurve}
  {sourceDifferential : sourceCurve.Differential} {targetDifferential : targetCurve.Differential}
  {sourceAcceleration : sourceDifferential.tangentCurve.Differential}
  {targetAcceleration : targetDifferential.tangentCurve.Differential}
  {sourceStart sourceStop targetStart targetStop : Rational}

/-- The intrinsic coefficients follow the same signed parameter derivative under chart transport. -/
private theorem parameterized_coefficient {unitMap unitTangent : Rational → Rational}
    (transport : ChartedTransport parameter targetDensity sourceDensity targetPartials sourcePartials
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop unitMap unitTangent)
    (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
    Geodesic.curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
        targetStart targetStop unit =
      Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
          sourceStart sourceStop (unitMap unit) * (⟨unitTangent unit, 0⟩ : Canonical) := by
  have chartPositive : 0 < (1 : Rational) * (transport.pointData.mapData unit lower upper).factor := by
    rewrite [Fraction.Field.one_mul]
    exact transport.pointData.orientation unit lower upper
  have actual := Geodesic.curveExpression_transport transport.chart.pullback
    (transport.pointData.mapData unit lower upper)
    (transport.metricData.target.connections unit lower upper)
    (transport.metricData.pullback.connections unit lower upper) 1 (by decide) chartPositive
    targetExpressions transport.chart.pullbackExpressions
    (transport.metricData.target.retained unit lower upper)
    (transport.metricData.pullback.retained unit lower upper)
    targetFactor transport.chart.pullbackFactor
    (transport.densityData.targetDefined unit lower upper)
    (transport.densityData.pullbackDefined unit lower upper)
    (transport.densityData.targetPositive unit lower upper)
    (transport.densityData.pullbackPositive unit lower upper)
    sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    sourceStart sourceStop targetStart targetStop (unitMap unit) unit
    (transport.pointData.sourceTimes unit) (transport.pointData.targetTimes unit)
    (transport.pointData.sourceTimeOriginal unit) (transport.pointData.targetTimeOriginal unit)
    (transport.curveJets.speeds unit) (transport.curveJets.speedDerivatives unit) (unitTangent unit)
    (transport.curveJets.speedNonzero unit lower upper) (transport.curveJets.widths unit lower upper)
    (transport.curveJets.sourceDefinedCurve unit lower upper)
    (transport.curveJets.targetDefinedCurve unit lower upper)
    (transport.curveJets.sourcePoint unit lower upper)
    (transport.curveJets.targetPoint unit lower upper)
    (transport.curveJets.velocities unit lower upper)
    (transport.curveJets.accelerations unit lower upper)
  have native := Geodesic.curveExpression_eq_of_metric sourceExpressions transport.chart.pullbackExpressions
    (transport.metricData.source.retained unit lower upper)
    (transport.metricData.pullback.retained unit lower upper)
    (transport.metricData.source.connections unit lower upper)
    (transport.metricData.pullback.connections unit lower upper) sourceFactor transport.chart.pullbackFactor
    (transport.metricData.sourceForms unit lower upper)
    (transport.metricData.sourceFirsts unit lower upper)
    (transport.densityData.sourceDefined unit lower upper)
    (transport.densityData.pullbackDefined unit lower upper)
    (transport.densityData.sourcePositive unit lower upper)
    (transport.densityData.pullbackPositive unit lower upper)
    sourceDifferential sourceAcceleration sourceStart sourceStop (unitMap unit)
    (transport.pointData.sourceTimes unit)
    (transport.pointData.sourceTimeOriginal unit) (transport.curveJets.sourcePoint unit lower upper)
  rewrite [← native] at actual
  have scalar (speed : Rational) (value : Canonical) :
      (⟨(1 : Rational) * speed, 0⟩ : Canonical) * value = value * (⟨speed, 0⟩ : Canonical) := by
    apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1
  exact actual.trans (scalar _ _)

/-- Genuine reversed charted jets cancel the same two independently admitted intrinsic source observations.

The original native and pullback metric caches remain distinct. Their
actual values and first jets identify the positive density and intrinsic
reading. Original curves, acceleration caches, signed intervals and
positive chart Jacobians then derive complementary-parameter
coefficient reversal. Both complete supplied observations retain their
actual outputs and geometric streams. The original finite polynomial FTC
comparison pays cancellation; no output, endpoint-only, winding or source
balance is assumed and no programme or observation is reconstructed.
-/
def reverse_zero
    (transport : ChartedTransport parameter targetDensity sourceDensity targetPartials sourcePartials
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop)
    (sourceProgram targetProgram : RefinementProgram)
    (sourceAdmitted : sourceProgram.Admits
      (Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
        sourceStart sourceStop))
    (targetAdmitted : targetProgram.Admits
      (Geodesic.curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
        targetStart targetStop))
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  sourceAdmitted.reverse_output_zero_ofObservations targetAdmitted (fun unit lower upper => by
    have actual := parameterized_coefficient (targetExpressions := targetExpressions)
      (sourceExpressions := sourceExpressions) (targetFactor := targetFactor)
      (sourceFactor := sourceFactor) transport unit lower upper
    have sign (value : Canonical) : value * (⟨(-1 : Rational), 0⟩ : Canonical) = -value := by
      apply Basic.ext <;>
        dsimp only [Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im] <;> ring1
    exact actual.trans (sign _))
    sourceObservation.output targetObservation.output sourceObservation.geometric targetObservation.geometric
    sourceObservation.output_original targetObservation.output_original
    sourceObservation.geometric_original targetObservation.geometric_original

/-- Actual descending chart jets cancel the same two admitted intrinsic source observations.

The original source unit follows the supplied descending parameter map.
Its exchanged endpoints, true signed tangent and finite Taylor payments
transport the source programme's original primitive. The two independent
metric jets and complete observations retain their original owners.
-/
def reverse_parameterized_zero {unitMap unitTangent : Rational → Rational}
    (transport : ChartedTransport parameter targetDensity sourceDensity targetPartials sourcePartials
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop unitMap unitTangent)
    (sourceProgram targetProgram : RefinementProgram)
    (sourceAdmitted : sourceProgram.Admits
      (Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
        sourceStart sourceStop))
    (targetAdmitted : targetProgram.Admits
      (Geodesic.curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
        targetStart targetStop))
    (initial : unitMap 0 = 1) (terminal : unitMap 1 = 0)
    (inside : ∀ unit, 0 ≤ unit → unit ≤ 1 → 0 ≤ unitMap unit ∧ unitMap unit ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ unit, 0 ≤ unit → unit ≤ 1 → unitTangent unit ^ 2 ≤ tangentBound)
    (displacement : ∀ first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMap first - unitMap last) ^ 2 ≤ displacementBound * (first - last) ^ 2)
    (remainder : ∀ first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMap first - unitMap last - unitTangent last * (first - last)) ^ 2 ≤
        remainderBound * (first - last) ^ 4)
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  sourceAdmitted.reversed_reparameterization_output_zero_ofObservations targetAdmitted unitMap unitTangent
    initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder
    (parameterized_coefficient (targetExpressions := targetExpressions) (sourceExpressions := sourceExpressions)
      (targetFactor := targetFactor) (sourceFactor := sourceFactor) transport)
    sourceObservation targetObservation

namespace ChartedReversal

variable {sourceProgram targetProgram : RefinementProgram}

/-- Derive zero for the two original complete observations from their retained charted reverse jets.

Only the original reverse-source operation is invoked. The supplied output
and geometric caches are consumed directly, without rebuilding either
programme, observation or any retained pointwise geometric data.
-/
def zero (input : ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
    sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    sourceStart sourceStop targetStart targetStop sourceProgram targetProgram)
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  reverse_zero input.transport sourceProgram targetProgram input.sourceAdmitted input.targetAdmitted
    sourceObservation targetObservation

/-- Genuine descending unit parameters cancel the original admitted source observations.

All original chart, metric and curve jet caches are adopted from the
same retained input. The exchanged endpoints and finite Taylor payments
belong to its actual unit map and signed tangent; no output comparison
or replacement source programme is supplied.
-/
def parameterized_zero (unitMap unitTangent : Rational → Rational)
    (input : ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop sourceProgram targetProgram unitMap unitTangent)
    (initial : unitMap 0 = 1) (terminal : unitMap 1 = 0)
    (inside : ∀ unit, 0 ≤ unit → unit ≤ 1 → 0 ≤ unitMap unit ∧ unitMap unit ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ unit, 0 ≤ unit → unit ≤ 1 → unitTangent unit ^ 2 ≤ tangentBound)
    (displacement : ∀ first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMap first - unitMap last) ^ 2 ≤ displacementBound * (first - last) ^ 2)
    (remainder : ∀ first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMap first - unitMap last - unitTangent last * (first - last)) ^ 2 ≤
        remainderBound * (first - last) ^ 4)
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  reverse_parameterized_zero input.transport sourceProgram targetProgram
    input.sourceAdmitted input.targetAdmitted initial terminal inside tangentBound displacementBound remainderBound
    tangentNonnegative remainderNonnegative tangent_le displacement remainder sourceObservation targetObservation

/-- Compare two forward directed arcs through their actual chart and endpoint-preserving clock.

The endpoints, first-order clock bounds and retained metric and curve jets
compare the two original coefficient programs and complete observations.
-/
def parameterized_equivalent {unitMap unitTangent : Rational → Rational}
    (input : ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop sourceProgram targetProgram unitMap unitTangent)
    (initial : unitMap 0 = 0) (terminal : unitMap 1 = 1)
    (inside : ∀ unit, 0 ≤ unit → unit ≤ 1 → 0 ≤ unitMap unit ∧ unitMap unit ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ unit, 0 ≤ unit → unit ≤ 1 → unitTangent unit ^ 2 ≤ tangentBound)
    (displacement : ∀ first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMap first - unitMap last) ^ 2 ≤ displacementBound * (first - last) ^ 2)
    (remainder : ∀ first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMap first - unitMap last - unitTangent last * (first - last)) ^ 2 ≤
        remainderBound * (first - last) ^ 4)
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    Equivalence.NamedEquivalent sourceObservation.output.name targetObservation.output.name :=
  input.sourceAdmitted.reparameterization_output_equivalent_ofObservations input.targetAdmitted unitMap unitTangent
    initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder
    (parameterized_coefficient (targetExpressions := targetExpressions) (sourceExpressions := sourceExpressions)
      (targetFactor := targetFactor) (sourceFactor := sourceFactor) input.transport)
    sourceObservation targetObservation

/-- Adopt a separately admitted source programme while retaining the original charted reversal.

The parent is returned with its defining equality. The new view reuses its
map, differential and jet caches; only the source programme admission changes.
-/
def withSource {unitMap unitTangent : Rational → Rational}
    (input : ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop sourceProgram targetProgram unitMap unitTangent)
    (replacement : RefinementProgram)
    (admitted : replacement.Admits
      (Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
        sourceStart sourceStop)) :
    (_retained : {value : ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop sourceProgram targetProgram unitMap unitTangent // value = input}) ×
    ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop replacement targetProgram unitMap unitTangent :=
  ⟨⟨input, rfl⟩, { transport := input.transport, sourceAdmitted := admitted, targetAdmitted := input.targetAdmitted }⟩

/-- Source-programme adoption preserves the original parent and its complete pointwise geometry caches. -/
theorem withSource_original {unitMap unitTangent : Rational → Rational}
    (input : ChartedReversal targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop sourceProgram targetProgram unitMap unitTangent)
    (replacement : RefinementProgram)
    (admitted : replacement.Admits
      (Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
        sourceStart sourceStop)) :
    (input.withSource replacement admitted).1.val = input ∧
      (input.withSource replacement admitted).2.transport = input.transport :=
  ⟨rfl, rfl⟩

end ChartedReversal

end Charted

end Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

end
