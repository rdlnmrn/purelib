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

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
variable {expressions : Expressions (Field.conformal coefficient) partials}
variable {curvature : Curvature.Expressions expressions}
variable {factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient}
variable {curve tangentCurve : RationalCurve} (source : curve.Differential)
variable (tangent : RationalCurve.Turning.Prepared tangentCurve 0 1)
variable (original : tangentCurve = source.tangentCurve)
variable (metricAdmitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
  (Field.conformal coefficient).Admitted ⟨(curve.point time).re, (curve.point time).im⟩)
variable (data : ∀ time lower upper, Field.Differential (Field.conformal coefficient) _
  (metricAdmitted time lower upper))
variable (retained : ∀ time lower upper, (data time lower upper).expressions = partials)
variable (connections : ∀ time lower upper, Connection (data time lower upper))
variable (differentials : ∀ time lower upper,
  Differential expressions (data time lower upper) (retained time lower upper) (connections time lower upper))
variable (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
variable (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → source.tangent time ≠ 0)
variable (scaled : Scaled curvature factor.factorization)

include metricAdmitted data retained connections differentials defined nonzero in
/-- A proved zero ordinary tangent coefficient lets the same connection program admit genuine geodesic curvature.

The original metric/curve domains, genuine pointwise connection differential
and actual nonzero tangent derive the decomposition. Only its ordinary
coefficient is specialized to zero; no program or output equality is assumed.
-/
theorem admitted_of_ordinary_zero (program : RefinementProgram)
    (admitted : program.Admits (RationalForm.coefficient scaled.forms curve source))
    (ordinaryZero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → tangent.turningCoefficient 1 time = 0) :
    program.Admits (Geodesic.curveCoefficient factor expressions source tangent original) := by
  apply admitted.congr
  intro time lower upper
  have actual := Geodesic.curve_decomposition (factor := factor) source tangent original time
    (differentials time lower upper) scaled (defined time lower upper) (nonzero time lower upper)
  rewrite [ordinaryZero time lower upper, Purelib.Data.Gaussian.Basic.zero_add] at actual
  exact actual.symm

include metricAdmitted data retained connections differentials defined nonzero in
/-- Genuine independent source admissions derive geodesic output as ordinary turning plus original connection output.

The differential identity is derived from the supplied original metric and
connection families. All three independently admitted programs and their
actual output observations are retained; finite polynomial FTC pays the
comparison, with no source balance or period reading premise.
-/
def addition (geodesicProgram ordinaryProgram connectionProgram : RefinementProgram)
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
      (differentials time lower upper) scaled (defined time lower upper) (nonzero time lower upper))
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
    addition (sources item) (tangents item) (originals item) (metricDomains item) (pointData item)
        (partialsRetained item) (pointConnections item) (pointDifferentials item) (domains item) (nonzeros item)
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

section Addition

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Expressions metric partials} {curvature : Curvature.Expressions expressions}
variable {parameter : Rational} {density : RationalFunction 2}
variable (factor : Field.DeterminantFactor.Factorization metric parameter density)
variable {curve imageCurve : RationalCurve} (source : curve.Differential)
variable (acceleration : source.tangentCurve.Differential) {start stop : Rational}
variable (image : Prepared imageCurve start stop) (points : Rational → Point Rational)
variable (pointOriginal : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  (⟨(curve.point (start + (stop - start) * unit)).re,
    (curve.point (start + (stop - start) * unit)).im⟩ : Point Rational) = points unit)
variable (domains : ∀ unit, 0 ≤ unit → unit ≤ 1 → curve.denominatorAt (start + (stop - start) * unit) ≠ 0)
variable (imageDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → imageCurve.denominatorAt (start + (stop - start) * unit) ≠ 0)
variable (nonzero : ∀ unit, 0 ≤ unit → unit ≤ 1 → source.tangent (start + (stop - start) * unit) ≠ 0)
variable (metricDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → metric.Admitted (points unit))
variable (data : ∀ unit lower upper, Field.Differential metric (points unit) (metricDomains unit lower upper))
variable (retained : ∀ unit lower upper, (data unit lower upper).expressions = partials)
variable (connections : ∀ unit lower upper, Connection (data unit lower upper))
variable (differentials : ∀ unit lower upper, Differential expressions (data unit lower upper)
  (retained unit lower upper) (connections unit lower upper))
variable (changes : ∀ unit lower upper, Pair.ParameterMap Rational (data unit lower upper).form.determinant parameter)
variable (frames : ∀ unit lower upper,
  Gram.Frame (data unit lower upper).form (changes unit lower upper) (⟨1, 0⟩ : Point Rational))
variable (parameterOriginal : ∀ unit lower upper,
  (changes unit lower upper).factor = density.eval (Point.environment (points unit)))
variable (positions : ∀ unit lower upper, PositionEquation source image (frames unit lower upper) unit)
variable (tangents : ∀ unit lower upper,
  TangentEquation source acceleration image (connections unit lower upper) (frames unit lower upper) unit)
variable (scaled : Scaled curvature factor)

include pointOriginal domains imageDomains nonzero metricDomains data retained connections differentials
include changes frames parameterOriginal positions tangents

/-- Three complete original observations receive their genuine general-metric framed-source addition.

Actual curve and acceleration Differentials, the independent image jet,
local metric and connection caches and the original density parameter
derive the integrand identity. The signed source interval is retained.
All three programmes and complete observations remain the supplied owners;
no intrinsic-zero, period or source-balance equation is an input.
-/
def addition (intrinsicProgram angularProgram connectionProgram : RefinementProgram)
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
        (start + (stop - start) * unit) rfl (points unit) (pointOriginal unit lower upper)
        (differentials unit lower upper) scaled (frames unit lower upper) (parameterOriginal unit lower upper)
        (domains unit lower upper) (imageDomains unit lower upper) (nonzero unit lower upper)
        (positions unit lower upper) (tangents unit lower upper)
      dsimp only [Geodesic.curveExpression]
      rewrite [pointOriginal unit lower upper]
      exact actual) intrinsicObservation angularObservation connectionObservation

end Addition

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
    addition (factors item) (sources item) (accelerations item) (images item) (points item)
      (pointOriginal item) (domains item) (imageDomains item) (nonzeros item) (metricDomains item)
      (pointData item) (partialsRetained item) (connections item) (differentials item) (changes item)
      (frames item) (parameterOriginal item) (positions item) (tangents item) (scaled item)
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

section Reversal

variable {metric nativeMetric : Field} {map : Point.RationalMap} {mapExpressions : Point.RationalMap.Expressions map}
variable {parameter : Rational} {targetDensity sourceDensity pullbackDensity : RationalFunction 2}
variable (pullback : Field.Pullback metric mapExpressions)
variable {targetPartials : Field.Expressions metric} {sourcePartials : Field.Expressions nativeMetric}
variable {pullbackPartials : Field.Expressions pullback.source}
variable (targetExpressions : Expressions metric targetPartials)
variable (sourceExpressions : Expressions nativeMetric sourcePartials)
variable (pullbackExpressions : Expressions pullback.source pullbackPartials)
variable (targetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity)
variable (sourceFactor : Field.DeterminantFactor.Factorization nativeMetric parameter sourceDensity)
variable (pullbackFactor : Field.DeterminantFactor.Factorization pullback.source parameter pullbackDensity)
variable {sourceCurve targetCurve : RationalCurve}
variable (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
variable (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
variable (targetAcceleration : targetDifferential.tangentCurve.Differential)
variable (sourceStart sourceStop targetStart targetStop : Rational)
variable (sourceTimes targetTimes : Rational → Rational) (points : Rational → Point Rational)
variable (sourceTimeOriginal : ∀ unit, sourceStart + (sourceStop - sourceStart) * (1 - unit) = sourceTimes unit)
variable (targetTimeOriginal : ∀ unit, targetStart + (targetStop - targetStart) * unit = targetTimes unit)
variable (mapDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → mapExpressions.Admitted (points unit))
variable (mapData : ∀ unit lower upper,
  Point.RationalMap.Differential mapExpressions (points unit) (mapDomains unit lower upper))
variable (targetDomains : ∀ unit lower upper, metric.Admitted (mapData unit lower upper).image)
variable (sourceDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → nativeMetric.Admitted (points unit))
variable (targetData : ∀ unit lower upper,
  Field.Differential metric (mapData unit lower upper).image (targetDomains unit lower upper))
variable (sourceData : ∀ unit lower upper,
  Field.Differential nativeMetric (points unit) (sourceDomains unit lower upper))
variable (pullbackDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → pullback.source.Admitted (points unit))
variable (pullbackData : ∀ unit lower upper,
  Field.Differential pullback.source (points unit) (pullbackDomains unit lower upper))
variable (pullbackConnections : ∀ unit lower upper, Connection (pullbackData unit lower upper))
variable (pullbackRetained : ∀ unit lower upper, (pullbackData unit lower upper).expressions = pullbackPartials)
variable (sourceForms : ∀ unit lower upper, (sourceData unit lower upper).form = (pullbackData unit lower upper).form)
variable (sourceFirsts : ∀ unit lower upper direction,
  (sourceData unit lower upper).first.get direction = (pullbackData unit lower upper).first.get direction)
variable (pullbackDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → pullbackDensity.Defined (Point.environment (points unit)))
variable (pullbackPositive : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  0 < pullbackDensity.eval (Point.environment (points unit)))
variable (targetConnections : ∀ unit lower upper, Connection (targetData unit lower upper))
variable (sourceConnections : ∀ unit lower upper, Connection (sourceData unit lower upper))
variable (targetRetained : ∀ unit lower upper, (targetData unit lower upper).expressions = targetPartials)
variable (sourceRetained : ∀ unit lower upper, (sourceData unit lower upper).expressions = sourcePartials)
variable (targetDefined : ∀ unit lower upper,
  targetDensity.Defined (Point.environment (mapData unit lower upper).image))
variable (sourceDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceDensity.Defined (Point.environment (points unit)))
variable (targetPositive : ∀ unit lower upper,
  0 < targetDensity.eval (Point.environment (mapData unit lower upper).image))
variable (sourcePositive : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  0 < sourceDensity.eval (Point.environment (points unit)))
variable (orientation : ∀ unit lower upper, 0 < (mapData unit lower upper).factor)
variable (speeds speedDerivatives : Rational → Rational)
variable (speedNonzero : ∀ unit, 0 ≤ unit → unit ≤ 1 → speeds unit ≠ 0)
variable (widths : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  speeds unit * (targetStop - targetStart) = (-1) * (sourceStop - sourceStart))
variable (sourceDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceCurve.denominatorAt (sourceTimes unit) ≠ 0)
variable (targetDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → targetCurve.denominatorAt (targetTimes unit) ≠ 0)
variable (sourcePoint : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  (⟨(sourceCurve.point (sourceTimes unit)).re, (sourceCurve.point (sourceTimes unit)).im⟩ : Point Rational) =
    points unit)
variable (targetPoint : ∀ unit lower upper,
  (⟨(targetCurve.point (targetTimes unit)).re, (targetCurve.point (targetTimes unit)).im⟩ : Point Rational) =
    (mapData unit lower upper).image)
variable (velocities : ∀ unit lower upper,
  (⟨(targetDifferential.tangent (targetTimes unit)).re,
    (targetDifferential.tangent (targetTimes unit)).im⟩ : Point Rational) =
    transform (mapData unit lower upper).jacobian
      ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩)
variable (accelerations : ∀ unit lower upper,
  (⟨(targetAcceleration.tangent (targetTimes unit)).re,
    (targetAcceleration.tangent (targetTimes unit)).im⟩ : Point Rational) =
    (mapData unit lower upper).pushforwardDerivative
      ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
      ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
      ⟨speeds unit * speeds unit * (sourceAcceleration.tangent (sourceTimes unit)).re +
          speedDerivatives unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * speeds unit * (sourceAcceleration.tangent (sourceTimes unit)).im +
          speedDerivatives unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩)

include sourceTimeOriginal targetTimeOriginal mapDomains mapData targetDomains sourceDomains targetData sourceData
include targetConnections sourceConnections targetRetained sourceRetained targetDefined sourceDefined
include pullbackExpressions pullbackFactor pullbackDomains pullbackData pullbackConnections pullbackRetained
include sourceForms sourceFirsts pullbackDefined pullbackPositive
include targetPositive sourcePositive orientation speeds speedDerivatives speedNonzero widths
include sourceDefinedCurve targetDefinedCurve sourcePoint targetPoint velocities accelerations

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
def reverse_zero (sourceProgram targetProgram : RefinementProgram)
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
    have chartPositive : 0 < (1 : Rational) * (mapData unit lower upper).factor := by
      rewrite [Fraction.Field.one_mul]
      exact orientation unit lower upper
    have actual := Geodesic.curveExpression_transport pullback (mapData unit lower upper)
      (targetConnections unit lower upper) (pullbackConnections unit lower upper) 1 (by decide) chartPositive
      targetExpressions pullbackExpressions (targetRetained unit lower upper) (pullbackRetained unit lower upper)
      targetFactor pullbackFactor (targetDefined unit lower upper) (pullbackDefined unit lower upper)
      (targetPositive unit lower upper) (pullbackPositive unit lower upper)
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop (1 - unit) unit (sourceTimes unit) (targetTimes unit)
      (sourceTimeOriginal unit) (targetTimeOriginal unit) (speeds unit) (speedDerivatives unit) (-1)
      (speedNonzero unit lower upper) (widths unit lower upper)
      (sourceDefinedCurve unit lower upper) (targetDefinedCurve unit lower upper)
      (sourcePoint unit lower upper) (targetPoint unit lower upper)
      (velocities unit lower upper) (accelerations unit lower upper)
    have native := Geodesic.curveExpression_eq_of_metric sourceExpressions pullbackExpressions
      (sourceRetained unit lower upper) (pullbackRetained unit lower upper)
      (sourceConnections unit lower upper) (pullbackConnections unit lower upper) sourceFactor pullbackFactor
      (sourceForms unit lower upper) (sourceFirsts unit lower upper)
      (sourceDefined unit lower upper) (pullbackDefined unit lower upper)
      (sourcePositive unit lower upper) (pullbackPositive unit lower upper)
      sourceDifferential sourceAcceleration sourceStart sourceStop (1 - unit) (sourceTimes unit)
      (sourceTimeOriginal unit) (sourcePoint unit lower upper)
    rewrite [← native] at actual
    have sign (value : Canonical) : (⟨(1 : Rational) * (-1), 0⟩ : Canonical) * value = -value := by
      apply Basic.ext <;>
        dsimp only [Basic.mul_re, Basic.mul_im,
          Basic.neg_re, Basic.neg_im] <;> ring1
    exact actual.trans (sign _))
    sourceObservation.output targetObservation.output sourceObservation.geometric targetObservation.geometric
    sourceObservation.output_original targetObservation.output_original
    sourceObservation.geometric_original targetObservation.geometric_original

end Reversal

section Reparameterization

variable {metric nativeMetric : Field} {map : Point.RationalMap} {mapExpressions : Point.RationalMap.Expressions map}
variable {parameter : Rational} {targetDensity sourceDensity pullbackDensity : RationalFunction 2}
variable (pullback : Field.Pullback metric mapExpressions)
variable {targetPartials : Field.Expressions metric} {sourcePartials : Field.Expressions nativeMetric}
variable {pullbackPartials : Field.Expressions pullback.source}
variable (targetExpressions : Expressions metric targetPartials)
variable (sourceExpressions : Expressions nativeMetric sourcePartials)
variable (pullbackExpressions : Expressions pullback.source pullbackPartials)
variable (targetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity)
variable (sourceFactor : Field.DeterminantFactor.Factorization nativeMetric parameter sourceDensity)
variable (pullbackFactor : Field.DeterminantFactor.Factorization pullback.source parameter pullbackDensity)
variable {sourceCurve targetCurve : RationalCurve}
variable (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
variable (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
variable (targetAcceleration : targetDifferential.tangentCurve.Differential)
variable (sourceStart sourceStop targetStart targetStop : Rational)
variable (unitMap unitTangent : Rational → Rational)
variable (sourceTimes targetTimes : Rational → Rational) (points : Rational → Point Rational)
variable (sourceTimeOriginal : ∀ unit, sourceStart + (sourceStop - sourceStart) * unitMap unit = sourceTimes unit)
variable (targetTimeOriginal : ∀ unit, targetStart + (targetStop - targetStart) * unit = targetTimes unit)
variable (mapDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → mapExpressions.Admitted (points unit))
variable (mapData : ∀ unit lower upper,
  Point.RationalMap.Differential mapExpressions (points unit) (mapDomains unit lower upper))
variable (targetDomains : ∀ unit lower upper, metric.Admitted (mapData unit lower upper).image)
variable (sourceDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → nativeMetric.Admitted (points unit))
variable (targetData : ∀ unit lower upper,
  Field.Differential metric (mapData unit lower upper).image (targetDomains unit lower upper))
variable (sourceData : ∀ unit lower upper,
  Field.Differential nativeMetric (points unit) (sourceDomains unit lower upper))
variable (pullbackDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → pullback.source.Admitted (points unit))
variable (pullbackData : ∀ unit lower upper,
  Field.Differential pullback.source (points unit) (pullbackDomains unit lower upper))
variable (pullbackConnections : ∀ unit lower upper, Connection (pullbackData unit lower upper))
variable (pullbackRetained : ∀ unit lower upper, (pullbackData unit lower upper).expressions = pullbackPartials)
variable (sourceForms : ∀ unit lower upper, (sourceData unit lower upper).form = (pullbackData unit lower upper).form)
variable (sourceFirsts : ∀ unit lower upper direction,
  (sourceData unit lower upper).first.get direction = (pullbackData unit lower upper).first.get direction)
variable (pullbackDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → pullbackDensity.Defined (Point.environment (points unit)))
variable (pullbackPositive : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  0 < pullbackDensity.eval (Point.environment (points unit)))
variable (targetConnections : ∀ unit lower upper, Connection (targetData unit lower upper))
variable (sourceConnections : ∀ unit lower upper, Connection (sourceData unit lower upper))
variable (targetRetained : ∀ unit lower upper, (targetData unit lower upper).expressions = targetPartials)
variable (sourceRetained : ∀ unit lower upper, (sourceData unit lower upper).expressions = sourcePartials)
variable (targetDefined : ∀ unit lower upper,
  targetDensity.Defined (Point.environment (mapData unit lower upper).image))
variable (sourceDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceDensity.Defined (Point.environment (points unit)))
variable (targetPositive : ∀ unit lower upper,
  0 < targetDensity.eval (Point.environment (mapData unit lower upper).image))
variable (sourcePositive : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  0 < sourceDensity.eval (Point.environment (points unit)))
variable (orientation : ∀ unit lower upper, 0 < (mapData unit lower upper).factor)
variable (speeds speedDerivatives : Rational → Rational)
variable (speedNonzero : ∀ unit, 0 ≤ unit → unit ≤ 1 → speeds unit ≠ 0)
variable (widths : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  speeds unit * (targetStop - targetStart) = unitTangent unit * (sourceStop - sourceStart))
variable (sourceDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceCurve.denominatorAt (sourceTimes unit) ≠ 0)
variable (targetDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → targetCurve.denominatorAt (targetTimes unit) ≠ 0)
variable (sourcePoint : ∀ unit, 0 ≤ unit → unit ≤ 1 →
  (⟨(sourceCurve.point (sourceTimes unit)).re, (sourceCurve.point (sourceTimes unit)).im⟩ : Point Rational) =
    points unit)
variable (targetPoint : ∀ unit lower upper,
  (⟨(targetCurve.point (targetTimes unit)).re, (targetCurve.point (targetTimes unit)).im⟩ : Point Rational) =
    (mapData unit lower upper).image)
variable (velocities : ∀ unit lower upper,
  (⟨(targetDifferential.tangent (targetTimes unit)).re,
    (targetDifferential.tangent (targetTimes unit)).im⟩ : Point Rational) =
    transform (mapData unit lower upper).jacobian
      ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩)
variable (accelerations : ∀ unit lower upper,
  (⟨(targetAcceleration.tangent (targetTimes unit)).re,
    (targetAcceleration.tangent (targetTimes unit)).im⟩ : Point Rational) =
    (mapData unit lower upper).pushforwardDerivative
      ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
      ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
      ⟨speeds unit * speeds unit * (sourceAcceleration.tangent (sourceTimes unit)).re +
          speedDerivatives unit * (sourceDifferential.tangent (sourceTimes unit)).re,
        speeds unit * speeds unit * (sourceAcceleration.tangent (sourceTimes unit)).im +
          speedDerivatives unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩)

include sourceTimeOriginal targetTimeOriginal mapDomains mapData targetDomains sourceDomains targetData sourceData
include targetConnections sourceConnections targetRetained sourceRetained targetDefined sourceDefined
include pullbackExpressions pullbackFactor pullbackDomains pullbackData pullbackConnections pullbackRetained
include sourceForms sourceFirsts pullbackDefined pullbackPositive
include targetPositive sourcePositive orientation speeds speedDerivatives speedNonzero widths
include sourceDefinedCurve targetDefinedCurve sourcePoint targetPoint velocities accelerations

/-- The intrinsic coefficients follow the same signed parameter derivative under chart transport. -/
private theorem parameterized_coefficient (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
    Geodesic.curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
        targetStart targetStop unit =
      Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
          sourceStart sourceStop (unitMap unit) * (⟨unitTangent unit, 0⟩ : Canonical) := by
  have chartPositive : 0 < (1 : Rational) * (mapData unit lower upper).factor := by
    rewrite [Fraction.Field.one_mul]
    exact orientation unit lower upper
  have actual := Geodesic.curveExpression_transport pullback (mapData unit lower upper)
    (targetConnections unit lower upper) (pullbackConnections unit lower upper) 1 (by decide) chartPositive
    targetExpressions pullbackExpressions (targetRetained unit lower upper) (pullbackRetained unit lower upper)
    targetFactor pullbackFactor (targetDefined unit lower upper) (pullbackDefined unit lower upper)
    (targetPositive unit lower upper) (pullbackPositive unit lower upper)
    sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    sourceStart sourceStop targetStart targetStop (unitMap unit) unit (sourceTimes unit) (targetTimes unit)
    (sourceTimeOriginal unit) (targetTimeOriginal unit) (speeds unit) (speedDerivatives unit) (unitTangent unit)
    (speedNonzero unit lower upper) (widths unit lower upper)
    (sourceDefinedCurve unit lower upper) (targetDefinedCurve unit lower upper)
    (sourcePoint unit lower upper) (targetPoint unit lower upper)
    (velocities unit lower upper) (accelerations unit lower upper)
  have native := Geodesic.curveExpression_eq_of_metric sourceExpressions pullbackExpressions
    (sourceRetained unit lower upper) (pullbackRetained unit lower upper)
    (sourceConnections unit lower upper) (pullbackConnections unit lower upper) sourceFactor pullbackFactor
    (sourceForms unit lower upper) (sourceFirsts unit lower upper)
    (sourceDefined unit lower upper) (pullbackDefined unit lower upper)
    (sourcePositive unit lower upper) (pullbackPositive unit lower upper)
    sourceDifferential sourceAcceleration sourceStart sourceStop (unitMap unit) (sourceTimes unit)
    (sourceTimeOriginal unit) (sourcePoint unit lower upper)
  rewrite [← native] at actual
  have scalar (speed : Rational) (value : Canonical) :
      (⟨(1 : Rational) * speed, 0⟩ : Canonical) * value = value * (⟨speed, 0⟩ : Canonical) := by
    apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1
  exact actual.trans (scalar _ _)

/-- Actual descending chart jets cancel the same two admitted intrinsic source observations.

The original source unit follows the supplied descending parameter map.
Its exchanged endpoints, true signed tangent and finite Taylor payments
transport the source programme's original primitive. The two independent
metric jets and complete observations retain their original owners.
-/
def reverse_parameterized_zero (sourceProgram targetProgram : RefinementProgram)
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
    (parameterized_coefficient
      (pullbackExpressions := pullbackExpressions) (pullbackFactor := pullbackFactor)
      (pullbackDomains := pullbackDomains) (pullbackData := pullbackData)
      (pullbackConnections := pullbackConnections) (pullbackRetained := pullbackRetained)
      (sourceForms := sourceForms) (sourceFirsts := sourceFirsts)
      (pullbackDefined := pullbackDefined) (pullbackPositive := pullbackPositive)
      pullback targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop unitMap unitTangent sourceTimes targetTimes points
      sourceTimeOriginal targetTimeOriginal mapDomains mapData targetDomains sourceDomains targetData sourceData
      targetConnections sourceConnections targetRetained sourceRetained targetDefined sourceDefined
      targetPositive sourcePositive orientation speeds speedDerivatives speedNonzero widths
      sourceDefinedCurve targetDefinedCurve sourcePoint targetPoint velocities accelerations)
    sourceObservation targetObservation

end Reparameterization

set_option genInjectivity false in
/-- Retained charted reverse jets and admissions for two original intrinsic source programmes.

The original programme, curve, acceleration, metric and density owners are
indices. The data retain an actual chart pullback, independent native and
pullback pointwise metric caches, signed interval reversal and genuine first
and second curve jets. These inputs derive source cancellation; no zero
comparison is stored. Complete observations remain supplied operands.
-/
structure ChartedReversal {metric nativeMetric : Field} {parameter : Rational}
    {targetDensity sourceDensity : RationalFunction 2}
    {targetPartials : Field.Expressions metric} {sourcePartials : Field.Expressions nativeMetric}
    (targetExpressions : Expressions metric targetPartials)
    (sourceExpressions : Expressions nativeMetric sourcePartials)
    (targetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity)
    (sourceFactor : Field.DeterminantFactor.Factorization nativeMetric parameter sourceDensity)
    {sourceCurve targetCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
    (targetAcceleration : targetDifferential.tangentCurve.Differential)
    (sourceStart sourceStop targetStart targetStop : Rational)
    (sourceProgram targetProgram : RefinementProgram)
    (unitMap : Rational → Rational := fun unit => 1 - unit)
    (unitTangent : Rational → Rational := fun _ => -1) where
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
  /-- The source's actual reversed chronological parameter. -/
  sourceTimes : Rational → Rational
  /-- The target's actual forward chronological parameter. -/
  targetTimes : Rational → Rational
  /-- The original physical points in the source chart. -/
  points : Rational → Point Rational
  /-- The source parameter retains its actual interval and reversal. -/
  sourceTimeOriginal : ∀ unit, sourceStart + (sourceStop - sourceStart) * unitMap unit = sourceTimes unit
  /-- The target parameter retains its actual forward interval. -/
  targetTimeOriginal : ∀ unit, targetStart + (targetStop - targetStart) * unit = targetTimes unit
  /-- The actual transition is admitted at every retained source point. -/
  mapDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → mapExpressions.Admitted (points unit)
  /-- The same transition's original pointwise Jacobian and second derivative caches. -/
  mapData : ∀ unit lower upper,
    Point.RationalMap.Differential mapExpressions (points unit) (mapDomains unit lower upper)
  /-- The original target metric is admitted at each actual transition image. -/
  targetDomains : ∀ unit lower upper, metric.Admitted (mapData unit lower upper).image
  /-- The original native metric is admitted at each actual source point. -/
  sourceDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → nativeMetric.Admitted (points unit)
  /-- The retained target metric data belong to those same image points. -/
  targetData : ∀ unit lower upper,
    Field.Differential metric (mapData unit lower upper).image (targetDomains unit lower upper)
  /-- The retained native metric data belong to those same source points. -/
  sourceData : ∀ unit lower upper,
    Field.Differential nativeMetric (points unit) (sourceDomains unit lower upper)
  /-- The actual pullback is admitted at each original source point. -/
  pullbackDomains : ∀ unit, 0 ≤ unit → unit ≤ 1 → pullback.source.Admitted (points unit)
  /-- The independent pullback metric data retain their own original admission. -/
  pullbackData : ∀ unit lower upper,
    Field.Differential pullback.source (points unit) (pullbackDomains unit lower upper)
  /-- The original pullback pointwise connections. -/
  pullbackConnections : ∀ unit lower upper, Connection (pullbackData unit lower upper)
  /-- The pullback pointwise data retain their original partial expressions. -/
  pullbackRetained : ∀ unit lower upper, (pullbackData unit lower upper).expressions = pullbackPartials
  /-- The actual native and pullback metric forms agree at the same point. -/
  sourceForms : ∀ unit lower upper, (sourceData unit lower upper).form = (pullbackData unit lower upper).form
  /-- Their actual first metric jets agree in each coordinate direction. -/
  sourceFirsts : ∀ unit lower upper direction,
    (sourceData unit lower upper).first.get direction = (pullbackData unit lower upper).first.get direction
  /-- The retained pullback density excludes its denominator at every actual source point. -/
  pullbackDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → pullbackDensity.Defined (Point.environment (points unit))
  /-- The retained pullback density is positive at each actual source point. -/
  pullbackPositive : ∀ unit, 0 ≤ unit → unit ≤ 1 → 0 < pullbackDensity.eval (Point.environment (points unit))
  /-- The original target pointwise connections. -/
  targetConnections : ∀ unit lower upper, Connection (targetData unit lower upper)
  /-- The independent original native pointwise connections. -/
  sourceConnections : ∀ unit lower upper, Connection (sourceData unit lower upper)
  /-- The target pointwise data retain their original partial expressions. -/
  targetRetained : ∀ unit lower upper, (targetData unit lower upper).expressions = targetPartials
  /-- The native pointwise data retain their original partial expressions. -/
  sourceRetained : ∀ unit lower upper, (sourceData unit lower upper).expressions = sourcePartials
  /-- The original target density is defined at every actual transition image. -/
  targetDefined : ∀ unit lower upper, targetDensity.Defined (Point.environment (mapData unit lower upper).image)
  /-- The original native density is defined at every actual source point. -/
  sourceDefined : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceDensity.Defined (Point.environment (points unit))
  /-- The original target density is positive at every actual transition image. -/
  targetPositive : ∀ unit lower upper, 0 < targetDensity.eval (Point.environment (mapData unit lower upper).image)
  /-- The original native density is positive at every actual source point. -/
  sourcePositive : ∀ unit, 0 ≤ unit → unit ≤ 1 → 0 < sourceDensity.eval (Point.environment (points unit))
  /-- The actual retained transition preserves orientation. -/
  orientation : ∀ unit lower upper, 0 < (mapData unit lower upper).factor
  /-- The original change of speed between the two retained curve parameters. -/
  speeds : Rational → Rational
  /-- Its genuine derivative in the source curve parameter. -/
  speedDerivatives : Rational → Rational
  /-- The original speed excludes zero throughout the retained interval. -/
  speedNonzero : ∀ unit, 0 ≤ unit → unit ≤ 1 → speeds unit ≠ 0
  /-- The two original signed interval widths have their actual reversing relation. -/
  widths : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    speeds unit * (targetStop - targetStart) = unitTangent unit * (sourceStop - sourceStart)
  /-- The original source curve excludes its denominator at the reversed parameter. -/
  sourceDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → sourceCurve.denominatorAt (sourceTimes unit) ≠ 0
  /-- The original target curve excludes its denominator at the forward parameter. -/
  targetDefinedCurve : ∀ unit, 0 ≤ unit → unit ≤ 1 → targetCurve.denominatorAt (targetTimes unit) ≠ 0
  /-- The actual source curve reads the same retained source point. -/
  sourcePoint : ∀ unit, 0 ≤ unit → unit ≤ 1 →
    (⟨(sourceCurve.point (sourceTimes unit)).re, (sourceCurve.point (sourceTimes unit)).im⟩ : Point Rational) =
      points unit
  /-- The actual target curve reads the same retained transition image. -/
  targetPoint : ∀ unit lower upper,
    (⟨(targetCurve.point (targetTimes unit)).re, (targetCurve.point (targetTimes unit)).im⟩ : Point Rational) =
      (mapData unit lower upper).image
  /-- The original first curve jets obey the actual chart and speed change. -/
  velocities : ∀ unit lower upper,
    (⟨(targetDifferential.tangent (targetTimes unit)).re,
      (targetDifferential.tangent (targetTimes unit)).im⟩ : Point Rational) =
      transform (mapData unit lower upper).jacobian
        ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
          speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
  /-- The original second curve jets obey the full chart and varying-speed chain rule. -/
  accelerations : ∀ unit lower upper,
    (⟨(targetAcceleration.tangent (targetTimes unit)).re,
      (targetAcceleration.tangent (targetTimes unit)).im⟩ : Point Rational) =
      (mapData unit lower upper).pushforwardDerivative
        ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
          speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
        ⟨speeds unit * (sourceDifferential.tangent (sourceTimes unit)).re,
          speeds unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
        ⟨speeds unit * speeds unit * (sourceAcceleration.tangent (sourceTimes unit)).re +
            speedDerivatives unit * (sourceDifferential.tangent (sourceTimes unit)).re,
          speeds unit * speeds unit * (sourceAcceleration.tangent (sourceTimes unit)).im +
            speedDerivatives unit * (sourceDifferential.tangent (sourceTimes unit)).im⟩
  /-- The original source programme admits its actual native intrinsic coefficient. -/
  sourceAdmitted : sourceProgram.Admits
    (Geodesic.curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
      sourceStart sourceStop)
  /-- The original target programme admits its actual intrinsic coefficient. -/
  targetAdmitted : targetProgram.Admits
    (Geodesic.curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
      targetStart targetStop)

namespace ChartedReversal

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
  {sourceProgram targetProgram : RefinementProgram}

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
  reverse_zero (pullbackExpressions := input.pullbackExpressions) (pullbackFactor := input.pullbackFactor)
    (pullbackDomains := input.pullbackDomains) (pullbackData := input.pullbackData)
    (pullbackConnections := input.pullbackConnections) (pullbackRetained := input.pullbackRetained)
    (sourceForms := input.sourceForms) (sourceFirsts := input.sourceFirsts)
    (pullbackDefined := input.pullbackDefined) (pullbackPositive := input.pullbackPositive)
    input.pullback targetExpressions sourceExpressions targetFactor sourceFactor
    sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    sourceStart sourceStop targetStart targetStop input.sourceTimes input.targetTimes input.points
    input.sourceTimeOriginal input.targetTimeOriginal input.mapDomains input.mapData input.targetDomains
    input.sourceDomains input.targetData input.sourceData input.targetConnections input.sourceConnections
    input.targetRetained input.sourceRetained input.targetDefined input.sourceDefined
    input.targetPositive input.sourcePositive input.orientation input.speeds input.speedDerivatives
    input.speedNonzero input.widths input.sourceDefinedCurve input.targetDefinedCurve input.sourcePoint
    input.targetPoint input.velocities input.accelerations sourceProgram targetProgram
    input.sourceAdmitted input.targetAdmitted sourceObservation targetObservation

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
  reverse_parameterized_zero
    (pullbackExpressions := input.pullbackExpressions) (pullbackFactor := input.pullbackFactor)
    (pullbackDomains := input.pullbackDomains) (pullbackData := input.pullbackData)
    (pullbackConnections := input.pullbackConnections) (pullbackRetained := input.pullbackRetained)
    (sourceForms := input.sourceForms) (sourceFirsts := input.sourceFirsts)
    (pullbackDefined := input.pullbackDefined) (pullbackPositive := input.pullbackPositive)
    input.pullback targetExpressions sourceExpressions targetFactor sourceFactor
    sourceDifferential targetDifferential sourceAcceleration targetAcceleration
    sourceStart sourceStop targetStart targetStop unitMap unitTangent input.sourceTimes input.targetTimes input.points
    input.sourceTimeOriginal input.targetTimeOriginal input.mapDomains input.mapData input.targetDomains
    input.sourceDomains input.targetData input.sourceData input.targetConnections input.sourceConnections
    input.targetRetained input.sourceRetained input.targetDefined input.sourceDefined
    input.targetPositive input.sourcePositive input.orientation input.speeds input.speedDerivatives
    input.speedNonzero input.widths input.sourceDefinedCurve input.targetDefinedCurve input.sourcePoint
    input.targetPoint input.velocities input.accelerations sourceProgram targetProgram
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
    (parameterized_coefficient
      (pullbackExpressions := input.pullbackExpressions) (pullbackFactor := input.pullbackFactor)
      (pullbackDomains := input.pullbackDomains) (pullbackData := input.pullbackData)
      (pullbackConnections := input.pullbackConnections) (pullbackRetained := input.pullbackRetained)
      (sourceForms := input.sourceForms) (sourceFirsts := input.sourceFirsts)
      (pullbackDefined := input.pullbackDefined) (pullbackPositive := input.pullbackPositive)
      input.pullback targetExpressions sourceExpressions targetFactor sourceFactor
      sourceDifferential targetDifferential sourceAcceleration targetAcceleration
      sourceStart sourceStop targetStart targetStop unitMap unitTangent input.sourceTimes input.targetTimes input.points
      input.sourceTimeOriginal input.targetTimeOriginal input.mapDomains input.mapData input.targetDomains
      input.sourceDomains input.targetData input.sourceData input.targetConnections input.sourceConnections
      input.targetRetained input.sourceRetained input.targetDefined input.sourceDefined
      input.targetPositive input.sourcePositive input.orientation input.speeds input.speedDerivatives
      input.speedNonzero input.widths input.sourceDefinedCurve input.targetDefinedCurve input.sourcePoint
      input.targetPoint input.velocities input.accelerations)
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
  ⟨⟨input, rfl⟩, { input with sourceAdmitted := admitted }⟩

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
      (input.withSource replacement admitted).2.map = input.map ∧
      HEq (input.withSource replacement admitted).2.mapExpressions input.mapExpressions ∧
      HEq (input.withSource replacement admitted).2.pullback input.pullback ∧
      HEq (input.withSource replacement admitted).2.mapData input.mapData ∧
      HEq (input.withSource replacement admitted).2.targetData input.targetData ∧
      HEq (input.withSource replacement admitted).2.sourceData input.sourceData ∧
      HEq (input.withSource replacement admitted).2.pullbackData input.pullbackData ∧
      (input.withSource replacement admitted).2.speeds = input.speeds ∧
      (input.withSource replacement admitted).2.speedDerivatives = input.speedDerivatives := by
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

end ChartedReversal

end Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

end
