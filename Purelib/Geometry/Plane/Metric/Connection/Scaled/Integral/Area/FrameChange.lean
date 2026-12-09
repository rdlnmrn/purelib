module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing.Observation
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Tactic.Ring

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {count : Nat}
  {metrics : Fin count → Metric.Field} {metricPartials : ∀ cell, Metric.Field.Expressions (metrics cell)}
  {connections : ∀ cell, Metric.Connection.Expressions (metrics cell) (metricPartials cell)}
  {curvatures : ∀ cell, Metric.Curvature.Expressions (connections cell)}
  {frameParameters : Fin count → Rational} {densities : Fin count → RationalFunction 2}
  {factors : ∀ cell, DeterminantFactor.Factorization (metrics cell) (frameParameters cell) (densities cell)}
  {scaled : ∀ cell, Scaled (curvatures cell) (factors cell)}
  {boxes : Fin count → Box} {horizontal vertical : Fin count → Nat → Sparse Rational 2}
  {maps : Fin count → RationalMap} {expressions : ∀ cell, RationalMap.Expressions (maps cell)}
  {families : ∀ cell, Family (box := boxes cell) (horizontal cell) (vertical cell)}
  {curlScales : Fin count → Rational} {areas : VectorData CachedProgram count}
  {programs : VectorData (VectorData RefinementProgram 4) count}
  {input : Scaled.Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs}

namespace ChartArea

/-- Equal original curves and their same dependent differential have equal tangent readings. -/
private theorem tangent_of_heq {first last : RationalCurve} (same : first = last)
    {firstData : first.Differential} {lastData : last.Differential} (dataSame : HEq firstData lastData)
    (time : Rational) : firstData.tangent time = lastData.tangent time := by
  cases same
  have dataEq : firstData = lastData := eq_of_heq dataSame
  cases dataEq
  rfl

/-- Construct the physical image-side comparison from the original chart and native bank.

The exact four source preparations, chart compositions, and independent program and correction caches
remain inputs. Original chart and curvature values supply the pointwise frame witnesses; the existing
pullback source constructor performs the single retained observed comparison.
-/
def sourceOfSides (view : ChartArea input) (retained : view.Source) (cell : Fin count)
    (sourceCurves : VectorData RationalCurve 4)
    (sourceDifferentials : DependentVector (fun side => (sourceCurves.get side).Differential))
    (geometry : ∀ side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (sourceDifferentials.get side))
    (prepared : DependentVector (fun side => Prepared (sourceCurves.get side) 0 1))
    (preparedOriginal : ∀ side, (prepared.get side).differential = sourceDifferentials.get side)
    (sourceCurveDefined : ∀ side time, 0 ≤ time → time ≤ 1 →
      (sourceCurves.get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun side => (prepared.get side).Composition (view.cells cell).chart.map))
    (sourceFirst : Fin 4 → RationalMap.FirstDerivatives)
    (sourceEquations : ∀ side, RationalMap.FirstDerivatives.Equations
      (images.get side).coordinates.val (sourceFirst side))
    (targetFirst : Fin 4 → RationalMap.FirstDerivatives)
    (targetEquations : ∀ side, RationalMap.FirstDerivatives.Equations (images.get side).actual.1 (targetFirst side))
    (imageCurves : VectorData RationalCurve 4)
    (imageDifferentials : DependentVector (fun side => (imageCurves.get side).Differential))
    (imageCurveOriginal : ∀ side, imageCurves.get side = (images.get side).target.curve)
    (imageDifferentialOriginal : ∀ side, HEq (imageDifferentials.get side) (images.get side).differential)
    (change : Scaled.FrameChange (view.cells cell).physical.scaled (view.cells cell).chart.pullback)
    (nativeAdmitted : ∀ side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient (scaled cell).forms (sourceCurves.get side) (sourceDifferentials.get side)))
    (imagePrograms correctionPrograms : VectorData RefinementProgram 4)
    (imageOutput : CoherentNamed)
    (imageOriginal : imageOutput = RefinementProgram.outputSum (Family.sidePrograms imagePrograms))
    (imageAdmission : ∀ side, (imagePrograms.get side).Admits (fun time =>
      ⟨(view.cells cell).orientation.sign * RationalForm.value (view.cells cell).physical.scaled.forms
        (⟨((imageCurves.get side).point time).re, ((imageCurves.get side).point time).im⟩ : Point Rational)
        (⟨((imageDifferentials.get side).tangent time).re, ((imageDifferentials.get side).tangent time).im⟩ :
          Point Rational), 0⟩))
    (correctionAdmission : ∀ side, (correctionPrograms.get side).Admits (fun time =>
      ⟨(-((view.cells cell).orientation.sign)) * RationalForm.value change.forms
        (⟨((sourceCurves.get side).point time).re, ((sourceCurves.get side).point time).im⟩ : Point Rational)
        (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ :
          Point Rational), 0⟩))
    (nativeObservations : ∀ side, ((programs.get cell).get side).Observation)
    (imageObservations : ∀ side, (imagePrograms.get side).Observation)
    (correctionObservations : ∀ side, (correctionPrograms.get side).Observation)
    {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) {scale : Rational} {program : CachedProgram}
    {region : RationalMap} (regionExpressions : RationalMap.Expressions region)
    {forms composed : VectorData (RationalFunction 2) 2}
    (identities : ∀ component, (forms.get component).Identity (change.forms.get component))
    (composition : RationalMap.ComposedForm region forms composed)
    (regionDefined : ∀ point : Canonical, box.Contains point → region.Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ point : Canonical, box.Contains point → ∀ component,
      (forms.get component).Defined (Point.environment (region.eval ⟨point.re, point.im⟩)))
    (formPartials : RationalMap.FirstDerivatives)
    (formOriginal : ∀ direction component, (formPartials.get direction).get component =
      (forms.get component).derivative direction)
    (pulledPartials : VectorData (RationalFunction 2) 2)
    (pulledFirst : pulledPartials.get 0 =
      ((RationalMap.pullbackForm regionExpressions composed).get 0).derivative 1)
    (pulledSecond : pulledPartials.get 1 =
      ((RationalMap.pullbackForm regionExpressions composed).get 1).derivative 0)
    (sourceCurl targetCurl : RationalFunction 2)
    (sourceCurlOriginal : sourceCurl = RationalFunction.sub (pulledPartials.get 1) (pulledPartials.get 0))
    (targetCurlOriginal : targetCurl = RationalFunction.sub ((formPartials.get 0).get 1) ((formPartials.get 1).get 0))
    (coordinates : ∀ point : Canonical, box.Contains point → change.coordinates.Defined (region.eval ⟨point.re,
      point.im⟩))
    (normNonzero : ∀ point : Canonical, box.Contains point →
      change.norm.eval (Point.environment (region.eval ⟨point.re, point.im⟩)) ≠ 0)
    (integrates : Family.Integrates family (fun point => sourceCurl.eval
      (fun component => if component.val = 0 then point.re else point.im)) scale program)
    (orientedProgram : CachedProgram)
    (orientedOriginal : orientedProgram = program.scale (⟨-(view.cells cell).orientation.sign, 0⟩ : Canonical))
    (correction : Family.SourceComparison orientedProgram correctionPrograms)
    (correctionView : Geometric.GeometricApproximation)
    (correctionViewOriginal : correctionView = orientedProgram.geometric) :
    {original : view.Source // original = retained} ×
    {original : DependentVector (fun side => Prepared (sourceCurves.get side) 0 1) // original = prepared} ×
    {original : DependentVector (fun side => (prepared.get side).Composition (view.cells cell).chart.map) //
      original = images} ×
    {result : Family.SourceComparison (areas.get cell) imagePrograms //
      result.area = (retained.bank.get cell).area ∧ result.sides = imageOutput} := by
  let sideGeometry : ∀ side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (prepared.get side).differential := fun side => by
    rewrite [preparedOriginal side]
    exact geometry side
  let jets := fun side time lower upper => view.sideChartData cell side (prepared.get side) (sideGeometry side)
    time lower upper (sourceCurveDefined side time lower upper)
  let locals := fun side time lower upper => view.sideLocalValues cell side (prepared.get side) (sideGeometry side)
    time lower upper (sourceCurveDefined side time lower upper) (jets side time lower upper)
  let frames := fun side time lower upper => view.sideFrame cell (jets side time lower upper).2.1
    (jets side time lower upper).2.2.1 (jets side time lower upper).2.2.2.val (locals side time lower upper).val
    (locals side time lower upper).property.2.2.2.1 (locals side time lower upper).property.2.2.2.2.1
  have imagePoint : ∀ side time lower upper,
      (⟨((imageCurves.get side).point time).re, ((imageCurves.get side).point time).im⟩ : Point Rational) =
        (jets side time lower upper).2.1.image := by
    intro side time lower upper
    have actual := view.imageSide_sideChartData cell side (prepared.get side) (sideGeometry side) (images.get side)
      (sourceFirst side) (sourceEquations side) (targetFirst side) (targetEquations side)
      time lower upper (sourceCurveDefined side time lower upper)
    rewrite [imageCurveOriginal side]
    exact actual.1
  have imageVelocity : ∀ side time lower upper,
      (⟨((imageDifferentials.get side).tangent time).re, ((imageDifferentials.get side).tangent time).im⟩ :
        Point Rational) = Point.Vector.transform (jets side time lower upper).2.1.jacobian
          (⟨((sourceDifferentials.get side).tangent time).re, ((sourceDifferentials.get side).tangent time).im⟩ :
            Point Rational) := by
    intro side time lower upper
    have actual := view.imageSide_sideChartData cell side (prepared.get side) (sideGeometry side) (images.get side)
      (sourceFirst side) (sourceEquations side) (targetFirst side) (targetEquations side)
      time lower upper (sourceCurveDefined side time lower upper)
    rewrite [tangent_of_heq (imageCurveOriginal side) (imageDifferentialOriginal side) time]
    have tangent := actual.2
    change _ = Point.Vector.transform _ (⟨((prepared.get side).differential.tangent time).re,
      ((prepared.get side).differential.tangent time).im⟩ : Point Rational) at tangent
    rewrite [preparedOriginal side] at tangent
    exact tangent
  have localAdmitted : ∀ side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient (view.cells cell).localMetric.scaled.forms (sourceCurves.get side)
        (sourceDifferentials.get side)) := fun side => view.side_admitted cell side
          (sourceDifferentials.get side) (geometry side) (nativeAdmitted side)
  let cellView := view.cells cell
  let result := Scaled.FrameChange.source_of_pullback cellView.physical.scaled cellView.chart.pullback
    cellView.localMetric.scaled change cellView.orientation.sign cellView.orientation.square
    sourceCurves imageCurves sourceDifferentials imageDifferentials
    (fun side time lower upper => (jets side time lower upper).1)
    (fun side time lower upper => (jets side time lower upper).2.1) imagePoint imageVelocity
    (fun side time lower upper => (jets side time lower upper).2.2.1)
    (fun side time lower upper => (jets side time lower upper).2.2.2.val.data)
    (fun side time lower upper => (jets side time lower upper).2.2.2.val.retained)
    (fun side time lower upper => (jets side time lower upper).2.2.2.val.connection)
    (fun side time lower upper => (jets side time lower upper).2.2.2.val.differential)
    (fun side time lower upper => cellView.chart.pullback.source_admitted (jets side time lower upper).2.1
      (jets side time lower upper).2.2.1)
    (fun side time lower upper => (locals side time lower upper).val.data)
    (fun side time lower upper => (locals side time lower upper).val.retained)
    (fun side time lower upper => (locals side time lower upper).val.connection)
    (fun side time lower upper => (locals side time lower upper).val.differential)
    (fun side time lower upper => (frames side time lower upper).2.2.2.1)
    (fun side time lower upper => (frames side time lower upper).2.2.2.2.property)
    (fun side time lower upper => (frames side time lower upper).2.2.2.2.val)
    (fun side time lower upper => (locals side time lower upper).property.2.2.2.1)
    (fun side time lower upper => (locals side time lower upper).property.2.1)
    (fun side time lower upper => (locals side time lower upper).property.2.2.2.2.1)
    (fun side time lower upper => (locals side time lower upper).property.2.2.1)
    (fun side time lower upper => (locals side time lower upper).property.2.2.2.2.2)
    (retained.bank.get cell) imageOutput imageOriginal localAdmitted imageAdmission correctionAdmission
    nativeObservations imageObservations correctionObservations family regionExpressions identities composition
    regionDefined formDefined formPartials formOriginal pulledPartials pulledFirst pulledSecond sourceCurl targetCurl
    sourceCurlOriginal targetCurlOriginal coordinates normNonzero integrates orientedProgram orientedOriginal correction
    correctionView correctionViewOriginal
  exact ⟨⟨retained, rfl⟩, ⟨prepared, rfl⟩, ⟨images, rfl⟩,
    ⟨result, result.area_eq.trans (retained.bank.get cell).area_eq.symm,
      result.sides_eq.trans imageOriginal.symm⟩⟩

set_option genInjectivity false in
/-- The exact original source-of-sides result for one retained cell. -/
structure SideResult (view : ChartArea input) (retained : view.Source)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (imagePrograms : VectorData (VectorData RefinementProgram 4) count) (imageOutputs : Fin count → CoherentNamed)
    (cell : Fin count) where
  /-- The retained original chart area source. -/
  source : view.Source
  /-- The retained source is the supplied chart area source. -/
  source_eq : source = retained
  /-- The retained cell side preparations. -/
  preparedCell : DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)
  /-- The retained side preparations match the supplied cell row. -/
  preparedCell_eq : preparedCell = prepared.get cell
  /-- The retained cell side chart compositions. -/
  imagesCell : DependentVector (fun side => ((prepared.get cell).get side).Composition (view.cells cell).chart.map)
  /-- The retained compositions match the supplied cell row. -/
  imagesCell_eq : imagesCell = images.get cell
  /-- The original source comparison for this cell's area and image side programs. -/
  result : Family.SourceComparison (areas.get cell) (imagePrograms.get cell)
  /-- The comparison keeps the original retained area head. -/
  result_area_eq : result.area = (retained.bank.get cell).area
  /-- The comparison keeps the supplied image side whole. -/
  result_sides_eq : result.sides = imageOutputs cell

/-- Retain each original chart source row and both supplied ordered whole heads.

The new bank projects the stored comparison from every original cell result exactly once. The supplied
native aggregate and image-side whole remain operands while the arbitrary original cell word derives their
comparison from the stored observations; no per-cell source factory is replayed.
-/
def sumOfSides (view : ChartArea input) (retained : view.Source)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (imagePrograms : VectorData (VectorData RefinementProgram 4) count) (imageOutputs : Fin count → CoherentNamed)
    (results : DependentVector (view.SideResult retained curves prepared images imagePrograms imageOutputs))
    (indices : List (Fin count)) (native : Family.SourceComparison.SumComparison retained.bank indices)
    (observations : ∀ cell side, ((imagePrograms.get cell).get side).Observation)
    (sides : CoherentNamed)
    (sidesOriginal : sides = Sum.sumList
      ((indices.flatMap fun cell => [(cell, 0), (cell, 1), (cell, 2), (cell, 3)]).map
        (fun occurrence => (observations occurrence.1 occurrence.2).output))) :
    {original : view.Source // original = retained} ×
    {original : DependentVector (view.SideResult retained curves prepared images imagePrograms imageOutputs) //
      original = results} ×
    {original : Family.SourceComparison.SumComparison retained.bank indices // original = native} ×
    (bank : Family.SourceComparison.Bank areas imagePrograms) ×
    {whole : Family.SourceComparison.SumComparison bank indices // whole.area = native.area ∧ whole.sides = sides} := by
  let bank : Family.SourceComparison.Bank areas imagePrograms :=
    results.map fun _ row _ => row.result
  have areaOriginal : native.area = Sum.sumList (indices.map fun cell => (bank.get cell).area) :=
    (Family.SourceComparison.SumComparison.area_eq native).trans
      ((Family.SourceComparison.Bank.area_word_eq retained.bank indices).trans
        (Family.SourceComparison.Bank.area_word_eq bank indices).symm)
  let heads := fun occurrence : Fin count × Fin 4 => (observations occurrence.1 occurrence.2).output
  have headOriginal : ∀ occurrence, heads occurrence =
      (Family.SourceComparison.occurrenceProgram imagePrograms occurrence).output :=
    fun occurrence => (observations occurrence.1 occurrence.2).output_original
  let whole := Family.SourceComparison.sum_ofOutputs bank heads headOriginal indices native.area sides
    areaOriginal sidesOriginal
  have same := Family.SourceComparison.sum_ofOutputs_original bank heads headOriginal indices native.area sides
    areaOriginal sidesOriginal
  exact ⟨⟨retained, rfl⟩, ⟨results, rfl⟩, ⟨native, rfl⟩, bank, ⟨whole, same⟩⟩

/-- The returned bank entry is the actual comparison in the original stored cell result. -/
theorem sumOfSides_bank_entry (view : ChartArea input) (retained : view.Source)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (imagePrograms : VectorData (VectorData RefinementProgram 4) count) (imageOutputs : Fin count → CoherentNamed)
    (results : DependentVector (view.SideResult retained curves prepared images imagePrograms imageOutputs))
    (indices : List (Fin count)) (native : Family.SourceComparison.SumComparison retained.bank indices)
    (observations : ∀ cell side, ((imagePrograms.get cell).get side).Observation)
    (sides : CoherentNamed)
    (sidesOriginal : sides = Sum.sumList
      ((indices.flatMap fun cell => [(cell, 0), (cell, 1), (cell, 2), (cell, 3)]).map
        (fun occurrence => (observations occurrence.1 occurrence.2).output))) (cell : Fin count) :
    ((view.sumOfSides retained curves prepared images imagePrograms imageOutputs results indices native
      observations sides sidesOriginal).2.2.2.1.get cell) = (results.get cell).result := by
  change ((results.map fun _ row _ => row.result).get cell) = (results.get cell).result
  exact DependentVector.map_get results (fun _ row _ => row.result) cell

/-- The original image programmes admit a common signed form on their original image curves.

Each signed component identity is a finite identity of the original rational functions, and both
original denominator domains are required at every actual image point. The supplied image admissions
remain admissions of the same programs and no chart, source, curve or differential is rebuilt.
-/
theorem image_common_admitted (view : ChartArea input)
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imagePrograms : VectorData (VectorData RefinementProgram 4) count)
    (common : VectorData (RationalFunction 2) 2)
    (identities : ∀ cell direction, (common.get direction).Identity
      (RationalFunction.mul (RationalFunction.constant (view.cells cell).orientation.sign)
        ((view.cells cell).physical.scaled.forms.get direction)))
    (commonDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 → ∀ direction,
      (common.get direction).Defined (Point.environment
        ⟨(((imageCurves.get cell).get side).point time).re, (((imageCurves.get cell).get side).point time).im⟩))
    (physicalDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 → ∀ direction,
      ((view.cells cell).physical.scaled.forms.get direction).Defined (Point.environment
        ⟨(((imageCurves.get cell).get side).point time).re, (((imageCurves.get cell).get side).point time).im⟩))
    (imageAdmission : ∀ cell side, ((imagePrograms.get cell).get side).Admits (fun time =>
      ⟨(view.cells cell).orientation.sign * RationalForm.value (view.cells cell).physical.scaled.forms
        ⟨(((imageCurves.get cell).get side).point time).re, (((imageCurves.get cell).get side).point time).im⟩
        ⟨(((imageDifferentials.get cell).get side).tangent time).re,
          (((imageDifferentials.get cell).get side).tangent time).im⟩, 0⟩)) :
    ∀ cell side, ((imagePrograms.get cell).get side).Admits
      (RationalForm.coefficient common ((imageCurves.get cell).get side) ((imageDifferentials.get cell).get side)) := by
  intro cell side
  apply (imageAdmission cell side).congr
  intro time lower upper
  exact (RationalForm.coefficient_signed_of_identities common (view.cells cell).physical.scaled.forms
    (view.cells cell).orientation.sign ((imageCurves.get cell).get side)
    ((imageDifferentials.get cell).get side) time
    (identities cell) (commonDefined cell side time lower upper) (physicalDefined cell side time lower upper)).symm

/-- The original physical form is defined at the actual retained side-composition image.

The original side chart jet and its retained density-domain evidence give the form domain at the
image point of the supplied composition. No derivative table or replacement image is required.
-/
theorem image_side_forms_defined (view : ChartArea input) (cell : Fin count) (side : Fin 4)
    {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (image : prepared.Composition (view.cells cell).chart.map) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (sourceDefined : curve.denominatorAt time ≠ 0)
    (direction : Fin 2) :
    ((view.cells cell).physical.scaled.forms.get direction).Defined
      (Point.environment ⟨(image.target.curve.point time).re, (image.target.curve.point time).im⟩) := by
  let jets := view.sideChartData cell side prepared geometry time lower upper sourceDefined
  let locals := view.sideLocalValues cell side prepared geometry time lower upper sourceDefined jets
  have chartDefined : (view.cells cell).chart.map.Defined (prepared.chartPoint time) := jets.1.1
  have reading := image.target.point time (image.result_defined time sourceDefined chartDefined)
  rw [image.result_eval time sourceDefined chartDefined, ← jets.2.1.image_eq] at reading
  have pointOriginal : (⟨(image.target.curve.point time).re, (image.target.curve.point time).im⟩ :
      Point Rational) = jets.2.1.image :=
    Point.ext (congrArg Canonical.re reading) (congrArg Canonical.im reading)
  rw [pointOriginal]
  exact (view.cells cell).physical.scaled.forms_defined jets.2.1.image jets.2.2.1 locals.property.2.2.2.1 direction

/-- Original image admissions yield common-form admissions on the actual original side geometry.

The common form's signed finite identities and its own pointwise domains remain explicit. The physical
form domains follow from the original side jet and its retained local and physical density evidence.
-/
theorem image_common_admitted_of_sides (view : ChartArea input)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (geometry : ∀ cell side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (((prepared.get cell).get side).differential))
    (sourceDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 →
      ((curves.get cell).get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imageCurveOriginal : ∀ cell side, ((imageCurves.get cell).get side) =
      (((images.get cell).get side).target.curve))
    (imagePrograms : VectorData (VectorData RefinementProgram 4) count)
    (common : VectorData (RationalFunction 2) 2)
    (identities : ∀ cell direction, (common.get direction).Identity
      (RationalFunction.mul (RationalFunction.constant (view.cells cell).orientation.sign)
        ((view.cells cell).physical.scaled.forms.get direction)))
    (commonDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 → ∀ direction,
      (common.get direction).Defined (Point.environment
        ⟨(((imageCurves.get cell).get side).point time).re, (((imageCurves.get cell).get side).point time).im⟩))
    (imageAdmission : ∀ cell side, ((imagePrograms.get cell).get side).Admits (fun time =>
      ⟨(view.cells cell).orientation.sign * RationalForm.value (view.cells cell).physical.scaled.forms
        ⟨(((imageCurves.get cell).get side).point time).re, (((imageCurves.get cell).get side).point time).im⟩
        ⟨(((imageDifferentials.get cell).get side).tangent time).re,
          (((imageDifferentials.get cell).get side).tangent time).im⟩, 0⟩)) :
    ∀ cell side, ((imagePrograms.get cell).get side).Admits
      (RationalForm.coefficient common ((imageCurves.get cell).get side) ((imageDifferentials.get cell).get side)) := by
  apply view.image_common_admitted imageCurves imageDifferentials imagePrograms common identities commonDefined
  · intro cell side time lower upper direction
    rw [imageCurveOriginal cell side]
    exact view.image_side_forms_defined cell side ((prepared.get cell).get side) (geometry cell side)
      ((images.get cell).get side) time lower upper (sourceDefined cell side time lower upper) direction
  · exact imageAdmission

/-- Transport an original opposite side pair through compatible chart images and tangent actions.

The original edge incidence, native curve and differential banks, side preparations and chart
compositions remain unchanged. The chart images and their Jacobian actions on the original side
tangent agree at each reversed pair of source times. The normal Jacobian components may differ.
-/
theorem image_opposite_of_tangent_jets (view : ChartArea input) {vertexCount : Nat}
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (preparedOriginal : ∀ cell side, ((prepared.get cell).get side).differential =
      ((differentials.get cell).get side))
    (geometry : ∀ cell side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (((prepared.get cell).get side).differential))
    (sourceDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 →
      ((curves.get cell).get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (sourceFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (sourceEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).coordinates.val) (sourceFirst cell side))
    (targetFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (targetEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).actual.1) (targetFirst cell side))
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imageCurveOriginal : ∀ cell side, ((imageCurves.get cell).get side) =
      (((images.get cell).get side).target.curve))
    (imageDifferentialOriginal : ∀ cell side, HEq ((imageDifferentials.get cell).get side)
      (((images.get cell).get side).differential))
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4))
    (native : Family.SourceComparison.Opposite cells curves differentials pair)
    (compatible : ∀ time (lower : 0 ≤ time) (upper : time ≤ 1)
        (reverseLower : 0 ≤ 1 - time) (reverseUpper : 1 - time ≤ 1),
      let first := view.sideChartData pair.1.1 pair.1.2 ((prepared.get pair.1.1).get pair.1.2)
        (geometry pair.1.1 pair.1.2) (1 - time) reverseLower reverseUpper
        (sourceDefined pair.1.1 pair.1.2 (1 - time) reverseLower reverseUpper)
      let last := view.sideChartData pair.2.1 pair.2.2 ((prepared.get pair.2.1).get pair.2.2)
        (geometry pair.2.1 pair.2.2) time lower upper (sourceDefined pair.2.1 pair.2.2 time lower upper)
      last.2.1.image = first.2.1.image ∧
      Point.Vector.transform last.2.1.jacobian
          (((prepared.get pair.1.1).get pair.1.2).chartTangent (1 - time)) =
        Point.Vector.transform first.2.1.jacobian
          (((prepared.get pair.1.1).get pair.1.2).chartTangent (1 - time))) :
    Family.SourceComparison.Opposite cells imageCurves imageDifferentials pair := by
  refine ⟨native.1, ?_⟩
  intro time lower upper
  have reverseLower : 0 ≤ 1 - time := Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_nonneg_direct upper
  have reverseUpper : 1 - time ≤ 1 := by
    apply Purelib.Data.Rat.Fraction.Order.Arithmetic.le_of_sub_nonneg_direct
    have same : 1 - (1 - time) = time := by ring1
    rw [same]
    exact lower
  let first := view.sideChartData pair.1.1 pair.1.2 ((prepared.get pair.1.1).get pair.1.2)
    (geometry pair.1.1 pair.1.2) (1 - time) reverseLower reverseUpper
    (sourceDefined pair.1.1 pair.1.2 (1 - time) reverseLower reverseUpper)
  let last := view.sideChartData pair.2.1 pair.2.2 ((prepared.get pair.2.1).get pair.2.2)
    (geometry pair.2.1 pair.2.2) time lower upper (sourceDefined pair.2.1 pair.2.2 time lower upper)
  have same := compatible time lower upper reverseLower reverseUpper
  have firstReading := view.imageSide_sideChartData pair.1.1 pair.1.2
    ((prepared.get pair.1.1).get pair.1.2) (geometry pair.1.1 pair.1.2)
    ((images.get pair.1.1).get pair.1.2) (sourceFirst pair.1.1 pair.1.2)
    (sourceEquations pair.1.1 pair.1.2) (targetFirst pair.1.1 pair.1.2)
    (targetEquations pair.1.1 pair.1.2) (1 - time) reverseLower reverseUpper
    (sourceDefined pair.1.1 pair.1.2 (1 - time) reverseLower reverseUpper)
  have lastReading := view.imageSide_sideChartData pair.2.1 pair.2.2
    ((prepared.get pair.2.1).get pair.2.2) (geometry pair.2.1 pair.2.2)
    ((images.get pair.2.1).get pair.2.2) (sourceFirst pair.2.1 pair.2.2)
    (sourceEquations pair.2.1 pair.2.2) (targetFirst pair.2.1 pair.2.2)
    (targetEquations pair.2.1 pair.2.2) time lower upper (sourceDefined pair.2.1 pair.2.2 time lower upper)
  have firstTangent := tangent_of_heq (imageCurveOriginal pair.1.1 pair.1.2)
    (imageDifferentialOriginal pair.1.1 pair.1.2) (1 - time)
  have lastTangent := tangent_of_heq (imageCurveOriginal pair.2.1 pair.2.2)
    (imageDifferentialOriginal pair.2.1 pair.2.2) time
  have sourceReverse : ((prepared.get pair.2.1).get pair.2.2).chartTangent time =
      Point.Vector.opposite (((prepared.get pair.1.1).get pair.1.2).chartTangent (1 - time)) := by
    apply Point.ext
    · dsimp only [Prepared.chartTangent, Point.Vector.opposite]
      rw [preparedOriginal pair.2.1 pair.2.2, preparedOriginal pair.1.1 pair.1.2, (native.2 time lower upper).2]
      exact Purelib.Data.Gaussian.Basic.neg_re _
    · dsimp only [Prepared.chartTangent, Point.Vector.opposite]
      rw [preparedOriginal pair.2.1 pair.2.2, preparedOriginal pair.1.1 pair.1.2, (native.2 time lower upper).2]
      exact Purelib.Data.Gaussian.Basic.neg_im _
  have reversedVelocity : Point.Vector.transform last.2.1.jacobian
      (((prepared.get pair.2.1).get pair.2.2).chartTangent time) =
      Point.Vector.opposite (Point.Vector.transform first.2.1.jacobian
        (((prepared.get pair.1.1).get pair.1.2).chartTangent (1 - time))) := by
    rw [sourceReverse, Point.Vector.transform_opposite, same.2]
  constructor
  · apply Canonical.ext
    · calc
        _ = last.2.1.image.x := by
          rw [imageCurveOriginal pair.2.1 pair.2.2]
          exact congrArg Point.x lastReading.1
        _ = first.2.1.image.x := congrArg Point.x same.1
        _ = _ := by
          rw [imageCurveOriginal pair.1.1 pair.1.2]
          exact (congrArg Point.x firstReading.1).symm
    · calc
        _ = last.2.1.image.y := by
          rw [imageCurveOriginal pair.2.1 pair.2.2]
          exact congrArg Point.y lastReading.1
        _ = first.2.1.image.y := congrArg Point.y same.1
        _ = _ := by
          rw [imageCurveOriginal pair.1.1 pair.1.2]
          exact (congrArg Point.y firstReading.1).symm
  · apply Canonical.ext
    · rw [lastTangent, Purelib.Data.Gaussian.Basic.neg_re, firstTangent]
      have reading := (congrArg Point.x lastReading.2).trans
        ((congrArg Point.x reversedVelocity).trans (congrArg (fun point => -point.x) firstReading.2).symm)
      exact reading
    · rw [lastTangent, Purelib.Data.Gaussian.Basic.neg_im, firstTangent]
      have reading := (congrArg Point.y lastReading.2).trans
        ((congrArg Point.y reversedVelocity).trans (congrArg (fun point => -point.y) firstReading.2).symm)
      exact reading

/-- Transport an original opposite side pair through its two compatible retained chart jets.

The original edge incidence, native curve and differential banks, side preparations and chart
compositions remain unchanged. The two chart images and Jacobians must genuinely agree at each
reversed pair of source times; endpoint coincidence alone does not imply this compatibility.
-/
theorem image_opposite (view : ChartArea input) {vertexCount : Nat}
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (preparedOriginal : ∀ cell side, ((prepared.get cell).get side).differential =
      ((differentials.get cell).get side))
    (geometry : ∀ cell side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (((prepared.get cell).get side).differential))
    (sourceDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 →
      ((curves.get cell).get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (sourceFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (sourceEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).coordinates.val) (sourceFirst cell side))
    (targetFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (targetEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).actual.1) (targetFirst cell side))
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imageCurveOriginal : ∀ cell side, ((imageCurves.get cell).get side) =
      (((images.get cell).get side).target.curve))
    (imageDifferentialOriginal : ∀ cell side, HEq ((imageDifferentials.get cell).get side)
      (((images.get cell).get side).differential))
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4))
    (native : Family.SourceComparison.Opposite cells curves differentials pair)
    (compatible : ∀ time (lower : 0 ≤ time) (upper : time ≤ 1)
        (reverseLower : 0 ≤ 1 - time) (reverseUpper : 1 - time ≤ 1),
      let first := view.sideChartData pair.1.1 pair.1.2 ((prepared.get pair.1.1).get pair.1.2)
        (geometry pair.1.1 pair.1.2) (1 - time) reverseLower reverseUpper
        (sourceDefined pair.1.1 pair.1.2 (1 - time) reverseLower reverseUpper)
      let last := view.sideChartData pair.2.1 pair.2.2 ((prepared.get pair.2.1).get pair.2.2)
        (geometry pair.2.1 pair.2.2) time lower upper (sourceDefined pair.2.1 pair.2.2 time lower upper)
      last.2.1.image = first.2.1.image ∧ last.2.1.jacobian = first.2.1.jacobian) :
    Family.SourceComparison.Opposite cells imageCurves imageDifferentials pair := by
  apply view.image_opposite_of_tangent_jets cells curves differentials prepared preparedOriginal geometry sourceDefined
    images sourceFirst sourceEquations targetFirst targetEquations imageCurves imageDifferentials
    imageCurveOriginal imageDifferentialOriginal pair native
  intro time lower upper reverseLower reverseUpper
  have same := compatible time lower upper reverseLower reverseUpper
  exact ⟨same.1, congrArg (fun jacobian => Point.Vector.transform jacobian
    (((prepared.get pair.1.1).get pair.1.2).chartTangent (1 - time))) same.2⟩

/-- An original opposite pair remains opposite when its two retained charts are the same map.

The independent chart-expression and differential caches remain distinct. Their original map and
Jacobian readbacks derive matching chart jets at the original reversed source points; actual side
geometry, curve domains and original composition derivative equations are retained throughout.
-/
theorem image_opposite_of_same_chart (view : ChartArea input) {vertexCount : Nat}
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (preparedOriginal : ∀ cell side, ((prepared.get cell).get side).differential =
      ((differentials.get cell).get side))
    (geometry : ∀ cell side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (((prepared.get cell).get side).differential))
    (sourceDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 →
      ((curves.get cell).get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (sourceFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (sourceEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).coordinates.val) (sourceFirst cell side))
    (targetFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (targetEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).actual.1) (targetFirst cell side))
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imageCurveOriginal : ∀ cell side, ((imageCurves.get cell).get side) =
      (((images.get cell).get side).target.curve))
    (imageDifferentialOriginal : ∀ cell side, HEq ((imageDifferentials.get cell).get side)
      (((images.get cell).get side).differential))
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4))
    (native : Family.SourceComparison.Opposite cells curves differentials pair)
    (sameChart : (view.cells pair.2.1).chart.map = (view.cells pair.1.1).chart.map) :
    Family.SourceComparison.Opposite cells imageCurves imageDifferentials pair := by
  apply view.image_opposite cells curves differentials prepared preparedOriginal geometry sourceDefined images
    sourceFirst sourceEquations targetFirst targetEquations imageCurves imageDifferentials
    imageCurveOriginal imageDifferentialOriginal pair native
  intro time lower upper reverseLower reverseUpper
  let first := view.sideChartData pair.1.1 pair.1.2 ((prepared.get pair.1.1).get pair.1.2)
    (geometry pair.1.1 pair.1.2) (1 - time) reverseLower reverseUpper
    (sourceDefined pair.1.1 pair.1.2 (1 - time) reverseLower reverseUpper)
  let last := view.sideChartData pair.2.1 pair.2.2 ((prepared.get pair.2.1).get pair.2.2)
    (geometry pair.2.1 pair.2.2) time lower upper (sourceDefined pair.2.1 pair.2.2 time lower upper)
  have sourcePoint : ((prepared.get pair.2.1).get pair.2.2).chartPoint time =
      ((prepared.get pair.1.1).get pair.1.2).chartPoint (1 - time) := by
    dsimp only [Prepared.chartPoint]
    rw [(native.2 time lower upper).1]
  have sameJacobian := RationalMap.Expressions.jacobian_eq_of_map_eq (view.cells pair.1.1).chart.expressions
    (view.cells pair.2.1).chart.expressions sameChart
  constructor
  · exact last.2.1.image_eq.trans
      ((congrArg₂ (fun chart point => chart.eval point) sameChart sourcePoint).trans first.2.1.image_eq.symm)
  · rw [last.2.1.jacobian_eq, first.2.1.jacobian_eq, sameJacobian, sourcePoint]

/-- An original opposite pair remains opposite when its two chart coordinates have finite identities.

The independent chart maps, expressions and differential caches remain distinct. The two finite
coordinate identities and the two actual map domains derive matching image and Jacobian readings
at the reversed source points; no arbitrary change of atlas coordinates is assumed.
-/
theorem image_opposite_of_chart_identities (view : ChartArea input) {vertexCount : Nat}
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (preparedOriginal : ∀ cell side, ((prepared.get cell).get side).differential =
      ((differentials.get cell).get side))
    (geometry : ∀ cell side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side (((prepared.get cell).get side).differential))
    (sourceDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 →
      ((curves.get cell).get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (sourceFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (sourceEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).coordinates.val) (sourceFirst cell side))
    (targetFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (targetEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).actual.1) (targetFirst cell side))
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imageCurveOriginal : ∀ cell side, ((imageCurves.get cell).get side) =
      (((images.get cell).get side).target.curve))
    (imageDifferentialOriginal : ∀ cell side, HEq ((imageDifferentials.get cell).get side)
      (((images.get cell).get side).differential))
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4))
    (native : Family.SourceComparison.Opposite cells curves differentials pair)
    (identities : ∀ component : Fin 2, (Point.environment (view.cells pair.2.1).chart.map component).Identity
      (Point.environment (view.cells pair.1.1).chart.map component)) :
    Family.SourceComparison.Opposite cells imageCurves imageDifferentials pair := by
  apply view.image_opposite cells curves differentials prepared preparedOriginal geometry sourceDefined images
    sourceFirst sourceEquations targetFirst targetEquations imageCurves imageDifferentials
    imageCurveOriginal imageDifferentialOriginal pair native
  intro time lower upper reverseLower reverseUpper
  let first := view.sideChartData pair.1.1 pair.1.2 ((prepared.get pair.1.1).get pair.1.2)
    (geometry pair.1.1 pair.1.2) (1 - time) reverseLower reverseUpper
    (sourceDefined pair.1.1 pair.1.2 (1 - time) reverseLower reverseUpper)
  let last := view.sideChartData pair.2.1 pair.2.2 ((prepared.get pair.2.1).get pair.2.2)
    (geometry pair.2.1 pair.2.2) time lower upper (sourceDefined pair.2.1 pair.2.2 time lower upper)
  have sourcePoint : ((prepared.get pair.2.1).get pair.2.2).chartPoint time =
      ((prepared.get pair.1.1).get pair.1.2).chartPoint (1 - time) := by
    dsimp only [Prepared.chartPoint]
    rw [(native.2 time lower upper).1]
  exact RationalMap.Differential.readings_of_identities (view.cells pair.1.1).chart.expressions
    (view.cells pair.2.1).chart.expressions (((prepared.get pair.1.1).get pair.1.2).chartPoint (1 - time))
    (((prepared.get pair.2.1).get pair.2.2).chartPoint time) first.1 last.1 first.2.1 last.2.1 sourcePoint identities

/-- Construct the complete per-cell source bank once from the original side and correction inputs.

Every original side factory consumes its supplied physical and correction evidence once, and the
resulting ordered rows feed the original sum. Each returned bank entry retains its exact cell factory.
-/
def sourceBankOfSides (view : ChartArea input) (retained : view.Source)
    (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (geometry : ∀ cell side, TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side ((differentials.get cell).get side))
    (prepared : DependentVector (fun cell => DependentVector (fun side => Prepared ((curves.get cell).get side) 0 1)))
    (preparedOriginal : ∀ cell side, ((prepared.get cell).get side).differential = ((differentials.get cell).get side))
    (sourceDefined : ∀ cell side time, 0 ≤ time → time ≤ 1 → ((curves.get cell).get side).denominatorAt time ≠ 0)
    (images : DependentVector (fun cell => DependentVector (fun side =>
      ((prepared.get cell).get side).Composition (view.cells cell).chart.map)))
    (sourceFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (sourceEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).coordinates.val) (sourceFirst cell side))
    (targetFirst : ∀ _cell _side, RationalMap.FirstDerivatives)
    (targetEquations : ∀ cell side, RationalMap.FirstDerivatives.Equations
      (((images.get cell).get side).actual.1) (targetFirst cell side))
    (imageCurves : VectorData (VectorData RationalCurve 4) count)
    (imageDifferentials : Family.SourceComparison.Differentials imageCurves)
    (imageCurveOriginal : ∀ cell side, ((imageCurves.get cell).get side) =
      (((images.get cell).get side).target.curve))
    (imageDifferentialOriginal : ∀ cell side, HEq ((imageDifferentials.get cell).get side)
      (((images.get cell).get side).differential))
    (changes : ∀ cell, Scaled.FrameChange (view.cells cell).physical.scaled (view.cells cell).chart.pullback)
    (nativeAdmitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient (scaled cell).forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (imagePrograms correctionPrograms : VectorData (VectorData RefinementProgram 4) count)
    (imageOutputs : Fin count → CoherentNamed)
    (imageOriginal : ∀ cell, imageOutputs cell = RefinementProgram.outputSum
      (Family.sidePrograms (imagePrograms.get cell)))
    (imageAdmission : ∀ cell side, ((imagePrograms.get cell).get side).Admits (fun time =>
      ⟨(view.cells cell).orientation.sign * RationalForm.value (view.cells cell).physical.scaled.forms
        ⟨(((imageCurves.get cell).get side).point time).re, (((imageCurves.get cell).get side).point time).im⟩
        ⟨(((imageDifferentials.get cell).get side).tangent time).re,
          (((imageDifferentials.get cell).get side).tangent time).im⟩, 0⟩))
    (correctionAdmission : ∀ cell side, ((correctionPrograms.get cell).get side).Admits (fun time =>
      ⟨(-((view.cells cell).orientation.sign)) * RationalForm.value (changes cell).forms
        ⟨(((curves.get cell).get side).point time).re, (((curves.get cell).get side).point time).im⟩
        ⟨(((differentials.get cell).get side).tangent time).re,
          (((differentials.get cell).get side).tangent time).im⟩, 0⟩))
    (nativeObservations : ∀ cell side, ((programs.get cell).get side).Observation)
    (imageObservations : ∀ cell side, ((imagePrograms.get cell).get side).Observation)
    (correctionObservations : ∀ cell side, ((correctionPrograms.get cell).get side).Observation)
    (correctionBoxes : Fin count → Box) (correctionHorizontal correctionVertical : Fin count → Nat → Sparse Rational 2)
    (correctionFamilies : ∀ cell, Family (box := correctionBoxes cell)
      (correctionHorizontal cell) (correctionVertical cell))
    (correctionScales : Fin count → Rational) (correctionAreas : Fin count → CachedProgram)
    (regions : Fin count → RationalMap) (regionExpressions : ∀ cell, RationalMap.Expressions (regions cell))
    (correctionForms composed : Fin count → VectorData (RationalFunction 2) 2)
    (identities : ∀ cell component,
      ((correctionForms cell).get component).Identity ((changes cell).forms.get component))
    (composition : ∀ cell, RationalMap.ComposedForm (regions cell) (correctionForms cell) (composed cell))
    (regionDefined : ∀ cell (point : Canonical), (correctionBoxes cell).Contains point →
      (regions cell).Defined ⟨point.re, point.im⟩)
    (formDefined : ∀ cell (point : Canonical), (correctionBoxes cell).Contains point → ∀ component,
      ((correctionForms cell).get component).Defined (Point.environment ((regions cell).eval ⟨point.re, point.im⟩)))
    (formPartials : Fin count → RationalMap.FirstDerivatives)
    (formOriginal : ∀ cell direction component, ((formPartials cell).get direction).get component =
      ((correctionForms cell).get component).derivative direction)
    (pulledPartials : Fin count → VectorData (RationalFunction 2) 2)
    (pulledFirst : ∀ cell, (pulledPartials cell).get 0 =
      ((RationalMap.pullbackForm (regionExpressions cell) (composed cell)).get 0).derivative 1)
    (pulledSecond : ∀ cell, (pulledPartials cell).get 1 =
      ((RationalMap.pullbackForm (regionExpressions cell) (composed cell)).get 1).derivative 0)
    (sourceCurl targetCurl : Fin count → RationalFunction 2)
    (sourceCurlOriginal : ∀ cell, sourceCurl cell =
      RationalFunction.sub ((pulledPartials cell).get 1) ((pulledPartials cell).get 0))
    (targetCurlOriginal : ∀ cell, targetCurl cell =
      RationalFunction.sub (((formPartials cell).get 0).get 1) (((formPartials cell).get 1).get 0))
    (coordinates : ∀ cell (point : Canonical), (correctionBoxes cell).Contains point →
      (changes cell).coordinates.Defined ((regions cell).eval ⟨point.re, point.im⟩))
    (normNonzero : ∀ cell (point : Canonical), (correctionBoxes cell).Contains point →
      (changes cell).norm.eval (Point.environment ((regions cell).eval ⟨point.re, point.im⟩)) ≠ 0)
    (integrates : ∀ cell, Family.Integrates (correctionFamilies cell) (fun point => (sourceCurl cell).eval
      (fun component => if component.val = 0 then point.re else point.im))
      (correctionScales cell) (correctionAreas cell))
    (orientedPrograms : Fin count → CachedProgram)
    (orientedOriginal : ∀ cell, orientedPrograms cell =
      (correctionAreas cell).scale (⟨-(view.cells cell).orientation.sign, 0⟩ : Canonical))
    (corrections : ∀ cell, Family.SourceComparison (orientedPrograms cell) (correctionPrograms.get cell))
    (correctionViews : Fin count → Geometric.GeometricApproximation)
    (correctionViewOriginal : ∀ cell, correctionViews cell = (orientedPrograms cell).geometric)
    (indices : List (Fin count)) (native : Family.SourceComparison.SumComparison retained.bank indices)
    (sides : CoherentNamed)
    (sidesOriginal : sides = Coherent.Additive.Sum.sumList
      ((indices.flatMap fun cell => [(cell, 0), (cell, 1), (cell, 2), (cell, 3)]).map
        (fun occurrence => (imageObservations occurrence.1 occurrence.2).output))) :
    let factory : (cell : Fin count) →
        view.SideResult retained curves prepared images imagePrograms imageOutputs cell := fun cell =>
      let raw := view.sourceOfSides retained cell (curves.get cell) (differentials.get cell)
        (geometry cell) (prepared.get cell) (preparedOriginal cell) (sourceDefined cell) (images.get cell)
        (sourceFirst cell) (sourceEquations cell) (targetFirst cell) (targetEquations cell)
        (imageCurves.get cell) (imageDifferentials.get cell) (imageCurveOriginal cell) (imageDifferentialOriginal cell)
        (changes cell) (nativeAdmitted cell) (imagePrograms.get cell) (correctionPrograms.get cell) (imageOutputs cell)
        (imageOriginal cell) (imageAdmission cell) (correctionAdmission cell) (nativeObservations cell)
        (imageObservations cell) (correctionObservations cell) (correctionFamilies cell) (regionExpressions cell)
        (identities cell) (composition cell) (regionDefined cell) (formDefined cell) (formPartials cell)
        (formOriginal cell) (pulledPartials cell) (pulledFirst cell) (pulledSecond cell) (sourceCurl cell)
        (targetCurl cell) (sourceCurlOriginal cell) (targetCurlOriginal cell) (coordinates cell) (normNonzero cell)
        (integrates cell) (orientedPrograms cell) (orientedOriginal cell) (corrections cell) (correctionViews cell)
        (correctionViewOriginal cell)
      ⟨raw.1.val, raw.1.property, raw.2.1.val, raw.2.1.property, raw.2.2.1.val, raw.2.2.1.property,
        raw.2.2.2.val, raw.2.2.2.property.1, raw.2.2.2.property.2⟩
    let rows := DependentVector.ofFn factory
    {result : {original : view.Source // original = retained} ×
      {original : DependentVector (view.SideResult retained curves prepared images imagePrograms imageOutputs) //
        original = rows} ×
      {original : Family.SourceComparison.SumComparison retained.bank indices // original = native} ×
      (bank : Family.SourceComparison.Bank areas imagePrograms) ×
      {whole : Family.SourceComparison.SumComparison bank indices //
        whole.area = native.area ∧ whole.sides = sides} //
      result = view.sumOfSides retained curves prepared images imagePrograms imageOutputs rows indices native
        imageObservations sides sidesOriginal ∧
      ∀ cell, result.2.2.2.1.get cell = (factory cell).result} := by
  dsimp only
  let factory : (cell : Fin count) →
      view.SideResult retained curves prepared images imagePrograms imageOutputs cell := fun cell =>
    let raw := view.sourceOfSides retained cell (curves.get cell) (differentials.get cell)
      (geometry cell) (prepared.get cell) (preparedOriginal cell) (sourceDefined cell) (images.get cell)
      (sourceFirst cell) (sourceEquations cell) (targetFirst cell) (targetEquations cell)
      (imageCurves.get cell) (imageDifferentials.get cell) (imageCurveOriginal cell) (imageDifferentialOriginal cell)
      (changes cell) (nativeAdmitted cell) (imagePrograms.get cell) (correctionPrograms.get cell) (imageOutputs cell)
      (imageOriginal cell) (imageAdmission cell) (correctionAdmission cell) (nativeObservations cell)
      (imageObservations cell) (correctionObservations cell) (correctionFamilies cell) (regionExpressions cell)
      (identities cell) (composition cell) (regionDefined cell) (formDefined cell) (formPartials cell)
      (formOriginal cell) (pulledPartials cell) (pulledFirst cell) (pulledSecond cell) (sourceCurl cell)
      (targetCurl cell) (sourceCurlOriginal cell) (targetCurlOriginal cell) (coordinates cell) (normNonzero cell)
      (integrates cell) (orientedPrograms cell) (orientedOriginal cell) (corrections cell) (correctionViews cell)
      (correctionViewOriginal cell)
    ⟨raw.1.val, raw.1.property, raw.2.1.val, raw.2.1.property, raw.2.2.1.val, raw.2.2.1.property,
      raw.2.2.2.val, raw.2.2.2.property.1, raw.2.2.2.property.2⟩
  let rows := DependentVector.ofFn factory
  let result := view.sumOfSides retained curves prepared images imagePrograms imageOutputs rows indices native
    imageObservations sides sidesOriginal
  refine ⟨result, rfl, ?_⟩
  intro cell
  exact (view.sumOfSides_bank_entry retained curves prepared images imagePrograms imageOutputs rows indices native
    imageObservations sides sidesOriginal cell).trans
      (congrArg (fun row => row.result) (DependentVector.ofFn_get factory cell))

end ChartArea

end Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources

end
