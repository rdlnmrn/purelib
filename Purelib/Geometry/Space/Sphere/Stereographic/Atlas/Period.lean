module

import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

public import Purelib.Data.Cached
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
public import Purelib.Geometry.Space.Sphere.Stereographic.Atlas
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

/-!
# Sphere curvature sources in the original canonical period

The original sphere atlas retains its sixteen density programs and twelve
real-scaled logarithm programs. Independently supplied canonical diamond
and kernel banks compare with those same twelve programs through genuine
whole-cell admissions. The existing density interpretation then yields two
canonical periods without assigning a period from curvature or winding.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Period

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Cells
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond renaming Source → DiamondSource
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

open Purelib.Data (Cached)
open Name.Coherent.Law.Basic (BitLaw)

variable (canonical : DiamondSource 1) (kernel : RefinementProgram)
    (admitted : kernel.Admits (fun time => Circle.kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels : Cached [kernel, kernel, kernel, kernel])
    (canonicalHeads : {h : VectorData CoherentNamed 4 // ∀ i, h i = (canonical.programs i).output})
    (kernelHeads : {h : VectorData CoherentNamed kernels.value.length // ∀ i, h i = (kernels.value.get i).output})
    (circleHeads : {h : VectorData CoherentNamed Integral.realPeriodPrograms.length //
      ∀ i, h i = (Integral.realPeriodPrograms.get i).output})
    (canonicalOutput : Cached (RefinementProgram.outputSum canonical.word))
    (kernelOutput : Cached (RefinementProgram.outputSum kernels.value))
    (kernelGeometric : Cached (RefinementProgram.geometricSum kernels.value))
    (circleGeometric : Cached (RefinementProgram.geometricSum Integral.realPeriodPrograms))

/-- The atlas period bank retains the same exact original continued loop construction. -/
private theorem programs_original : Integral.realPeriodPrograms =
    (Circle.Logarithm.unitLoop Integral.seed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)) := by
  rewrite [Integral.realPeriodPrograms_eq, Integral.circleSource_eq]
  rfl

/-- Compare the atlas's original circle output with a genuinely admitted independent D1 canonical period.

The supplied canonical and kernel observations, both whole folds, and the
original atlas output remain actual caches. The four atlas differential
views adopt the original prepared arcs. Rational change of parameter and
finite primitive estimates derive this comparison without a source,
period, scan or integral equality premise.
-/
def compare :
    {saved : RefinementProgram.OutputSumComparison Integral.realPeriodPrograms canonical.word //
      saved.first = circleOutput ∧ saved.last = canonicalOutput.value} := by
  let saved := Circle.Logarithm.unitLoop_diamond_compare canonical Integral.seed
    (circleDifferentials 0) (circleDifferentials 1) (circleDifferentials 2) (circleDifferentials 3)
    kernel admitted kernels.value Integral.realPeriodPrograms kernels.eq programs_original
    canonicalHeads.val kernelHeads.val circleHeads.val canonicalHeads.property kernelHeads.property circleHeads.property
    canonicalOutput.value kernelOutput.value circleOutput kernelGeometric.value circleGeometric.value
    canonicalOutput.eq kernelOutput.eq circleOutput_eq kernelGeometric.eq circleGeometric.eq
  exact ⟨saved, saved.source_eq.trans circleOutput_eq.symm, saved.target_eq.trans canonicalOutput.eq.symm⟩

/-- The original sphere curvature output is twice the independently admitted canonical D1 period.

The original density-model certificates and finite triangle/cap cancellation
supply the curvature-to-circle factor first. Genuine original circle and
canonical source admissions supply its independent period interpretation.
The sphere's induced metric, map coverage, source programs and Euler count
are retained unchanged; no desired balance or integer equality is an input.
-/
def curvature_period : BitLaw densityOutput (intMultiple 2 canonicalOutput.value) := by
  let period := compare canonical kernel admitted kernels canonicalHeads kernelHeads circleHeads
    canonicalOutput kernelOutput kernelGeometric circleGeometric
  let same := period.val.onOutputs circleOutput canonicalOutput.value period.property.1 period.property.2
  exact BitLaw.ofEquivalent (density_multiple.trans (natMultiple_respects _ _ same 2))

end Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Period

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Period

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond renaming Source → DiamondSource
open Purelib.Topology.Surface.Triangulation

/-- Replacing the observed circle period in its doubled sum preserves the finite multiplicity. -/
private def doubleComparison (circle period : CoherentNamed)
    (same : Equivalence.NamedEquivalent circle.name period.name) :
    Equivalence.NamedEquivalent (CoherentNamed.add circle circle).name (intMultiple 2 period).name := by
  change Equivalence.NamedEquivalent (CoherentNamed.add circle circle).name
    (CoherentNamed.add period (CoherentNamed.add period (CoherentNamed.Coherence.exact 0))).name
  exact Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _ same
    (same.trans (Arithmetic.Add.coherentAdd_zero_right period).symm)

section

variable {SourceCell TargetCell : Type}
  (source : VectorData (List SourceCell) 4) (target : VectorData (List TargetCell) 4)
  (sourceProgram : SourceCell → CachedProgram) (targetProgram : TargetCell → RefinementProgram)
  (sourceHeads : SourceCell → CoherentNamed) (targetHeads : TargetCell → CoherentNamed)
  (sourceOriginal : ∀ cell, sourceHeads cell = (sourceProgram cell).output)
  (targetOriginal : ∀ cell, targetHeads cell = (targetProgram cell).output)
  (rows : DependentVector (fun quarter : Quadrant =>
    Sum.OutputComparison ((source quarter).map sourceHeads) ((target quarter).map targetHeads)))
  (hemisphere circle first last : CoherentNamed)
  (hemisphereOriginal : hemisphere = Sum.sumList ((Surface.hemisphereCells source).map sourceHeads))
  (circleOriginal : circle = Sum.sumList ((Surface.hemisphereCells target).map targetHeads))
  (firstOriginal : first = Sum.sumList ((Surface.cells source).map sourceHeads))
  (lastOriginal : last = Sum.sumList ((Surface.cells target).map targetHeads))
  {boundaries : Boundaries}
  (arcs : Boundaries.Preparations boundaries)
  (triangles caps : Quadrant → RationalMap)
  (triangleOriginal : ∀ quarter, triangles quarter = Triangle.Radial.Map.ofQuadrant quarter)
  (capOriginal : ∀ quarter, caps quarter = Cap.Map.ofPrepared (arcs.get quarter))
  (triangleExpressions : ∀ quarter, RationalMap.Expressions (triangles quarter))
  (capExpressions : ∀ quarter, RationalMap.Expressions (caps quarter))
  (triangleFamilies : ∀ quarter, Triangle.Integral.ModelFamily (triangleExpressions quarter))
  (capFamilies : Quadrant → Cap.Integral.ModelFamily)
  (trianglePrograms capPrograms : Quadrant → CachedProgram)
  (triangleFactory : ∀ quarter, trianglePrograms quarter = Triangle.Integral.programOfFamily
    (triangleOriginal quarter) (triangleExpressions quarter) (triangleFamilies quarter))
  (capFactory : ∀ quarter, capPrograms quarter = Cap.Integral.programOfFamily
    (arcs.get quarter) (capOriginal quarter) (capExpressions quarter) (capFamilies quarter))
  (rowPrograms : ∀ quarter, (source quarter).map sourceProgram =
    [trianglePrograms quarter, capPrograms quarter])
  {metricPartials : Field.Expressions Stereographic.metric}
  {connection : Connection.Expressions Stereographic.metric metricPartials}
  {curvature : Curvature.Expressions connection}
  (scaled : Connection.Scaled curvature densityFactor.factorization)
  (values : ∀ point : Point Rational, Curvature.Values connection point (metric_admitted point))
  (surface : Surface.CurvatureComparison source target sourceProgram targetProgram
    triangles caps triangleExpressions capExpressions triangleFamilies capFamilies trianglePrograms capPrograms scaled)
  (surfaceOriginal : surface = Surface.ofPrograms source target sourceProgram targetProgram
    sourceHeads targetHeads sourceOriginal targetOriginal rows hemisphere circle first last hemisphereOriginal
    circleOriginal firstOriginal lastOriginal arcs triangles caps triangleOriginal capOriginal triangleExpressions
    capExpressions triangleFamilies capFamilies trianglePrograms capPrograms triangleFactory capFactory rowPrograms
    scaled values)
  (diamond : DiamondSource 1)
  (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
  (firstDifferential : RationalCurve.Differential (Circle.circle 1))
  (secondDifferential : RationalCurve.Differential (Circle.circle Constants.imaginaryUnit))
  (thirdDifferential : RationalCurve.Differential (Circle.circle (-1)))
  (fourthDifferential : RationalCurve.Differential (Circle.circle (-Constants.imaginaryUnit)))
  (kernelProgram : RefinementProgram)
  (kernelAdmitted : kernelProgram.Admits (fun time => Circle.kernel.eval (Cast.Path.ofCoordinate time)))
  (kernels programs : List RefinementProgram)
  (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
  (programsOriginal : programs = (Circle.Logarithm.unitLoop seed).2.programs.map
    (fun program => program.scale (⟨0, -1⟩ : Canonical)))
  (targetWord : (Surface.hemisphereCells target).map targetProgram = programs)
  (diamondHeads : VectorData CoherentNamed 4)
  (kernelHeads : VectorData CoherentNamed kernels.length)
  (programHeads : VectorData CoherentNamed programs.length)
  (diamondHeadsOriginal : ∀ index : Quadrant, diamondHeads index = (diamond.programs index).output)
  (kernelHeadsOriginal : ∀ index : Fin kernels.length,
    kernelHeads index = (kernels[index.val]'index.isLt).output)
  (programHeadsOriginal : ∀ index : Fin programs.length,
    programHeads index = (programs[index.val]'index.isLt).output)
  (diamondOutput kernelOutput : CoherentNamed)
  (kernelGeometric circleGeometric : GeometricApproximation)
  (diamondOriginal : diamondOutput = RefinementProgram.outputSum diamond.word)
  (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
  (circleProgramOriginal : circle = RefinementProgram.outputSum programs)
  (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
  (circleGeometricOriginal : circleGeometric = RefinementProgram.geometricSum programs)
  (compared : RefinementProgram.OutputSumComparison programs diamond.word)
  (comparedOriginal : compared = Circle.Logarithm.unitLoop_diamond_compare diamond seed
    firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
    kernels programs kernelsOriginal programsOriginal diamondHeads kernelHeads programHeads
    diamondHeadsOriginal kernelHeadsOriginal programHeadsOriginal diamondOutput kernelOutput circle
    kernelGeometric circleGeometric diamondOriginal kernelOriginal circleProgramOriginal
    kernelGeometricOriginal circleGeometricOriginal)
  (doubled : Equivalence.NamedEquivalent last.name (CoherentNamed.add circle circle).name)
  (doubledOriginal : doubled = Sum.append_ofObservations targetHeads
    (Surface.hemisphereCells target) (Surface.hemisphereCells target)
    circle circle last circleOriginal circleOriginal lastOriginal)

/-- Adopt completed sphere curvature and circle observations in the independent octahedral Euler normalization.

The supplied complete curvature observation retains the actual sixteen
cached sources and all eight signed integral meanings. Its target word is
the original continued circle word twice. Both the canonical comparison
and doubled-circle controller retain their exact original constructors;
no desired source balance, integer, period or Euler relation is supplied.
The independent finite octahedron determines the final multiplicity.
-/
def ofObservations :
    (retainedSurface : Surface.CurvatureComparison source target sourceProgram targetProgram
      triangles caps triangleExpressions capExpressions triangleFamilies capFamilies
      trianglePrograms capPrograms scaled) ×
    (retainedPeriod : RefinementProgram.OutputSumComparison programs diamond.word) ×
    { _reading : Equivalence.NamedEquivalent first.name
        (intMultiple Octahedron.owner.eulerCharacteristic diamondOutput).name //
      retainedSurface = surface ∧ retainedPeriod = compared ∧
      (Surface.hemisphereCells target).map targetProgram = programs } := by
  have surfaceValue := (congrArg Subtype.val surfaceOriginal).trans
    (Surface.ofPrograms_original source target sourceProgram targetProgram
      sourceHeads targetHeads sourceOriginal targetOriginal rows hemisphere circle first last hemisphereOriginal
      circleOriginal firstOriginal lastOriginal arcs triangles caps triangleOriginal capOriginal triangleExpressions
      capExpressions triangleFamilies capFamilies trianglePrograms capPrograms triangleFactory capFactory rowPrograms
      scaled values)
  have sourceHeads := Surface.ofRows_original source target sourceProgram targetProgram
    sourceHeads targetHeads sourceOriginal targetOriginal rows hemisphere circle first last hemisphereOriginal
    circleOriginal firstOriginal lastOriginal
  have firstHead : surface.val.first = first := (congrArg (fun actual => actual.first) surfaceValue).trans sourceHeads.1
  have lastHead : surface.val.last = last := (congrArg (fun actual => actual.last) surfaceValue).trans sourceHeads.2
  let surfaceReading := Equivalence.NamedEquivalent.transport (congrArg CoherentNamed.name firstHead)
    (congrArg CoherentNamed.name lastHead) surface.val.comparison
  have periodHeads := Circle.Logarithm.unitLoop_diamond_compare_original diamond seed
    firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
    kernels programs kernelsOriginal programsOriginal diamondHeads kernelHeads programHeads
    diamondHeadsOriginal kernelHeadsOriginal programHeadsOriginal diamondOutput kernelOutput circle
    kernelGeometric circleGeometric diamondOriginal kernelOriginal circleProgramOriginal
    kernelGeometricOriginal circleGeometricOriginal
  have firstPeriod : compared.first = circle :=
    (congrArg (fun actual => actual.first) comparedOriginal).trans periodHeads.1
  have lastPeriod : compared.last = diamondOutput :=
    (congrArg (fun actual => actual.last) comparedOriginal).trans periodHeads.2
  let canonicalReading := compared.onOutputs circle diamondOutput firstPeriod lastPeriod
  let doubledReading : { reading : Equivalence.NamedEquivalent last.name (CoherentNamed.add circle circle).name //
      reading = _ } := ⟨doubled, doubledOriginal⟩
  let twice := (surfaceReading.trans doubledReading.val).trans (doubleComparison circle diamondOutput canonicalReading)
  let reading := Equivalence.NamedEquivalent.transport rfl
    (congrArg (fun count => (intMultiple count diamondOutput).name) Octahedron.euler.symm) twice
  exact ⟨surface, compared, ⟨reading, rfl, rfl, targetWord⟩⟩

/-- The canonical-period adopter retains both completed original observations as complete values. -/
theorem ofObservations_retained :
    let adopted := ofObservations
      source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows
      hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal arcs triangles caps
      triangleOriginal capOriginal triangleExpressions capExpressions triangleFamilies capFamilies trianglePrograms
      capPrograms triangleFactory capFactory rowPrograms scaled values surface surfaceOriginal diamond seed
      firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
      kernels programs kernelsOriginal programsOriginal targetWord diamondHeads kernelHeads programHeads
      diamondHeadsOriginal kernelHeadsOriginal programHeadsOriginal diamondOutput kernelOutput kernelGeometric
      circleGeometric diamondOriginal kernelOriginal circleProgramOriginal kernelGeometricOriginal
      circleGeometricOriginal compared comparedOriginal doubled doubledOriginal
    adopted.1 = surface ∧ adopted.2.1 = compared := by
  let adopted := ofObservations
    source target sourceProgram targetProgram sourceHeads targetHeads sourceOriginal targetOriginal rows
    hemisphere circle first last hemisphereOriginal circleOriginal firstOriginal lastOriginal arcs triangles caps
    triangleOriginal capOriginal triangleExpressions capExpressions triangleFamilies capFamilies trianglePrograms
    capPrograms triangleFactory capFactory rowPrograms scaled values surface surfaceOriginal diamond seed
    firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
    kernels programs kernelsOriginal programsOriginal targetWord diamondHeads kernelHeads programHeads
    diamondHeadsOriginal kernelHeadsOriginal programHeadsOriginal diamondOutput kernelOutput kernelGeometric
    circleGeometric diamondOriginal kernelOriginal circleProgramOriginal kernelGeometricOriginal
    circleGeometricOriginal compared comparedOriginal doubled doubledOriginal
  exact ⟨adopted.2.2.property.1, adopted.2.2.property.2.1⟩

end

end Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Period
