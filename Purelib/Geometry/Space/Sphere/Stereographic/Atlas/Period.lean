module

public import Purelib.Geometry.Space.Sphere.Stereographic.Atlas
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Add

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

variable (canonical : DiamondSource 1) (kernel : RefinementProgram)
    (admitted : kernel.Admits (fun time => Circle.kernel.eval (Cast.Path.ofCoordinate time)))
    (kernels : List RefinementProgram)
    (kernels_original : kernels = [kernel, kernel, kernel, kernel])
    (canonicalHeads : VectorData CoherentNamed 4)
    (kernelHeads : VectorData CoherentNamed kernels.length)
    (circleHeads : VectorData CoherentNamed Integral.realPeriodPrograms.length)
    (canonicalHeads_original : ∀ index : Quadrant, canonicalHeads index = (canonical.programs index).output)
    (kernelHeads_original : ∀ index : Fin kernels.length,
      kernelHeads index = (kernels[index.val]'index.isLt).output)
    (circleHeads_original : ∀ index : Fin Integral.realPeriodPrograms.length,
      circleHeads index = (Integral.realPeriodPrograms[index.val]'index.isLt).output)
    (canonicalOutput kernelOutput : CoherentNamed)
    (kernelGeometric circleGeometric : GeometricApproximation)
    (canonicalOutput_original : canonicalOutput = RefinementProgram.outputSum canonical.word)
    (kernelOutput_original : kernelOutput = RefinementProgram.outputSum kernels)
    (kernelGeometric_original : kernelGeometric = RefinementProgram.geometricSum kernels)
    (circleGeometric_original : circleGeometric = RefinementProgram.geometricSum Integral.realPeriodPrograms)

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
def compare : RefinementProgram.OutputSumComparison Integral.realPeriodPrograms canonical.word :=
  Circle.Logarithm.unitLoop_diamond_compare canonical Integral.seed
    (circleDifferentials 0) (circleDifferentials 1) (circleDifferentials 2) (circleDifferentials 3)
    kernel admitted kernels Integral.realPeriodPrograms kernels_original
    programs_original
    canonicalHeads kernelHeads circleHeads canonicalHeads_original kernelHeads_original circleHeads_original
    canonicalOutput kernelOutput circleOutput kernelGeometric circleGeometric
    canonicalOutput_original kernelOutput_original circleOutput_eq kernelGeometric_original circleGeometric_original

/-- The genuine canonical comparison retains both original supplied output observations exactly. -/
theorem compare_original :
    (compare canonical kernel admitted kernels kernels_original canonicalHeads kernelHeads circleHeads
      canonicalHeads_original kernelHeads_original circleHeads_original canonicalOutput kernelOutput
      kernelGeometric circleGeometric canonicalOutput_original kernelOutput_original
      kernelGeometric_original circleGeometric_original).first = circleOutput ∧
    (compare canonical kernel admitted kernels kernels_original canonicalHeads kernelHeads circleHeads
      canonicalHeads_original kernelHeads_original circleHeads_original canonicalOutput kernelOutput
      kernelGeometric circleGeometric canonicalOutput_original kernelOutput_original
      kernelGeometric_original circleGeometric_original).last = canonicalOutput :=
  Circle.Logarithm.unitLoop_diamond_compare_original canonical Integral.seed
    (circleDifferentials 0) (circleDifferentials 1) (circleDifferentials 2) (circleDifferentials 3)
    kernel admitted kernels Integral.realPeriodPrograms kernels_original
    programs_original
    canonicalHeads kernelHeads circleHeads canonicalHeads_original kernelHeads_original circleHeads_original
    canonicalOutput kernelOutput circleOutput kernelGeometric circleGeometric
    canonicalOutput_original kernelOutput_original circleOutput_eq kernelGeometric_original circleGeometric_original

/-- The original sphere curvature output is twice the independently admitted canonical D1 period.

The original density-model certificates and finite triangle/cap cancellation
supply the curvature-to-circle factor first. Genuine original circle and
canonical source admissions supply its independent period interpretation.
The sphere's induced metric, map coverage, source programs and Euler count
are retained unchanged; no desired balance or integer equality is an input.
-/
def curvature_period : Equivalence.NamedEquivalent densityOutput.name (intMultiple 2 canonicalOutput).name :=
  let retained := compare canonical kernel admitted kernels kernels_original canonicalHeads kernelHeads circleHeads
    canonicalHeads_original kernelHeads_original circleHeads_original canonicalOutput kernelOutput
    kernelGeometric circleGeometric canonicalOutput_original kernelOutput_original
    kernelGeometric_original circleGeometric_original
  have original := compare_original canonical kernel admitted kernels kernels_original
    canonicalHeads kernelHeads circleHeads canonicalHeads_original kernelHeads_original circleHeads_original
    canonicalOutput kernelOutput kernelGeometric circleGeometric canonicalOutput_original kernelOutput_original
    kernelGeometric_original circleGeometric_original
  let last := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent retained.first.name name)
    retained.equivalent (congrArg CoherentNamed.name original.2)
  let first := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent name canonicalOutput.name)
    last (congrArg CoherentNamed.name original.1)
  density_multiple.trans (natMultiple_respects circleOutput canonicalOutput first 2)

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
variable (hemisphereOriginal : hemisphere = Sum.sumList ((Surface.hemisphereCells source).map sourceHeads))
variable (circleOriginal : circle = Sum.sumList ((Surface.hemisphereCells target).map targetHeads))
variable (firstOriginal : first = Sum.sumList ((Surface.cells source).map sourceHeads))
variable (lastOriginal : last = Sum.sumList ((Surface.cells target).map targetHeads))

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

variable (surface : Surface.CurvatureComparison source target sourceProgram targetProgram
    triangles caps triangleExpressions capExpressions triangleFamilies capFamilies trianglePrograms capPrograms scaled)
variable (surfaceOriginal : surface = Surface.ofPrograms source target sourceProgram targetProgram
    sourceHeads targetHeads sourceOriginal targetOriginal rows hemisphere circle first last hemisphereOriginal
    circleOriginal firstOriginal lastOriginal arcs triangles caps triangleOriginal capOriginal triangleExpressions
    capExpressions triangleFamilies capFamilies trianglePrograms capPrograms triangleFactory capFactory rowPrograms
    scaled values)
variable (diamond : DiamondSource 1)
variable (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
variable (firstDifferential : RationalCurve.Differential (Circle.circle 1))
variable (secondDifferential : RationalCurve.Differential (Circle.circle Constants.imaginaryUnit))
variable (thirdDifferential : RationalCurve.Differential (Circle.circle (-1)))
variable (fourthDifferential : RationalCurve.Differential (Circle.circle (-Constants.imaginaryUnit)))
variable (kernelProgram : RefinementProgram)
variable (kernelAdmitted : kernelProgram.Admits (fun time => Circle.kernel.eval (Cast.Path.ofCoordinate time)))
variable (kernels programs : List RefinementProgram)
variable (kernelsOriginal : kernels = [kernelProgram, kernelProgram, kernelProgram, kernelProgram])
variable (programsOriginal : programs = (Circle.Logarithm.unitLoop seed).2.programs.map
    (fun program => program.scale (⟨0, -1⟩ : Canonical)))
variable (targetWord : (Surface.hemisphereCells target).map targetProgram = programs)
variable (diamondHeads : VectorData CoherentNamed 4)
variable (kernelHeads : VectorData CoherentNamed kernels.length)
variable (programHeads : VectorData CoherentNamed programs.length)
variable (diamondHeadsOriginal : ∀ index : Quadrant, diamondHeads index = (diamond.programs index).output)
variable (kernelHeadsOriginal : ∀ index : Fin kernels.length,
    kernelHeads index = (kernels[index.val]'index.isLt).output)
variable (programHeadsOriginal : ∀ index : Fin programs.length,
    programHeads index = (programs[index.val]'index.isLt).output)
variable (diamondOutput kernelOutput : CoherentNamed)
variable (kernelGeometric circleGeometric : GeometricApproximation)
variable (diamondOriginal : diamondOutput = RefinementProgram.outputSum diamond.word)
variable (kernelOriginal : kernelOutput = RefinementProgram.outputSum kernels)
variable (circleProgramOriginal : circle = RefinementProgram.outputSum programs)
variable (kernelGeometricOriginal : kernelGeometric = RefinementProgram.geometricSum kernels)
variable (circleGeometricOriginal : circleGeometric = RefinementProgram.geometricSum programs)
variable (compared : RefinementProgram.OutputSumComparison programs diamond.word)
variable (comparedOriginal : compared = Circle.Logarithm.unitLoop_diamond_compare diamond seed
    firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram kernelAdmitted
    kernels programs kernelsOriginal programsOriginal diamondHeads kernelHeads programHeads
    diamondHeadsOriginal kernelHeadsOriginal programHeadsOriginal diamondOutput kernelOutput circle
    kernelGeometric circleGeometric diamondOriginal kernelOriginal circleProgramOriginal
    kernelGeometricOriginal circleGeometricOriginal)
variable (doubled : Equivalence.NamedEquivalent last.name (CoherentNamed.add circle circle).name)
variable (doubledOriginal : doubled = Sum.append_ofObservations targetHeads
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
  have firstHead : surface.val.1 = first := (congrArg (fun actual => actual.1) surfaceValue).trans sourceHeads.1
  have lastHead : surface.val.2.1 = last := (congrArg (fun actual => actual.2.1) surfaceValue).trans sourceHeads.2
  let surfaceEnd := Eq.ndrec (motive := fun actual =>
    Equivalence.NamedEquivalent surface.val.1.name actual.name) surface.val.2.2.val lastHead
  let surfaceReading := Eq.ndrec (motive := fun actual =>
    Equivalence.NamedEquivalent actual.name last.name) surfaceEnd firstHead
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
  let canonicalEnd := Eq.ndrec (motive := fun actual =>
    Equivalence.NamedEquivalent compared.first.name actual.name) compared.equivalent lastPeriod
  let canonicalReading := Eq.ndrec (motive := fun actual =>
    Equivalence.NamedEquivalent actual.name diamondOutput.name) canonicalEnd firstPeriod
  let doubledReading := Eq.ndrec (motive := fun actual =>
    Equivalence.NamedEquivalent last.name (CoherentNamed.add circle circle).name)
    doubled doubledOriginal
  let twoPeriods := Congruence.coherentAdd_respects circle diamondOutput circle diamondOutput
    canonicalReading canonicalReading
  let normalization := Congruence.coherentAdd_respects diamondOutput diamondOutput diamondOutput
    (CoherentNamed.add diamondOutput (CoherentNamed.Coherence.exact 0))
    (Equivalence.NamedEquivalent.refl _) (Arithmetic.Add.coherentAdd_zero_right diamondOutput).symm
  let twice : Equivalence.NamedEquivalent first.name (intMultiple 2 diamondOutput).name :=
    (surfaceReading.trans doubledReading).trans (twoPeriods.trans normalization)
  have euler : (2 : Int) = Octahedron.owner.eulerCharacteristic := Octahedron.euler.symm
  let reading := Eq.ndrec (motive := fun count => Equivalence.NamedEquivalent first.name
    (intMultiple count diamondOutput).name) twice euler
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
