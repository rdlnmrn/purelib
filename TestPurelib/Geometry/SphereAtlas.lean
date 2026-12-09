module

import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.PolynomialForm
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.CertifiedProgram
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Request
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Period
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.CCL.Encoding.Cylinder.Regular
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Space.Sphere.Stereographic.Atlas
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation

/-!
# Same-bank sphere atlas integration and frame correction

The original public cell owner supplies all density programs, coverage,
prepared arcs and circle programs. The atlas retains their actual frame
trace/partial/scan banks. This client consumes the genuine source-integral
certificates, an actual interior correction-source cell, the original
curvature cache and the operational atlas/Euler balances on these same banks.
-/

namespace TestPurelib.Geometry.SphereAtlas

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Surface.Triangulation

/-- A rescaled pole and an affine equator point retain their distinct sphere readings. -/
example : projectivePosition (⟨⟨0, 2⟩, 0⟩ : Projective.Line.GaussianLine) = ⟨0, 0, 1⟩ ∧
    projectivePosition (⟨⟨0, 2⟩, ⟨2, 0⟩⟩ : Projective.Line.GaussianLine) = ⟨0, 1, 0⟩ := by
  decide +kernel

open Purelib.Data.CCL.Encoding.Cylinder (CompletedProjectivePrefixCertificate)

/-- Two readings of the first east block lie in independently chosen disk charts.
The first is the equator at primary coordinate one. The second has opposite coordinate four fifths. -/
example : ((position ⟨1, 0⟩).sub (Opposite.position ⟨4/5, 0⟩)).quadrance ≤ 4 * (1 / 2 : Rational) ^ 1 := by
  let first := CompletedProjectivePrefixCertificate.ofRegular 0 .east 1 (by decide) (by decide)
  let last := CompletedProjectivePrefixCertificate.ofRegular 0 .east ⟨5/4, 0⟩ (by decide) (by decide)
  let primary := Coverage.ofPosition ⟨1, 0⟩ (by decide +kernel)
  let opposite := Coverage.ofOppositePosition ⟨4/5, 0⟩ (by decide +kernel)
  have left := first.val.witnessRealizes
  have right := last.val.witnessRealizes
  rw [first.property.1] at left
  rw [last.property.1] at right
  apply Atlas.prefix_coverage_quadrance left right primary opposite
  · exact Projective.Line.Gaussian.Proj.equivalent_trans first.property.2 (by decide +kernel)
      (Projective.Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) primary.homogeneousCoordinates_valid
  · exact Projective.Line.Gaussian.Proj.equivalent_trans last.property.2 (by decide +kernel)
      (Projective.Line.Gaussian.Proj.affine_hasNonzeroCoordinate _) opposite.homogeneousCoordinates_valid

/-- Complete only the missing numeric area-point chain from the original atlas's retained symbolic owners. -/
private def areaValues (point : Point Rational) :=
  Curvature.Values.ofExpressions Atlas.connectionExpressions point (metric_admitted point)

/-- The same original atlas triangle program integrates its genuine curvature on the retained nonlinear map. -/
private theorem triangleCurvature (index : Quadrant) :
    PolynomialBoundary.Family.Integrates (Integral.triangleFamilies.get index)
    (fun point => Atlas.scaled.curvatureCoefficient.eval
        (Point.environment ((Integral.triangleMaps.get index).eval ⟨point.re, point.im⟩)) *
      (Integral.triangleExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 (Integral.trianglePrograms.get index) :=
  Integral.triangle_curvature_integrates Atlas.scaled areaValues index

/-- The same original atlas cap program integrates its actual sphere curvature on the retained curved-region map. -/
private theorem capCurvature (index : Quadrant) : PolynomialBoundary.Family.Integrates Integral.capFamily
    (fun point => Atlas.scaled.curvatureCoefficient.eval
        (Point.environment ((Integral.capMaps.get index).eval ⟨point.re, point.im⟩)) *
      (Integral.capExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩))
    64 (Integral.capPrograms.get index) :=
  Integral.cap_curvature_integrates Atlas.scaled areaValues index

/-- A supplied original triangle request retains its chosen cache and pays actual curvature error there.

This bound uses that program's own model index and positive request. It
does not identify this stage with any whole-output sampling index.
-/
private theorem triangleRequestedResidual (index : Quadrant) {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared (Integral.trianglePrograms.get index) request)
    (point : Canonical) (inside : Box.unit.Contains point) :
    (Atlas.scaled.curvatureCoefficient.eval
        (Point.environment ((Integral.triangleMaps.get index).eval ⟨point.re, point.im⟩)) *
      (Integral.triangleExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩) -
      (Plane.PolynomialForm.exterior
        (Sector.Triangle.Integral.coefficients (Integral.triangleExpressions.get index) prepared.index)).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 < request.target :=
  (triangleCurvature index).prepared_residual prepared point inside

/-- A supplied original cap request pays genuine curvature error with the same retained selected cache and stage. -/
private theorem capRequestedResidual (index : Quadrant) {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared (Integral.capPrograms.get index) request)
    (point : Canonical) (inside : Box.unit.Contains point) :
    (Atlas.scaled.curvatureCoefficient.eval
        (Point.environment ((Integral.capMaps.get index).eval ⟨point.re, point.im⟩)) *
      (Integral.capExpressions.get index).determinant.eval (Point.environment ⟨point.re, point.im⟩) -
      (Plane.PolynomialForm.exterior (Sector.Cap.Polynomial.coefficients (2 * prepared.index))).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 < request.target :=
  (capCurvature index).prepared_residual prepared point inside

/-- Original ambient chart/face/inverse coverage reads the same actual program-map banks on either hemisphere. -/
example {ambient} (covered : Cells.Dissection.Cover Integral.boundaries ambient) :
    Cells.position covered.2.face
      (Sector.Dissection.Parameters.mapPoint covered.2.2 (Integral.triangleMaps.get (Cells.quadrant covered.2.face))
        (Integral.capMaps.get (Cells.quadrant covered.2.face))) = ambient := Integral.cover_map_position covered

/-- The physical source bank keeps all twelve original source occurrences. -/
example : Atlas.framePrograms.length = 12 := Atlas.framePrograms_length

/-- Every actual physical occurrence admits the same original frame traces and genuine derivative banks. -/
example : FramePath.LoopAdmission Atlas.frameEdges Atlas.framePartials Atlas.framePrograms := Atlas.frame_admission

/-- All twelve actual source occurrences admit the original atlas correction bank on the same original prepared arcs. -/
example : FramePath.FrameLoopAdmission Atlas.frameChange Integral.preparations Atlas.framePrograms :=
  Atlas.frame_source_admission

/-- The independent original scan supplies the opposite Euler count of the actual finite topology owner. -/
example : -Atlas.frameWinding = Octahedron.owner.eulerCharacteristic := Atlas.frameWinding_euler

/-- The actual original source bank supplies its first bounded program occurrence. -/
private theorem nonempty : 0 < Atlas.framePrograms.length := by
  rewrite [Atlas.framePrograms_length]
  decide

/-- Read the same actual first physical program using that original bank's retained bound. -/
private def program := Atlas.framePrograms[0]'nonempty

/-- The genuine original loop admission supplies the same stored first occurrence's actual whole-cell certificate. -/
private theorem admitted : FramePath.RestoredAdmission
    (Atlas.frameEdges.get 0).val (Atlas.framePartials.get 0).val program 0 (1 / 3) := by
  obtain ⟨first, second, third, fourth, order, firstAdmission, _, _, _⟩ := Atlas.frame_admission
  cases firstAdmission with
  | @cons head window tail windows paid remaining =>
    have transfer (original : List RefinementProgram) (bound : 0 < original.length)
        (same : original = ((head :: tail ++ second) ++ third) ++ fourth) :
        FramePath.RestoredAdmission (Atlas.frameEdges.get 0).val (Atlas.framePartials.get 0).val
          (original[0]'bound) 0 (1 / 3) := by
      cases same
      exact paid
    exact transfer Atlas.framePrograms nonempty order

/-- The actual interior source parameter retains its original restoring-coordinate expression. -/
private def time : Rational := (0 + (1 / 2) * (1 / 3)) / (1 - 0 * ((1 / 2) * (1 / 3)))

/-- The original numerical map caches are stored at that same original prepared arc point. -/
private def mapData := Transition.differential (Integral.boundaries.point 0 1 time)
  (Integral.boundaries.arc_overlap 0 time)

/-- The original target metric cache consumes the atlas's same retained expression bank and cached image. -/
private def data := Field.Differential.ofPoint Atlas.metricPartials mapData.image (metric_admitted mapData.image)

/-- The same original metric differential supplies its actual Levi–Civita coefficients. -/
private def connection := Connection.ofDifferential data

/-- The genuine connection partials retain the atlas's same original connection expression bank. -/
private def differential := Connection.Differential.ofConnection Atlas.connectionExpressions data rfl connection

/-- The same supplied differentiated connection determines its actual retained Gaussian curvature. -/
private def curvature := Curvature.ofDifferential differential

/-- The original coordinate frame retains the same metric, density factor and axis. -/
private def frame := densityFactor.frame data

/-- The original actual curvature cache identifies the genuine integrand density at the same retained image. -/
example : Atlas.scaled.curvatureCoefficient.eval (Point.environment mapData.image) =
    Stereographic.density.eval (Point.environment mapData.image) := Atlas.curvature_density curvature

/-- An actual physical program cell admits the same original atlas correction bank at its interior source point. -/
example (depth : Nat) :
    (Circle.Parameter.restore 0).Defined (Cast.Path.ofCoordinate ((1 / 2) * (1 / 3))) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Cast.Path.ofCoordinate (1 / 2)) -
            (⟨(1 / 3) * FramePath.frameRestoredTurning Atlas.frameChange (Integral.preparations.get 0)
              0 ((1 / 2) * (1 / 3)), 0⟩ : Canonical)) ≤ cell.weightedAllowance :=
  FramePath.frame_source_cell Atlas.frameEdges Atlas.framePartials 0 admitted depth (1 / 2) (by decide) (by decide)
    mapData frame connection Atlas.frameChange

/-- Genuine physical correction sources balance the actual original sixteen density-program outputs. -/
private def balance : Equivalence.NamedEquivalent (CoherentNamed.add Atlas.densityOutput Atlas.frameOutput).name
    (CoherentNamed.Coherence.exact 0).name := Atlas.source_balance

/-- The actual source-integral output has the independent original Euler multiplicity of its original circle source. -/
private def euler_period : Equivalence.NamedEquivalent Atlas.densityOutput.name
    (intMultiple Octahedron.owner.eulerCharacteristic Atlas.circleOutput).name := Atlas.euler_period

/-- The retained original curvature/frame balance supplies a finite comparison at every requested squared tolerance.

Both starting states belong to the actual whole named outputs. Their paid
later sample indices remain separate from each independent area program's
selected model/cache index in the curvature residuals above.
-/
private def balanceAt (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    Equivalence.Comparison
      (Name.Sampling.approximation (CoherentNamed.add Atlas.densityOutput Atlas.frameOutput).name)
      (Name.Sampling.approximation (CoherentNamed.Coherence.exact 0).name)
      leftStart rightStart target :=
  balance.compare leftStart rightStart target positive

namespace CanonicalPeriod

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn.Basic
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

/-- Retain an independent original four-side canonical D1 geometry bank. -/
private def curves := vectorOfFn diamondSide

/-- The actual original side preparations retain their genuine quotient derivative caches. -/
private def preparations := DependentVector.ofFn fun index : Quadrant => Prepared.ofCurve (curves index) 0 1

/-- The independent canonical source adopts those same four curves and preparations. -/
private def canonical := Diamond.Source.ofPrepared 1 (by decide) curves (vectorOfFn_apply _) preparations

/-- Materialize each actual canonical output observation once in the same ordered side bank. -/
private def canonicalHeads := vectorOfFn fun index : Quadrant => (canonical.programs index).output

/-- Each cached canonical head reads its same original program output. -/
private theorem canonicalHeads_original (index : Quadrant) :
    canonicalHeads index = (canonical.programs index).output := vectorOfFn_apply _ index

/-- Fold only the supplied canonical heads into the independently retained actual period output. -/
private def canonicalOutput := Coherent.Additive.Sum.sumList
  [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3]

/-- The independent canonical whole fold retains its original ordered program-bank identity. -/
private theorem canonicalOutput_original : canonicalOutput = RefinementProgram.outputSum canonical.word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3] =
    Coherent.Additive.Sum.sumList [(canonical.programs 0).output, (canonical.programs 1).output,
      (canonical.programs 2).output, (canonical.programs 3).output]
  rewrite [canonicalHeads_original 0, canonicalHeads_original 1, canonicalHeads_original 2, canonicalHeads_original 3]
  rfl

/-- Adopt the original public circle-kernel program as the independent intermediate controller. -/
private def kernel := Circle.Source.program

/-- Retain that one kernel controller's actual output observation once. -/
private def kernelHead := kernel.output

/-- Four original occurrences share the same retained independent kernel controller. -/
private def kernels := [kernel, kernel, kernel, kernel]

/-- Each bounded kernel occurrence reads the same retained output head. -/
private def kernelHeads := vectorOfFn fun _index : Fin kernels.length => kernelHead

/-- The shared kernel observations have their exact original bounded program parents. -/
private theorem kernelHeads_original (index : Fin kernels.length) :
    kernelHeads index = (kernels[index.val]'index.isLt).output := by
  change (vectorOfFn fun _index : Fin kernels.length => kernelHead) index = _
  rewrite [vectorOfFn_apply]
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => rfl
  | succ first =>
    cases first with
    | zero => rfl
    | succ second =>
      cases second with
      | zero => rfl
      | succ third =>
        cases third with
        | zero => rfl
        | succ fourth =>
          exact (Nat.not_lt_zero fourth (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))).elim

/-- Sum the same retained kernel head at its four actual ordered occurrences. -/
private def kernelOutput := Coherent.Additive.Sum.sumList [kernelHead, kernelHead, kernelHead, kernelHead]

/-- The shared kernel fold retains its exact original program-word identity. -/
private theorem kernelOutput_original : kernelOutput = RefinementProgram.outputSum kernels := rfl

/-- Retain the independent kernel bank's actual whole geometric model view. -/
private def kernelGeometric := RefinementProgram.geometricSum kernels

/-- Materialize the original atlas circle head observations at their same twelve bounded occurrences. -/
private def circleHeads := vectorOfFn fun index : Fin Integral.realPeriodPrograms.length =>
  (Integral.realPeriodPrograms[index.val]'index.isLt).output

/-- The atlas head observations keep their original ordered scaled-program parents. -/
private theorem circleHeads_original (index : Fin Integral.realPeriodPrograms.length) :
    circleHeads index = (Integral.realPeriodPrograms[index.val]'index.isLt).output := vectorOfFn_apply _ index

/-- The canonical comparison adopts the original whole outputs on both sides. -/
private def compared := Atlas.Period.compare canonical kernel Circle.Source.admitted ⟨kernels, rfl⟩
  ⟨canonicalHeads, canonicalHeads_original⟩ ⟨kernelHeads, kernelHeads_original⟩ ⟨circleHeads, circleHeads_original⟩
  ⟨canonicalOutput, canonicalOutput_original⟩ ⟨kernelOutput, kernelOutput_original⟩
  ⟨kernelGeometric, rfl⟩ ⟨Integral.periodSource, Integral.periodSource_eq⟩

example : compared.val.first = Atlas.circleOutput ∧ compared.val.last = canonicalOutput := compared.property

/-- The actual sixteen density sources realize two periods of the independently admitted canonical source. -/
private def curvaturePeriod : Name.Coherent.Law.Basic.BitLaw Atlas.densityOutput (intMultiple 2 canonicalOutput) :=
  Atlas.Period.curvature_period canonical kernel Circle.Source.admitted ⟨kernels, rfl⟩
    ⟨canonicalHeads, canonicalHeads_original⟩ ⟨kernelHeads, kernelHeads_original⟩ ⟨circleHeads, circleHeads_original⟩
    ⟨canonicalOutput, canonicalOutput_original⟩ ⟨kernelOutput, kernelOutput_original⟩
    ⟨kernelGeometric, rfl⟩ ⟨Integral.periodSource, Integral.periodSource_eq⟩

/-- The same saved canonical-period controller pays arbitrary whole-output starts and positive squared targets.

The source is the original sixteen atlas area outputs, now with their
genuine same-bank curvature meanings. The independent canonical output,
all original heads/geometries and the saved comparison controller remain
unchanged; no period or integer is inferred from a projected endpoint.
-/
private def curvaturePeriodAt (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    Equivalence.Comparison
      (Name.Sampling.approximation Atlas.densityOutput.name)
      (Name.Sampling.approximation (intMultiple 2 canonicalOutput).name)
      leftStart rightStart target :=
  curvaturePeriod.equivalent.compare leftStart rightStart target positive

open Name.Coherent.CCL Name.Coherent.CCL.Cursor.Basic in
/-- The original curvature and doubled canonical outputs retain their own parser and chordal bounds
after independent bit schedules and a common accuracy request. -/
private def curvaturePrefixes (left right : List ChannelCursor.RequestStep) (target : Rational)
    (positive : 0 < target) (bits : Nat) :
    Request.CompatibleRequests (ChannelCursor.initial Atlas.densityOutput)
      (ChannelCursor.initial (intMultiple 2 canonicalOutput)) left right target positive bits :=
  curvaturePeriod.request left right target positive bits

end CanonicalPeriod

end TestPurelib.Geometry.SphereAtlas
