module

public import Purelib.Examples.Geometry.Sphere.FrameSources.ChordPrograms
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Geometry.Surfaces.Atlas.Coverage
import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Polynomial.Dense.Basic
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Plane.Turn.Path.Expression
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Vertex
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Area
import Purelib.Geometry.Plane.Metric.Connection.Differential
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word
import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word.Area
import Purelib.Geometry.Plane.Point.RationalMap.InverseDerivatives
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Tactic.Ring
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.List.Path
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

/-!
# Reference Curved Phi Physical on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

section

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)

/-- The actual scan cover retains the old whole source and only its missing restricted source caches. -/
public abbrev AngularCover (quarter : Quadrant) (index : Fin 6) (image : Image quarter index false)
    (scan : Comparison image.2.edge 1)
    (source : Prepared.HornerSource image.2 scan.interval (sourceClearance quarter index image).bound 1) :=
  CoverSources image.2 scan.interval scan.traversal.cover scan.traversal.cover.leaves
    (fun leaf => (scan.traversal.cover.leaves[leaf.val]'leaf.isLt).interval)
    source.raw (sourceClearance quarter index image).bound
    (source.bounds.real.value + source.bounds.imaginary.value)
    ((source.bounds.real.value + source.bounds.imaginary.value) *
      (source.bounds.realDerivative.value + source.bounds.imaginaryDerivative.value))

/-- Complete the actual scanned cover from the original source tuple without replaying its programme or observation. -/
private def angularCover (quarter : Quadrant) (index : Fin 6) (image : Image quarter index false)
    (scan : Comparison image.2.edge 1)
    (source : Prepared.HornerSource image.2 scan.interval (sourceClearance quarter index image).bound 1) :
    AngularCover quarter index image scan source := by
  let cover := scan.traversal.cover
  let physical (leaf : Fin cover.leaves.length) := (cover.leaves[leaf.val]'leaf.isLt).interval
  have endpoints (leaf : Fin cover.leaves.length) :
      scan.interval.Contains (physical leaf).start ∧ scan.interval.Contains (physical leaf).finish := by
    have actual := cover.leaves_bounds _ (List.getElem_mem leaf.isLt)
    exact ⟨⟨actual.1, (cover.leaves[leaf.val]'leaf.isLt).1.valid.trans actual.2⟩,
      ⟨actual.1.trans (cover.leaves[leaf.val]'leaf.isLt).1.valid, actual.2⟩⟩
  let upper := source.bounds.real.value + source.bounds.imaginary.value
  let reciprocal := upper⁻¹
  let block := Contraction.block (sourceClearance quarter index image).bound upper
  exact CoverSources.prepareOfWhole image.2 scan.interval cover cover.leaves rfl physical (fun _ => rfl)
    scan.interval source.partials source.bounds.real source.bounds.imaginary
    source.bounds.realDerivative source.bounds.imaginaryDerivative
    source.bounds.real_eq source.bounds.imaginary_eq
    source.bounds.realDerivative_eq source.bounds.imaginaryDerivative_eq
    (fun leaf => (endpoints leaf).1) (fun leaf => (endpoints leaf).2)
    (sourceClearance quarter index image).bound (sourceClearance quarter index image).positive
    (angular_source_lower quarter index image scan) source.raw source.raw_eq
    reciprocal rfl block rfl (Prepared.HornerSource.source source)
    (Prepared.HornerSource.source source).program.output rfl

/-- The new cover returns the same original whole source object. -/
private theorem angularCover_whole (quarter : Quadrant) (index : Fin 6) (image : Image quarter index false)
    (scan : Comparison image.2.edge 1)
    (source : Prepared.HornerSource image.2 scan.interval (sourceClearance quarter index image).bound 1) :
    (angularCover quarter index image scan source).whole = Prepared.HornerSource.source source := by
  dsimp only [angularCover]
  apply CoverSources.prepareOfWhole_whole

/-- The complete original cover row retains the same saved whole source at every occurrence. -/
public abbrev AngularCovers (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  {retained : DependentVector (fun index : Fin 6 =>
    AngularCover quarter index (images.get index) (scans.get index) (sources.get index)) //
    ∀ index, (retained.get index).whole = Prepared.HornerSource.source (sources.get index)}

/-- Adopt the complete original-whole cover row before constructing missing restrictions or leaf heads. -/
public def prepareAngularCovers (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (saved : Option (AngularCovers quarter images scans sources)) : AngularCovers quarter images scans sources :=
  match saved with
  | some retained => retained
  | none =>
    let retained := DependentVector.ofFn fun index =>
      angularCover quarter index (images.get index) (scans.get index) (sources.get index)
    ⟨retained, fun index =>
      (congrArg (fun bank : AngularCover quarter index (images.get index) (scans.get index) (sources.get index) =>
        bank.whole) (DependentVector.ofFn_get _ index)).trans
          (angularCover_whole quarter index (images.get index) (scans.get index) (sources.get index))⟩

/-- A supplied cover row is returned without rebuilding its restrictions. -/
public theorem prepareAngularCovers_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (saved : AngularCovers quarter images scans sources) :
    prepareAngularCovers quarter images scans sources (some saved) = saved := (rfl)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Examples.Geometry.Sphere.Ordinary
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)

/-- The exact original complete image row is retained behind a compact parent type. -/
@[expose] public def CoveredImages (quarter : Quadrant) :=
  DependentVector (fun index : Fin 6 => Image quarter index false)

/-- The exact original independent scanner row keeps those same image parents. -/
@[expose] public def CoveredScans (quarter : Quadrant) (images : CoveredImages quarter) :=
  DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1)

/-- The original complete angular source row retains both same original parent rows. -/
@[expose] public def CoveredSources (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) := AngularSources quarter images scans

/-- Read the original image curves as one compact indexed parent column. -/
@[expose] public def coveredCurves (quarter : Quadrant) (images : CoveredImages quarter) :=
  fun index : Fin 6 => (images.get index).1.horizontal.curve

/-- Read the original preparations without replacing their original curve parents. -/
@[expose] public def coveredRoots (quarter : Quadrant) (images : CoveredImages quarter) :
    ∀ index : Fin 6, Prepared (coveredCurves quarter images index) 0 1 :=
  fun index => (images.get index).2

/-- Read the original scanner column at those exact same preparations. -/
@[expose] public def coveredScans (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) :
    ∀ index : Fin 6, Comparison (coveredRoots quarter images index).edge 1 := scans.get

/-- Read the same original programmes as an indexed parent column. -/
@[expose] public def coveredPrograms (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  imageAngularProgram quarter images scans sources

/-- Read the same complete original observations with their programme parents retained. -/
@[expose] public def coveredObservations (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :
    ∀ index : Fin 6, (coveredPrograms quarter images scans sources index).Observation :=
  imageAngularObservation quarter images scans sources

/-- The same complete chronological observation fold remains one compact original parent. -/
@[expose] public def CoveredWhole (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  AngularFold quarter images scans sources

/-- The exact original parent columns index the general retained word operation. -/
@[expose] public def CoveredWordInputs (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (whole : CoveredWhole quarter images scans sources) :=
  Chords.WordInputs (count := 6) (parameter := (1 : Rational))
    (curves := coveredCurves quarter images) (starts := fun _ => 0) (stops := fun _ => 1)
    (coveredRoots quarter images) (coveredScans quarter images scans)
    (coveredPrograms quarter images scans sources) (coveredObservations quarter images scans sources)
    Realized.Canonical.canonical Closed.canonicalPeriod Realized.Canonical.canonicalFolds whole

/-- Read the same retained partial column without reopening its dependent source tuple. -/
private def coveredPartials (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  fun index : Fin 6 => (sources.get index).partials

/-- The saved partial column is the original prepared edge derivative bank. -/
private theorem coveredPartials_original (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) (index : Fin 6) :
    coveredPartials quarter images scans sources index = (images.get index).2.edge.derivatives :=
  (sources.get index).partials_eq

/-- Read the original raw expression column from the retained source tuples. -/
private def coveredRaw (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  fun index : Fin 6 => (sources.get index).raw

/-- The saved raw column keeps its exact original formal-derivative expression equation. -/
private theorem coveredRaw_original (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) (index : Fin 6) :
    coveredRaw quarter images scans sources index =
      (images.get index).2.turningExpression (coveredPartials quarter images scans sources index) 1 :=
  (sources.get index).raw_eq

/-- Read the same actual original image clearance floor column. -/
private def coveredFloors (quarter : Quadrant) (images : CoveredImages quarter) :=
  fun index : Fin 6 => (sourceClearance quarter index (images.get index)).bound

/-- Read the upper column from its original retained coordinate Horner values. -/
private def coveredUppers (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  fun index : Fin 6 => (sources.get index).bounds.real.value + (sources.get index).bounds.imaginary.value

/-- Read the numerator budget column from those same original Horner and derivative values. -/
private def coveredNumerators (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans) :=
  fun index : Fin 6 => coveredUppers quarter images scans sources index *
    ((sources.get index).bounds.realDerivative.value + (sources.get index).bounds.imaginaryDerivative.value)

/-- Read an original scanned leaf interval with its retained finite bound. -/
private def coveredPhysical (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) :=
  fun (index : Fin 6) (leaf : Fin (scans.get index).traversal.cover.leaves.length) =>
    ((scans.get index).traversal.cover.leaves[leaf.val]'leaf.isLt).interval

/-- The original scanner interval supplies genuine unit-time denominator domains. -/
private theorem coveredDomains (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (index : Fin 6) (time : Rational)
    (inside : (scans.get index).interval.Contains time) :
    (images.get index).1.horizontal.curve.denominatorAt time ≠ 0 :=
  source_image_defined quarter index (images.get index) time
    (Eq.mp (congrArg (fun value : Rational => value ≤ time)
      ((scans.get index).start_eq.trans (images.get index).2.edge_start)) inside.1)
    (Eq.mp (congrArg (fun value : Rational => time ≤ value)
      ((scans.get index).stop_eq.trans (images.get index).2.edge_stop)) inside.2)

/-- The original configured period programme keeps its complete factory readback. -/
public theorem coveredPeriod_original : Closed.canonicalPeriod = Realized.Canonical.canonical.periodProgram :=
  Eq.refl Closed.canonicalPeriod

/-- The original configured period view retains its same complete geometric fold. -/
private theorem coveredPeriod_geometric : Realized.Canonical.canonicalFolds.2 =
    RefinementProgram.geometricSum Realized.Canonical.canonical.word :=
  Eq.refl Realized.Canonical.canonicalFolds.2

/-- The original configured output fold keeps its existing source-word factory certificate. -/
private theorem coveredPeriod_output : Realized.Canonical.canonicalFolds.1 =
    RefinementProgram.outputSum Realized.Canonical.canonical.word :=
  Realized.Canonical.canonicalOutput_original

/-- Construct the covered word from its original source observations and whole fold.

Each original source is restricted to its saved scan cover once. The word
construction adopts those covers, the supplied complete observations and the
supplied chronological fold while preparing its chord and endpoint caches.
Every original chord uses its source-derived signed coordinate cover.
-/
@[noinline] public def prepareCoveredWordFromCovers (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (whole : CoveredWhole quarter images scans sources) (covers : AngularCovers quarter images scans sources) :
    CoveredWordInputs quarter images scans sources whole :=
  Chords.WordInputs.ofCoversSelecting (roots := coveredRoots quarter images)
    (scans := coveredScans quarter images scans)
    (positive := by decide) (defined := coveredDomains quarter images scans) (proper := fun _ => by decide)
    (canonical := Realized.Canonical.canonical) (heads := Realized.Canonical.canonicalHeads)
    (headsOriginal := fun index => Purelib.Data.Vector.Basic.vectorOfFn_apply _ index)
    (period := Realized.Canonical.canonicalFolds) (periodOriginal := coveredPeriod_output)
    (periodGeometric := coveredPeriod_geometric) (fun _ _ => true)
    covers.val (coveredPartials quarter images scans sources)
    (coveredPartials_original quarter images scans sources) (coveredRaw_original quarter images scans sources)
    (coveredPrograms quarter images scans sources) (imageAngularProgram_admitted quarter images scans sources)
    (coveredObservations quarter images scans sources) whole

/-- The covered word retains the supplied original cover bank at each occurrence. -/
public theorem prepareCoveredWordFromCovers_bank (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (whole : CoveredWhole quarter images scans sources) (covers : AngularCovers quarter images scans sources)
    (index : Fin 6) :
    HEq (((prepareCoveredWordFromCovers quarter images scans sources whole covers).segments index).cover.bank)
      (covers.val.get index) := by
  exact Chords.WordInputs.ofCoversSelecting_bank (roots := coveredRoots quarter images)
    (scans := coveredScans quarter images scans) (positive := by decide)
    (defined := coveredDomains quarter images scans) (proper := fun _ => by decide)
    (canonical := Realized.Canonical.canonical) (heads := Realized.Canonical.canonicalHeads)
    (headsOriginal := fun entry => Purelib.Data.Vector.Basic.vectorOfFn_apply _ entry)
    (period := Realized.Canonical.canonicalFolds) (periodOriginal := coveredPeriod_output)
    (periodGeometric := coveredPeriod_geometric) (fun _ _ => true)
    covers.val (coveredPartials quarter images scans sources)
    (coveredPartials_original quarter images scans sources) (coveredRaw_original quarter images scans sources)
    (coveredPrograms quarter images scans sources) (imageAngularProgram_admitted quarter images scans sources)
    (coveredObservations quarter images scans sources) whole index

/-- Construct missing cover restrictions before building the same original covered word. -/
@[noinline] public def prepareCoveredWord (quarter : Quadrant) (images : CoveredImages quarter)
    (scans : CoveredScans quarter images) (sources : CoveredSources quarter images scans)
    (whole : CoveredWhole quarter images scans sources) : CoveredWordInputs quarter images scans sources whole :=
  let covers := prepareAngularCovers quarter images scans sources none
  prepareCoveredWordFromCovers quarter images scans sources whole covers

-- Retain the original computed owners while elaborating this new cache constructor.
attribute [local irreducible] rays matrices floors sourceClearance
attribute [local irreducible] Realized.Canonical.canonical Realized.Canonical.canonicalFolds
attribute [local irreducible] Realized.Canonical.canonicalHeads Closed.canonicalPeriod

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings

/-- The same actual Phi preparations, independent scans and original observations derive the retained period. -/
@[noinline] private def covered_image_period (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter)
    (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole) (rows : input.Readings) :
    NamedEquivalent whole.value.name Realized.Canonical.canonicalFolds.1.name := by
  have joined := source_direction_meetings quarter images scans
  have meetings (left right : Fin 6) (adjacent : left.val + 1 = right.val) :
      (scans.get left).traversal.terminal.direction = (scans.get right).traversal.initial.direction := by
    have finite : left = 0 ∧ right = 1 ∨ left = 1 ∧ right = 2 ∨ left = 2 ∧ right = 3 ∨
        left = 3 ∧ right = 4 ∨ left = 4 ∧ right = 5 :=
      (by decide : ∀ left right : Fin 6, left.val + 1 = right.val →
        left = 0 ∧ right = 1 ∨ left = 1 ∧ right = 2 ∨ left = 2 ∧ right = 3 ∨
          left = 3 ∧ right = 4 ∨ left = 4 ∧ right = 5) left right adjacent
    rcases finite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact joined.1
    · exact joined.2.1
    · exact joined.2.2.1
    · exact joined.2.2.2.1
    · exact joined.2.2.2.2.1
  exact input.period_from rows 0 5 rfl rfl meetings joined.2.2.2.2.2
    (source_closed_path quarter images scans) (source_full_turn quarter phase images scans)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.ChordPrograms.Weighted.Readings
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- Native Green cells and side jets use the independently read original image word for their physical period. -/
@[noinline] private def covered_native_physical_period (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole) (rows : input.Readings)
    (retained : NativeSideComparisons quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output))) :
    NamedEquivalent (CoherentNamed.add
      (CoherentNamed.add (positiveCurvature quarter) nativeIntrinsicFold.value) exterior).name
      Realized.Canonical.canonicalFolds.1.name := by
  let period := covered_image_period quarter phase images scans sources whole input rows

  let source := fun _ : Fin 3 => Phases.Source.program
  let angular := fun side : Fin 3 => imageAngularProgram quarter images scans sources (sideSlot side)
  let sourceHeads := fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.output
  let angularHeads := fun side : Fin 3 => (imageAngularObservation quarter images scans sources (sideSlot side)).output
  let connectionHeads := fun side : Fin 3 => (connectionObservation quarter side).output
  let sourceOriginal := fun _ : Fin 3 => PhysicalSources.Intrinsic.zeroObserved.output_original
  let angularOriginal := fun side : Fin 3 =>
    (imageAngularObservation quarter images scans sources (sideSlot side)).output_original
  let connectionOriginal := fun side : Fin 3 => (connectionObservation quarter side).output_original
  have firstWhole : nativeIntrinsicFold.value = RefinementProgram.outputSum ([0, 1, 2].map source) :=
    RefinementProgram.observedFold_output source (fun _ => PhysicalSources.Intrinsic.zeroObserved)
      [0, 1, 2] nativeIntrinsicFold
  have secondWhole : native.1 = RefinementProgram.outputSum ([0, 1, 2].map angular) :=
    native.2.property.trans
      (Surface.Programs.headWord angular RefinementProgram.output angularHeads angularOriginal [0, 1, 2])
  have thirdWhole : connectionWhole quarter =
      RefinementProgram.outputSum ([0, 1, 2].map (connectionProgram quarter)) :=
    (connectionSums.get quarter).first_eq
  let compared := fun side : Fin 3 => fun _member : side ∈ [0, 1, 2] => retained.get side
  let boundary := RefinementProgram.outputSum_add_ofWholeObservations source angular (connectionProgram quarter)
    sourceHeads angularHeads connectionHeads sourceOriginal angularOriginal connectionOriginal [0, 1, 2] compared
    nativeIntrinsicFold.value native.1 (connectionWhole quarter) firstWhole secondWhole thirdWhole
  have readings := RefinementProgram.outputSum_add_ofWholeObservations_outputs
    source angular (connectionProgram quarter) sourceHeads angularHeads connectionHeads
    sourceOriginal angularOriginal connectionOriginal [0, 1, 2] compared
    nativeIntrinsicFold.value native.1 (connectionWhole quarter) firstWhole secondWhole thirdWhole
  have addition : NamedEquivalent nativeIntrinsicFold.value.name
      (CoherentNamed.add native.1 (connectionWhole quarter)).name :=
    Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
      readings.1 (congrArg₂ CoherentNamed.add readings.2.1 readings.2.2)) boundary.equivalent
  let zero := CoherentNamed.Coherence.exact 0
  let stokes := (nativeAreaBoundaries.get quarter).trans
    (Arithmetic.Add.coherentAdd_zero_right (connectionWhole quarter)).symm
  let frameBoundary := addition.trans
    (Congruence.coherentAdd_respects native.1 native.1 (connectionWhole quarter)
      (CoherentNamed.add (connectionWhole quarter) zero) (NamedEquivalent.refl _)
      (Arithmetic.Add.coherentAdd_zero_right (connectionWhole quarter)).symm)
  let assembled := Geodesic.Source.frame_cancel (areaWhole quarter) (positiveCurvature quarter)
    nativeIntrinsicFold.value native.1 (connectionWhole quarter) zero zero exterior
    (positiveCurvature_original quarter) stokes frameBoundary
  let reduced := assembled.trans (Arithmetic.Add.addRightZero (CoherentNamed.add native.1 exterior)
    (CoherentNamed.add zero (CoherentNamed.neg zero)) (Arithmetic.Neg.coherentAdd_neg_right_ofCaches zero _ rfl))
  exact reduced.trans ((angular_grouped quarter images scans sources whole native exterior exteriorOriginal).symm.trans
    period)

/-- Original native corner heads acquire their physical excess meaning from genuine covered source readings.

The same native two-cell sources, paid inner reversal and original side
jets remain retained. Every angular observation and independent scan is
unchanged. Supplied side caches are adopted before missing comparisons
are constructed; no source-period or face-excess comparison is supplied.
The original target/phase construction remains independently retained.
-/
@[noinline] private def covered_native_physical_face (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole) (rows : input.Readings)
    (sideCache : Option (NativeSideComparisons quarter images scans sources))
    (nativeCache : Option (NativeAngularMeaning quarter images scans sources))
    (corners : NativeCornerSourceBank quarter images scans sources)
    (cornerWhole : CoherentNamed)
    (cornerOriginal : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (corners.get position).1)))
    (exterior : CoherentNamed)
    (exteriorOriginal : exterior = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter images scans sources index).output)))
    (excess : CoherentNamed) (excessOriginal : excess =
      CoherentNamed.add cornerWhole (CoherentNamed.neg Weights.Euler.half)) :
    NativePhysicalFaceMeaning quarter excess := by
  let retained := prepareNativeSideComparisons quarter images scans sources sideCache
  let native := prepareNativeAngularMeaning quarter images scans sources retained nativeCache
  let physical := covered_native_physical_period quarter phase images scans sources whole input rows
    retained native exterior exteriorOriginal
  let heads := fun position : Fin 3 => (imageAngularObservation quarter images scans sources
    (exteriorSlot (Occurrence.previousPosition position))).output
  let ordered := (previous_exterior_whole quarter images scans sources exterior exteriorOriginal).symm
  refine ⟨Geodesic.Source.excess_of_period (CoherentNamed.add (positiveCurvature quarter) nativeIntrinsicFold.value)
    exterior Weights.Euler.half Realized.Canonical.canonicalFolds.1 Weights.Euler.twiceHalf physical
    heads (fun position => (corners.get position).1) ordered
    (fun position => (corners.get position).2.property) cornerWhole cornerOriginal excess excessOriginal,
      nativeIntrinsic_admitted quarter⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Geometry.Surfaces.Atlas (CellBoundary CellFacesDisjoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The original physical coverage query has signed multiplicity one away from its actual cell-boundary images.

The same retained native cell and parameter supply its Jacobian sign. Actual
triangle/cap separation and inverse-coordinate uniqueness classify the fiber;
no multiplicity, determinant sign or replacement coverage query is supplied.
-/
private theorem nativeRegion_signed_multiplicity (face : Fin 8) {ambient}
    (inside : Cells.Region face ambient)
    (regular : ¬ CellBoundary nativeRegionPosition (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord face ambient) :
    (nativeRegionCoverage face ambient inside).signedOccurrenceCount nativeRegionExpressions = 1 := by
  let saved := nativeRegionCoverage face ambient inside
  have strict := saved.strict_of_not_boundary regular
  have positive := nativeRegion_positive saved.1.1 saved.1.2 saved.2.val strict.contains strict.1
    (fun _ => strict.2.2.1)
  exact (saved.multiplicity_one nativeRegionExpressions nativeRegion_cells_disjoint nativeRegion_cells_injective regular
    nativeRegionWord_unique positive).2.2

/-- Original strict native cell parameters map into their actual original open spherical face. -/
private theorem nativeRegion_physical_interior (face : Fin 8) (cell : Fin 2) (point : Point Rational)
    (inside : Box.unit.StrictContains ⟨point.x, point.y⟩) :
    Cells.Interior face (nativeRegionPosition face ((nativeRegionMap (face, cell)).eval point)) := by
  apply (Cells.position_interior_iff face _).mpr
  rcases (by decide : ∀ cell : Fin 2, cell = 0 ∨ cell = 1) cell with rfl | rfl
  · rewrite [(caches.2.get (Cells.quadrant face)).map_eq,
      nativeTriangle_image face point inside.contains, Curvature.triangle_original]
    exact Triangle.Radial.Map.strict_contains (Cells.quadrant face) point
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2
  · rewrite [(caches.2.get (Cells.quadrant face)).map_eq,
      nativeCap_image face point inside.contains, cap_original]
    exact Cap.Map.strict_contains (preparations.get (Cells.quadrant face)) point
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2.le

/-- Distinct original spherical faces keep the genuine interiors of their retained native cells disjoint. -/
private theorem nativeFaces_disjoint :
    CellFacesDisjoint nativeRegionPosition (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord := by
  intro first _ last _ different firstPoint firstInside _ lastPoint lastInside _ same
  have before := nativeRegion_physical_interior first.1 first.2 firstPoint firstInside
  have after := nativeRegion_physical_interior last.1 last.2 lastPoint lastInside
  exact (Cells.interior_disjoint first.1 last.1 different _)
    ⟨before, Eq.mpr (congrArg (Cells.Interior last.1) same) after⟩

/-- The same original native coverage query has signed count one across all sixteen physical cells. -/
private theorem nativeRegion_global_signed_multiplicity (face : Fin 8) {ambient}
    (inside : Cells.Region face ambient)
    (regular : ∀ index, ¬ CellBoundary nativeRegionPosition (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) nativeRegionMap nativeRegionWord index ambient) :
    (nativeRegionCoverage face ambient inside).signedOccurrenceCount nativeRegionExpressions = 1 := by
  let saved := nativeRegionCoverage face ambient inside
  have strict := saved.strict_of_not_boundary (regular face)
  have positive := nativeRegion_positive saved.1.1 saved.1.2 saved.2.val strict.contains strict.1
    (fun _ => strict.2.2.1)
  exact (saved.global_multiplicity_one nativeRegionExpressions nativeRegion_cells_disjoint nativeFaces_disjoint
    nativeRegion_cells_injective regular nativeRegionWord_unique positive).2.2

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- The retained three-entry intrinsic fold has its actual zero-programme meaning. -/
private def nativeIntrinsicFold_zero :
    NamedEquivalent nativeIntrinsicFold.value.name (CoherentNamed.Coherence.exact 0).name := by
  let head := PhysicalSources.Intrinsic.zeroObserved.output
  let zero := CoherentNamed.Coherence.exact 0
  have original : nativeIntrinsicFold.value =
      CoherentNamed.add head (CoherentNamed.add head (CoherentNamed.add head zero)) :=
    nativeIntrinsicFold.value_eq
  let last := (Add.coherentAdd_zero_right head).trans zeroBoundaryMeaning
  let middle := (Congruence.coherentAdd_respects head zero (CoherentNamed.add head zero) zero
    zeroBoundaryMeaning last).trans (Add.coherentAdd_zero_left zero)
  let first := (Congruence.coherentAdd_respects head zero
    (CoherentNamed.add head (CoherentNamed.add head zero)) zero zeroBoundaryMeaning middle).trans
      (Add.coherentAdd_zero_left zero)
  exact Eq.mpr (congrArg (fun output : CoherentNamed => NamedEquivalent output.name zero.name) original) first

/-- The original saved excess acquires a new curvature reading through its actual independently covered word.

Only the saved corners and their literal arithmetic equations are read
from the completed face. Its previous curvature comparison is unused.
The genuine native cell bank and original side jets supply the physical
meaning, and the old intrinsic zero observation pays the remaining term.
-/
@[noinline] private def covered_face_curvature (quarter : Quadrant) (phase : PhaseRow quarter)
    (images : CoveredImages quarter) (scans : CoveredScans quarter images)
    (sources : CoveredSources quarter images scans) (whole : CoveredWhole quarter images scans sources)
    (input : CoveredWordInputs quarter images scans sources whole) (rows : input.Readings)
    (retained : NativeSideComparisons quarter images scans sources)
    (native : NativeAngularMeaning quarter images scans sources)
    (completed : NativeFaceExcess quarter images scans sources) :
    NamedEquivalent (nativeFaceExcess quarter images scans sources completed).name
      (positiveCurvature quarter).name := by
  let exterior := Sum.sumList (([1, 3, 5] : List (Fin 6)).map
    (fun index => (imageAngularObservation quarter images scans sources index).output))
  have actual := covered_native_physical_face quarter phase images scans sources whole input rows
    (some retained) (some native) completed.corners completed.cornerWhole completed.cornerWhole_eq
    exterior rfl completed.excess completed.excess_eq
  exact actual.val.trans ((Congruence.coherentAdd_respects (positiveCurvature quarter)
    (positiveCurvature quarter) nativeIntrinsicFold.value (CoherentNamed.Coherence.exact 0)
    (NamedEquivalent.refl _) nativeIntrinsicFold_zero).trans (Add.coherentAdd_zero_right _))

section

variable
  (phases : DependentVector PhaseRow)
  (images : DependentVector (fun quarter : Quadrant => CoveredImages quarter))
  (scans : DependentVector (fun quarter => CoveredScans quarter (images.get quarter)))
  (sources : DependentVector (fun quarter => CoveredSources quarter (images.get quarter) (scans.get quarter)))
  (wholes : DependentVector (fun quarter => CoveredWhole quarter (images.get quarter) (scans.get quarter)
    (sources.get quarter)))
  (inputs : DependentVector (fun quarter => CoveredWordInputs quarter (images.get quarter) (scans.get quarter)
    (sources.get quarter) (wholes.get quarter)))
  (rows : DependentVector (fun quarter => (inputs.get quarter).Readings))
  (sides : DependentVector (fun quarter => NativeSideComparisons quarter (images.get quarter) (scans.get quarter)
    (sources.get quarter)))
  (native : DependentVector (fun quarter => NativeAngularMeaning quarter (images.get quarter) (scans.get quarter)
    (sources.get quarter)))
  (faces : MeshFaces images scans sources)

/-- Retain the four genuinely derived entry-reading vectors before either local or global consumers select them. -/
@[noinline] private def coveredReadings : DependentVector (fun quarter => (inputs.get quarter).Readings) :=
  DependentVector.ofFn fun quarter : Quadrant => (inputs.get quarter).readings

/-- The four new local physical controllers are retained once before the eight original face occurrences select them. -/
private def coveredFaceCurvatures := DependentVector.ofFn fun quarter : Quadrant =>
  covered_face_curvature quarter (phases.get quarter) (images.get quarter) (scans.get quarter)
    (sources.get quarter) (wholes.get quarter) (inputs.get quarter) (rows.get quarter)
    (sides.get quarter) (native.get quarter)
    (faces.get quarter)

/-- The original nonlinear mesh curvature head has its Euler-period meaning through actual covered angular sources.

The same face and vertex inventories, native corner heads, observed folds
and independent Euler balance are retained. New physical face controllers
are derived from the saved six-word caches and genuine native Green cells.
Only literal head and geometric equations of the supplied excess fold
are consumed; neither its previous controller nor a previous global
curvature comparison supplies the result. Physical area units, coverage
and signed multiplicity remain distinct from this source comparison.
-/
@[noinline] private def covered_mesh_curvature_period
    (locals : MeshCornerRows images scans sources faces)
    (folds : MeshFolds images scans sources faces)
    (excess : MeshExcessFold images scans sources faces)
    (balance : Expression.Source.CornerBalance Triangulation.Octahedron.surface Reference.enumeration
      Weights.Euler.half Realized.Canonical.canonicalFolds.1 (meshCornerHead images scans sources faces)
      (fun _ => meshQuarterView) folds.1 folds.2) :
    NamedEquivalent meshCurvatureWhole.name meshEulerPeriod.name := by
  let meanings := coveredFaceCurvatures phases images scans sources wholes inputs rows sides native faces
  have localOriginal (face : Fin 8) : meshFaceExcess images scans sources faces face =
      CoherentNamed.add (locals.get face).value (CoherentNamed.neg Weights.Euler.half) :=
    (mesh_face_excess_original images scans sources faces face).trans
      (congrArg (fun head => CoherentNamed.add head (CoherentNamed.neg Weights.Euler.half))
        ((mesh_corner_whole_original images scans sources faces face).trans
          (locals.get face).value_eq.symm))
  let grouped := balance.excess_of_faces locals (meshFaceExcess images scans sources faces)
    localOriginal meshFaceView excess
  let compared := fun face : Fin 8 => (meanings.get (Cells.quadrant face)).trans (mesh_curvature_view face)
  let localReading := Sum.equivalent_geometric_ofHeadComparisons
    (meshFaceExcess images scans sources faces) meshFaceView compared
    (List.ofFn (fun face : Fin 8 => face)) excess.value excess.geometric
    excess.value_eq excess.geometric_eq
  let physical := Sum.equivalent_geometric_ofHeadComparisons
    (fun face : Fin 8 => positiveCurvature (Cells.quadrant face)) meshFaceView mesh_curvature_view
    (List.ofFn (fun face : Fin 8 => face)) meshCurvatureWhole excess.geometric rfl excess.geometric_eq
  exact physical.trans (localReading.symm.trans (grouped.trans
    (mesh_excess_period images scans sources faces folds.1 folds.2 balance)))

/-- Construct the actual covered mesh source comparison beside the same retained four-quadrant reading cache.

The reading vectors are materialized once and returned unchanged for
per-occurrence consumers. The whole physical period and original Euler
balance consume those same rows; no entry comparison is reconstructed.
-/
@[noinline] private def covered_mesh_reading
    (locals : MeshCornerRows images scans sources faces)
    (folds : MeshFolds images scans sources faces)
    (excess : MeshExcessFold images scans sources faces)
    (balance : Expression.Source.CornerBalance Triangulation.Octahedron.surface Reference.enumeration
      Weights.Euler.half Realized.Canonical.canonicalFolds.1 (meshCornerHead images scans sources faces)
      (fun _ => meshQuarterView) folds.1 folds.2) :
    DependentVector (fun quarter => (inputs.get quarter).Readings) ×
      NamedEquivalent meshCurvatureWhole.name meshEulerPeriod.name :=
  let retained := coveredReadings images scans sources wholes inputs
  (retained, covered_mesh_curvature_period phases images scans sources wholes inputs retained sides native faces
    locals folds excess balance)

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

end

section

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

end
