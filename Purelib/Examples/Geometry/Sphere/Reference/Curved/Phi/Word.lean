module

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

import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Vertex
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Area

/-!
# Reference Curved Phi Word on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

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
open Purelib.Riemann.Periods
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
