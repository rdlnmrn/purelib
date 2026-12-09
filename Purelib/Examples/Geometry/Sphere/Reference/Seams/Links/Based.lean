module

import Purelib.Topology.Surface.Triangulation.Preparation

import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.LinearAlgebra.Coordinates2.Matrix

import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

import Purelib.Examples.Geometry.Sphere.Reference
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-!
# Retained based boundaries and original star source projections

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based

open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Geometry.Space.Sphere.Stereographic

/-- Read the same retained checked closed-link tuple at its original vertex. -/
public abbrev closedCache (vertex : Fin 6) := (cached.get vertex).interior (closed vertex)

/-- Read the same retained filled realizer without executing its builder. -/
public abbrev realizer (vertex : Fin 6) := (closedCache vertex).realizer

/-- Read the same saved independent filled coordinate tuple. -/
public abbrev coordinates (vertex : Fin 6) := (closedCache vertex).actual

/-- The saved complete coordinate tuple remains the actual output of its retained builder. -/
public theorem coordinates_original (vertex : Fin 6) :
    coordinates vertex = (realizer vertex).build
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex) :=
  (closedCache vertex).actual_eq

/-- The actual source observation retains that same full independently scanned coordinate tuple. -/
public theorem source_coordinates (vertex : Fin 6) : (interior vertex).1.val.1 = coordinates vertex := by
  have original := congrArg (fun data : Filling.Realizer.Readings (realizer vertex)
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) => data.1) (interior vertex).1.property
  have factory := congrArg (fun data : Filling.Realizer.Readings (realizer vertex)
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) => data.1)
    ((realizer vertex).readings_eq arcs
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex))
  exact (original.trans factory).trans (coordinates_original vertex).symm

/-- The closed-link cache's realizer is its genuine original star producer. -/
@[expose] public def OriginalRealizer (vertex : Fin 6) (value : Filling.ClosedLinkCache Seams.bank vertex) : Prop :=
  value.realizer = Filling.realize arcs value.star.filling

/-- The saved six-link cache retains its original star realizer independently of its winding. -/
public theorem realizer_original (vertex : Fin 6) : OriginalRealizer vertex (closedCache vertex) := by
  have parent : cached.get vertex = Filling.LinkCache.prepare Seams.bank arcs vertex :=
    Filling.prepareLinks_get Seams.bank arcs vertex
  exact Eq.ndrec (motive := fun actual : Filling.LinkCache Seams.bank vertex =>
    OriginalRealizer vertex (actual.interior (closed vertex)))
      (Filling.LinkCache.prepare_interior_realizer Seams.bank arcs vertex (closed vertex)) parent.symm

open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources

/-- The genuine original star realizer is the same retained complete realizer by its constructor equation. -/
public abbrev starRealizer (vertex : Fin 6) := Filling.realize arcs (closedCache vertex).star.filling

/-- Adopt the complete saved source observation under only its true retained realizer equality.

The cast preserves both independently scanned coordinate tuples and both
complete source/anchor/controller payloads. No builder is executed.
-/
private def starObserved (vertex : Fin 6) : Filling.Realizer.SourceObservation (starRealizer vertex) arcs
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) :=
  Eq.ndrec (motive := fun value => Filling.Realizer.SourceObservation value arcs
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex))
    (interior vertex) (realizer_original vertex)

/-- The original star builder indexes the same independent canonical and filled source paths. -/
public abbrev BuilderPair (vertex : Fin 6) := SignedSources.Pair
  Realized.Canonical.canonical Realized.Canonical.canonicalFolds
  ((starRealizer vertex).transport.coordinates arcs
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex)).2
  ((starRealizer vertex).build
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex)).2

section CoordinateView

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {vertexCount faceCount : Nat} {mesh : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing mesh}
  {orders : VectorData (Surface.Triangulation.LinkOrder mesh) vertexCount}
  {faceInputs : VectorData Purelib.Geometry.Surfaces.Triangulation.FaceData faceCount}
  {manifold : Surface.Triangulation.Manifold gluing orders}
  {surfaceRealization : Purelib.Geometry.Surfaces.Triangulation.Realization manifold faceInputs}
  {quadratic : Rational} {commonOriginal : CommonParameter surfaceRealization.bank quadratic}
  {seamBank : Bank commonOriginal} {baseFace : Fin faceCount}
  {word : Word commonOriginal baseFace baseFace} {filling : Filling seamBank word}

/-- Adopt both supplied completed source banks at the exact original coordinate-factory indices. -/
private def sourcesAtBuilder (value : Filling.Realizer filling) (arcs : seamBank.Arcs)
    (canonical : Diamond.Source quadratic) (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (observed : Filling.Realizer.SourceObservation value arcs canonical period input nonzero) :
    SignedSources.Pair canonical period (value.transport.coordinates arcs input nonzero).2
      (value.build input nonzero).2 :=
  let filled := value.build input nonzero
  let coordinates := value.transport.coordinates arcs input nonzero
  let after : Filling.Realizer.Readings value input nonzero :=
    (filled, coordinates, value.canonicalCorrection input nonzero filled coordinates)
  have original : observed.1.val = after :=
    observed.1.property.trans (value.readings_eq arcs input nonzero)
  @Eq.ndrec (Filling.Realizer.Readings value input nonzero) observed.1.val
    (fun actual => SignedSources.Pair canonical period actual.2.1.2 actual.1.2)
    observed.2 after original

end CoordinateView

/-- Read both old source banks at the exact star builder coordinates without a coordinate factory call. -/
public def builderSources (vertex : Fin 6) : BuilderPair vertex :=
  sourcesAtBuilder (starRealizer vertex) arcs Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (starObserved vertex)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Rows

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources

set_option genInjectivity false in
/-- One read keeps the original segment, its true scan lift and complete same-source payload. -/
public structure Row where
  /-- The starting unit direction of the retained segment. -/
  first : Direction 1
  /-- The lifted scan turn of the retained segment. -/
  turn : Lifted 1
  /-- The retained turning segment. -/
  retained : Segment first turn
  /-- The complete source payload attached to the retained segment. -/
  sources : Segment.Sources retained

/-- The bounded occurrence index belongs to the same independently filled saved path/source pair. -/
public abbrev FilledIndex (vertex : Fin 6) :=
  SignedSources.Index (interior vertex).1.val.1.2 (interior vertex).2.rightSources

/-- The bounded occurrence index belongs to the same original canonical saved path/source pair. -/
private abbrev CanonicalIndex (vertex : Fin 6) :=
  SignedSources.Index (interior vertex).1.val.2.1.2 (interior vertex).2.leftSources

/-- Read the original endpoint indices as genuinely missing executable direction values. -/
@[expose] public def endpoints {first last : Direction 1} {vertices}
    (_ : Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement common.positive first last vertices) :
    Direction 1 × Direction 1 := (first, last)

/-- Retain the two actual filled endpoint scalars and original source reader in one existing product tuple. -/
public def filledReader (vertex : Fin 6) : (Direction 1 × Direction 1) × (FilledIndex vertex → Row) :=
  let saved := interior vertex
  let rays := endpoints saved.1.val.1.2
  let read := SignedSources.segment (first := rays.1) (last := rays.2) saved.1.val.1.2 saved.2.rightSources
  (rays, fun index =>
    let row := read index
    ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩)

/-- Retain the independent canonical endpoint scalars with its same saved original reader. -/
private def canonicalReader (vertex : Fin 6) : (Direction 1 × Direction 1) × (CanonicalIndex vertex → Row) :=
  let saved := interior vertex
  let rays := endpoints saved.1.val.2.1.2
  let read := SignedSources.segment (first := rays.1) (last := rays.2) saved.1.val.2.1.2 saved.2.leftSources
  (rays, fun index =>
    let row := read index
    ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩)

/-- Cache the six filled-reader closures outside every entry-producing callback.

The original path, source, complete anchor and scan payloads are reused.
The closure constructor additionally evaluates endpoint ray/coordinate
scalars that existed only as erased indices of the runtime parent. This
is once-only missing scalar data, not pointer-only extraction.
-/
public def filledReaders : DependentVector
    (fun vertex : Fin 6 => (Direction 1 × Direction 1) × (FilledIndex vertex → Row)) :=
  .ofFn filledReader

/-- Cache the six separate canonical reader closures with the same explicit scalar qualification. -/
private def canonicalReaders : DependentVector
    (fun vertex : Fin 6 => (Direction 1 × Direction 1) × (CanonicalIndex vertex → Row)) :=
  .ofFn canonicalReader

/-- The stored filled closure is the same supplied original source-spine reader. -/
public theorem filledReaders_original (vertex : Fin 6) :
    filledReaders.get vertex = filledReader vertex :=
  DependentVector.ofFn_get filledReader vertex

/-- The filled reader keeps the endpoint directions of its original saved path. -/
private theorem filledReader_endpoints (vertex : Fin 6) :
    (filledReader vertex).1 = endpoints (interior vertex).1.val.1.2 := (rfl)

/-- Selecting the cached filled endpoint pair reads the original saved path's directions. -/
private theorem filledReaders_endpoints (vertex : Fin 6) :
    (filledReaders.get vertex).1 = endpoints (interior vertex).1.val.1.2 := by
  have cached := congrArg
    (fun reader : (Direction 1 × Direction 1) × (FilledIndex vertex → Row) => reader.1)
    (filledReaders_original vertex)
  exact cached.trans (filledReader_endpoints vertex)

/-- The separate canonical cache retains its same complete reader closure. -/
private theorem canonicalReaders_original (vertex : Fin 6) :
    canonicalReaders.get vertex = canonicalReader vertex :=
  DependentVector.ofFn_get canonicalReader vertex

/-- A filled entry callback only selects and applies its already captured original reader. -/
private def filled (vertex : Fin 6) (index : FilledIndex vertex) : Row :=
  (filledReaders.get vertex).2 index

/-- A canonical entry callback only selects and applies the separate already captured reader. -/
private def canonical (vertex : Fin 6) (index : CanonicalIndex vertex) : Row :=
  (canonicalReaders.get vertex).2 index

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Rows

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary

open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Project a boundary leaf with the same explicitly supplied cached endpoint scalars. -/
public def atRays {first last : Direction 1} {vertices : List Canonical}
    (firstValue lastValue : Direction 1) (firstOriginal : firstValue = first) (lastOriginal : lastValue = last)
    (path : Refinement common.positive first last vertices) (atEnd : Bool)
    {firstAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds first}
    {lastAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds last}
    (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false
      path firstAnchor lastAnchor) : SignedSources.BoundaryLeaf atEnd (_negative := false) path := by
  subst first
  subst last
  exact SignedSources.boundaryLeaf atEnd (first := firstValue) (last := lastValue) path actual

/-- Read both actual source boundary leaves using the already cached endpoint pair and saved source spine. -/
public def savedPair (vertex : Fin 6) :=
  let saved := interior vertex
  let rays := (Rows.filledReaders.get vertex).1
  have original : rays = Rows.endpoints saved.1.val.1.2 :=
    Rows.filledReaders_endpoints vertex
  let source := saved.2.rightSources
  let first := atRays rays.1 rays.2 (congrArg Prod.fst original) (congrArg Prod.snd original)
    saved.1.val.1.2 false source
  let last := atRays rays.1 rays.2 (congrArg Prod.fst original) (congrArg Prod.snd original)
    saved.1.val.1.2 true source
  (first, last)

/-- Adopt an already projected leaf at the exact retained builder index by equality transport alone. -/
public def atBuilder {face : Fin 8} {word : Word common face face} {filling : Filling Seams.bank word}
    (value : Filling.Realizer filling) (atEnd : Bool)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (coordinates : value.transport.Coordinates input nonzero)
    (original : coordinates = value.build input nonzero)
    (leaf : SignedSources.BoundaryLeaf atEnd (_negative := false) coordinates.2) :
    SignedSources.BoundaryLeaf atEnd (_negative := false) (value.build input nonzero).2 :=
  @Eq.ndrec (value.transport.Coordinates input nonzero) coordinates
    (fun retained => SignedSources.BoundaryLeaf atEnd (_negative := false) retained.2)
    leaf (value.build input nonzero) original

/-- Complete realizer equality changes only the already projected leaf's original builder index. -/
public def atRealizer {face : Fin 8} {word : Word common face face} {filling : Filling Seams.bank word}
    (value other : Filling.Realizer filling) (same : value = other) (atEnd : Bool)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (leaf : SignedSources.BoundaryLeaf atEnd (_negative := false) (value.build input nonzero).2) :
    SignedSources.BoundaryLeaf atEnd (_negative := false) (other.build input nonzero).2 :=
  Eq.ndrec (motive := fun retained =>
    SignedSources.BoundaryLeaf atEnd (_negative := false) (retained.build input nonzero).2) leaf same

/-- Keep both actual saved leaves at their true original star builder indices, without evaluating that builder. -/
public def pair (vertex : Fin 6) :=
  let saved := interior vertex
  let leaves := savedPair vertex
  have original : saved.1.val.1 = (realizer vertex).build
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex) :=
    (source_coordinates vertex).trans (coordinates_original vertex)
  let first := atBuilder (realizer vertex) false
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) saved.1.val.1 original leaves.1
  let last := atBuilder (realizer vertex) true
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) saved.1.val.1 original leaves.2
  (atRealizer (realizer vertex) (starRealizer vertex) (realizer_original vertex) false
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex) first,
    atRealizer (realizer vertex) (starRealizer vertex) (realizer_original vertex) true
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex) last)

/-- Cache both original boundary projections once for each of the same six retained stars. -/
public def banks := DependentVector.ofFn pair

/-- The six-star bank retains the complete same supplied pair at every actual vertex. -/
private theorem banks_original (vertex : Fin 6) : banks.get vertex = pair vertex :=
  DependentVector.ofFn_get pair vertex

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary.Selected

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Data.Vector (DependentVector)

/-- Adopt the same actual positive-period and negative-corner source tuples from the saved six original stars. -/
@[expose] public def pair (vertex : Fin 6) :=
  Filling.Realizer.starSourcesOfCache arcs (closedCache vertex).star
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex)
    (Boundary.banks.get vertex)

/-- Retain the same six original period/corner pairs once without a coordinate or source factory. -/
@[expose] public def banks := DependentVector.ofFn pair

/-- Read the exact supplied pair from the original six-star adoption bank. -/
public theorem banks_original (vertex : Fin 6) : banks.get vertex = pair vertex :=
  DependentVector.ofFn_get pair vertex

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary.Selected

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary.Selected.Weighted

open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Sources → OriginalSources
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

set_option genInjectivity false in
/-- Completed weighted rows retain the same full source, observation and ordered reference-head fold. -/
public structure Completed {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (original : Realization common.positive common.corner base entries) (sources : OriginalSources original)
    {count : Nat} {countOriginal : count = entries.length}
    (observed : OriginalSources.Observation original sources count countOriginal) where
  /-- The retained weighted row caches for each original corner entry. -/
  rows : DependentVector (Rows.Weights.OriginalRow original sources)
  /-- The per-row equivalence controllers comparing each reference head to its cached row output. -/
  comparisons : DependentVector (fun index : Fin entries.length =>
    NamedEquivalent
      (Rows.Weights.referenceHead (Rows.Weights.selectedQuarter index) (entries[index.val]'index.isLt).position).name
      (rows.get index).output.name)
  /-- The retained reference whole-word output head. -/
  output : CoherentNamed
  /-- The retained output equals the reference output of the original realization. -/
  output_eq : output = Rows.Weights.referenceOutput original
  /-- The whole-word equivalence comparing the observed fold with the retained reference output. -/
  meaning : NamedEquivalent observed.summary.folds.1.name output.name

/-- Complete missing weighted rows using the supplied base scalar and complete original observation. -/
private def atBase {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (baseValue : Direction 1) (baseOriginal : baseValue = base)
    (original : Realization common.positive common.corner base entries) (sources : OriginalSources original)
    {count : Nat} {countOriginal : count = entries.length}
    (observed : OriginalSources.Observation original sources count countOriginal) :
    Completed original sources observed := by
  subst base
  let raw := Rows.Weights.originalWithCaches (base := baseValue) original sources observed
  exact ⟨raw.1, raw.2.1, raw.2.2.1.val, raw.2.2.1.property, raw.2.2.2⟩

/-- Entry-index transport passes the supplied ordered corner list to the same weighted constructor. -/
public def atEntries {base : Direction 1} {entries : List (Corner Octahedron.owner)}
    (entriesValue : List (Corner Octahedron.owner)) (entriesOriginal : entriesValue = entries)
    (baseValue : Direction 1) (baseOriginal : baseValue = base)
    (original : Realization common.positive common.corner base entries) (sources : OriginalSources original)
    {count : Nat} {countOriginal : count = entries.length}
    (observed : OriginalSources.Observation original sources count countOriginal) :
    Completed original sources observed := by
  subst entries
  exact atBase (entries := entriesValue) baseValue baseOriginal original sources observed

/-- Materialize only the missing runtime entry lists from the retained original corner order and first-corner lookup. -/
public def entries (vertex : Fin 6) : List (Corner Octahedron.owner) × List (Corner Octahedron.owner) :=
  let first := (Octahedron.surface.links vertex).first
  ([⟨first.face, 0⟩, ⟨first.face, 1⟩, ⟨first.face, 2⟩,
    ⟨first.face, 0⟩, ⟨first.face, 1⟩, ⟨first.face, 2⟩],
    (Octahedron.orders vertex).corners.tail ++ [first])

/-- Cache the once-only erased entry-list materialization outside the weighted row callbacks. -/
public def entryLists := DependentVector.ofFn entries

/-- The period entry list retains the original six same-face corner indices. -/
public theorem period_entries (vertex : Fin 6) :
    (entryLists.get vertex).1 =
      [⟨(Octahedron.surface.links vertex).first.face, 0⟩,
       ⟨(Octahedron.surface.links vertex).first.face, 1⟩,
       ⟨(Octahedron.surface.links vertex).first.face, 2⟩,
       ⟨(Octahedron.surface.links vertex).first.face, 0⟩,
       ⟨(Octahedron.surface.links vertex).first.face, 1⟩,
       ⟨(Octahedron.surface.links vertex).first.face, 2⟩] :=
  congrArg Prod.fst (DependentVector.ofFn_get entries vertex)

/-- The same retained order supplies the original closed link's target list without executing its path factory. -/
public theorem corner_entries (vertex : Fin 6) :
    (entryLists.get vertex).2 =
      ((Octahedron.surface.links vertex).closedPath (closed vertex)).targets :=
  (congrArg Prod.snd (DependentVector.ofFn_get entries vertex)).trans
    ((Octahedron.surface.links vertex).closedPath_targets (closed vertex)).symm

/-- The same stored input ray is the actual positive-period base of the retained shifted star. -/
public theorem period_base (vertex : Fin 6) :
    (Rows.filledReaders.get vertex).1.1 =
      (common.cornerPathFrom ((Octahedron.surface.links vertex).closedPath (closed vertex))
        (common.ray (referenceCorner (Octahedron.surface.links vertex).first.face)
          (transform ((closedCache vertex).star.transport.reverse Seams.bank).map.matrix
            (Filling.linkVector (realization := Reference.realization) vertex))
          (transform_nonzero ((closedCache vertex).star.transport.reverse Seams.bank).map _
            (Filling.linkVector_nonzero (realization := Reference.realization) vertex)))).terminal := by
  have original := congrArg (fun value => value.1.1) (Rows.filledReaders_original vertex)
  exact original.trans (Filling.star_reference_terminal vertex (closed vertex) _ rfl
    (closedCache vertex).star.transport (closedCache vertex).star.corners (closedCache vertex).star.backward
    (closedCache vertex).star.original_eq (closedCache vertex).star.period
    ((closedCache vertex).star.transport.reverse Seams.bank)
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) _).symm

/-- The stored output ray is the actual negative-corner base of the same retained shifted star. -/
public theorem corner_base (vertex : Fin 6) :
    (Rows.filledReaders.get vertex).1.2 =
      common.ray (referenceCorner (Octahedron.surface.links vertex).first.face)
        (transform ((closedCache vertex).star.transport.reverse Seams.bank).map.matrix
          (Filling.linkVector (realization := Reference.realization) vertex))
        (transform_nonzero ((closedCache vertex).star.transport.reverse Seams.bank).map _
          (Filling.linkVector_nonzero (realization := Reference.realization) vertex)) := by
  have original := congrArg (fun value => value.1.2) (Rows.filledReaders_original vertex)
  have transport := ((realizer vertex).transport_eq).trans
    (Filling.StarCache.filling_transport (closedCache vertex).star)
  have matrix := congrArg (fun value => value.map.matrix) transport
  have point := congrArg (fun value =>
    transform value (Filling.linkVector (realization := Reference.realization) vertex)) matrix
  exact original.trans (common.ray_congr rfl point _ _)

/-- Complete both original weighted leaf banks using their same stored endpoint scalars and source observations. -/
public def complete (vertex : Fin 6) :=
  let selected := Selected.banks.get vertex
  let rays := (Rows.filledReaders.get vertex).1
  let indices := entryLists.get vertex
  let face := atEntries indices.1 (period_entries vertex) rays.1 (period_base vertex)
    selected.periodLeaf.1.val selected.periodLeaf.2.sources selected.periodLeaf.2.observation
  let corners := atEntries indices.2 (corner_entries vertex) rays.2 (corner_base vertex)
    selected.cornersLeaf.1.val selected.cornersLeaf.2.sources selected.cornersLeaf.2.observation
  (face, corners)

/-- Retain both completed weighted banks and all leaf controllers once for each original star. -/
public def completed := DependentVector.ofFn complete

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary.Selected.Weighted

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Read the actual period and backward-corner source leaves from one supplied star source tree.

The complete original observations and their genuine negative source
bank remain supplied. Only the period's proved terminal-ray equality is
transported; no coordinate realization or source factory is evaluated.
-/
public def leaves {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (backward : Filling.ReverseCacheFrom corners) (period : Filling.PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (firstAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds
      corners.terminal)
    (lastAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds base)
    (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false
      (Filling.starFrom_refinement corners backward period original) firstAnchor lastAnchor) :
    SignedSources.Original false period × SignedSources.Original true corners :=
  let same := Filling.periodFrom_terminal corners period
  ⟨SignedSources.forwardAtCast period same firstAnchor actual.middleAnchor actual.left, actual.right.data⟩

/-- The star source word is the original period followed by the genuine reversed-corner programme word. -/
private theorem program_word {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (backward : Filling.ReverseCacheFrom corners) (period : Filling.PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (firstAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds
      corners.terminal)
    (lastAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds base)
    (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false
      (Filling.starFrom_refinement corners backward period original) firstAnchor lastAnchor) :
    ((SignedSources.word (Filling.starFrom_refinement corners backward period original) actual).map
      (SignedSources.program (Filling.starFrom_refinement corners backward period original) actual)) =
      ((leaves corners backward period original firstAnchor lastAnchor actual).1.word.map
        (leaves corners backward period original firstAnchor lastAnchor actual).1.program) ++
      ((leaves corners backward period original firstAnchor lastAnchor actual).2.word.map
        (leaves corners backward period original firstAnchor lastAnchor actual).2.program) := by
  let same := Filling.periodFrom_terminal corners period
  let face := (Refinement.ofOriginal period).cast rfl same
  let returned := Refinement.backward corners backward original
  let source := SignedSources.program (Filling.starFrom_refinement corners backward period original) actual
  change (((SignedSources.word face actual.left).map _root_.Sum.inl ++
      (SignedSources.word returned actual.right).map _root_.Sum.inr).map source) = _
  exact (Map.map_append source _ _).trans
    (congrArg₂ List.append
      ((Map.map_map source _ _).trans
        (SignedSources.forwardAtCast_word period same firstAnchor actual.middleAnchor actual.left))
      (Map.map_map source _ _))

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

variable {first last : Corner Octahedron.owner}
  {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
  (corners : Filling.CornerCacheFrom (common := common) path base)
  (backward : Filling.ReverseCacheFrom corners) (period : Filling.PeriodCacheFrom corners)
  (original : backward.original = corners.chain)
  (firstAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    corners.terminal)
  (lastAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds base)
  (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false
    (Filling.starFrom_refinement corners backward period original) firstAnchor lastAnchor)

/-- The supplied whole star output compares with its exact two already completed leaf folds.

The actual signed programme-word equation supplies chronological
concatenation. The existing original observed append branch retains all
heads and all three whole outputs; it constructs only missing proper tails.
-/
private def leafFolds
    (observed : SignedSources.Observation (Filling.starFrom_refinement corners backward period original) actual) :
    NamedEquivalent observed.output.name
      (CoherentNamed.add
        (leaves corners backward period original firstAnchor lastAnchor actual).1.folds.1
        (leaves corners backward period original firstAnchor lastAnchor actual).2.folds.1).name := by
  let selected := leaves corners backward period original firstAnchor lastAnchor actual
  let Cell := _root_.Sum selected.1.Index selected.2.Index
  let source : Cell → RefinementProgram := fun cell =>
    match cell with
    | .inl index => selected.1.program index
    | .inr index => selected.2.program index
  let heads : Cell → CoherentNamed := fun cell =>
    match cell with
    | .inl index => selected.1.head index
    | .inr index => selected.2.head index
  have headOriginal (cell : Cell) : heads cell = (source cell).output := by
    cases cell with
    | inl index => exact selected.1.head_original index
    | inr index => exact selected.2.head_original index
  let leftWord : List Cell := selected.1.word.map _root_.Sum.inl
  let rightWord : List Cell := selected.2.word.map _root_.Sum.inr
  have leftPrograms : leftWord.map source = selected.1.word.map selected.1.program :=
    Map.map_map source _ selected.1.word
  have rightPrograms : rightWord.map source = selected.2.word.map selected.2.program :=
    Map.map_map source _ selected.2.word
  have ordered : ((leftWord ++ rightWord).map source) =
      (selected.1.word.map selected.1.program) ++ (selected.2.word.map selected.2.program) :=
    (Map.map_append source leftWord rightWord).trans (congrArg₂ List.append leftPrograms rightPrograms)
  have wholeOriginal : observed.output = RefinementProgram.outputSum ((leftWord ++ rightWord).map source) :=
    observed.output_original.trans (congrArg RefinementProgram.outputSum
      ((congrArg (fun word => word.map
        (SignedSources.program (Filling.starFrom_refinement corners backward period original) actual))
        observed.data.occurrences.property).trans
          ((program_word corners backward period original firstAnchor lastAnchor actual).trans ordered.symm)))
  exact appendComparisonOfObservations source heads headOriginal leftWord rightWord
    selected.1.folds.1 selected.2.folds.1 observed.output
    (selected.1.folds_output.trans (congrArg RefinementProgram.outputSum leftPrograms.symm))
    (selected.2.folds_output.trans (congrArg RefinementProgram.outputSum rightPrograms.symm)) wholeOriginal

/-- The negative leaf retains its actual source reversal, not an inferred count negation. -/
public def forwardDifference
    (observed : SignedSources.Observation (Filling.starFrom_refinement corners backward period original) actual) :
    NamedEquivalent observed.output.name
      (CoherentNamed.add
        (leaves corners backward period original firstAnchor lastAnchor actual).1.observation.summary.folds.1
        (CoherentNamed.neg
          (leaves corners backward period original firstAnchor lastAnchor actual).2.observation.summary.folds.1
        )).name :=
  let selected := leaves corners backward period original firstAnchor lastAnchor actual
  (leafFolds corners backward period original firstAnchor lastAnchor actual observed).trans
    (Congruence.coherentAdd_respects selected.1.folds.1 selected.1.observation.summary.folds.1
      selected.2.folds.1 (CoherentNamed.neg selected.2.observation.summary.folds.1)
      (NamedEquivalent.refl _) selected.2.backwards.output)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Sources.Observation (WithSources)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Vector (DependentVector)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The original shifted corner factory occurs only as the retained source's geometric type index. -/
public abbrev corners (vertex : Fin 6) :=
  common.cornerPathFrom ((Octahedron.surface.links vertex).closedPath (closed vertex))
    (common.ray (referenceCorner (Octahedron.surface.links vertex).first.face)
      (transform ((closedCache vertex).star.transport.reverse Seams.bank).map.matrix
        (Filling.linkVector (realization := Reference.realization) vertex))
      (transform_nonzero ((closedCache vertex).star.transport.reverse Seams.bank).map _
        (Filling.linkVector_nonzero (realization := Reference.realization) vertex)))

/-- The same positive face period remains an erased parent index of its existing source observation. -/
public abbrev period (vertex : Fin 6) :=
  common.facePeriod (Octahedron.surface.links vertex).first.face (corners vertex).terminal

/-- The original supplied builder path remains only an erased observation index. -/
public abbrev builderPath (vertex : Fin 6) :=
  ((starRealizer vertex).build
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex)).2

/-- The saved original star output is its actual period-source fold minus its genuine reversed corner-source fold.

The existing complete observation stays supplied. Exact ordered programme
words and genuine reversed-source controllers derive the comparison; no
count, zero, source balance, period equality or Euler premise is supplied.
-/
public def meaning (vertex : Fin 6) :=
  let saved := builderSources vertex
  let raw := WithSources.ofObservation (parameter := 1) (positive := common.positive)
    (canonical := Realized.Canonical.canonical) (period := Realized.Canonical.canonicalFolds) (negative := false)
    (firstAnchor := saved.firstAnchor) (lastAnchor := saved.lastAnchor)
    (builderPath vertex) saved.rightSources saved.right
  let adopted := Filling.Realizer.starObservationOfCache
    (common := common) (bank := Seams.bank) Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    arcs (closedCache vertex).star
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) raw
  let source := adopted.val.sources
  let observed := adopted.val.observed
  let selected := Star.leaves (corners vertex) (corners vertex).chain.reverse (period vertex) rfl
    adopted.val.firstAnchor adopted.val.lastAnchor source
  let target := CoherentNamed.add selected.1.observation.summary.folds.1
    (CoherentNamed.neg selected.2.observation.summary.folds.1)
  let compared := forwardDifference (corners vertex) (corners vertex).chain.reverse (period vertex) rfl
    adopted.val.firstAnchor adopted.val.lastAnchor source observed
  have outputOriginal : observed.output = saved.right.output :=
    adopted.val.output_eq.trans (adopted.property.2.trans
      (WithSources.ofObservation_output (parameter := 1) (positive := common.positive)
        (canonical := Realized.Canonical.canonical) (period := Realized.Canonical.canonicalFolds)
        (negative := false) (firstAnchor := saved.firstAnchor) (lastAnchor := saved.lastAnchor)
        (builderPath vertex) saved.rightSources saved.right))
  let result := Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name target.name)
    compared outputOriginal
  let completed :
      (chosen : {value : _ // value = selected}) ×
      (output : CoherentNamed) ×
      {_comparison : NamedEquivalent saved.right.output.name output.name //
        output = CoherentNamed.add chosen.val.1.observation.summary.folds.1
          (CoherentNamed.neg chosen.val.2.observation.summary.folds.1)} :=
    ⟨⟨selected, rfl⟩, target, ⟨result, rfl⟩⟩
  (adopted, completed)

/-- Retain the actual six independent star comparisons and both complete source leaves once. -/
public def meanings := DependentVector.ofFn meaning

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Values

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning (Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Heterogeneous projection equalities retain their full original product value. -/
private theorem pair_heq {A B C D : Type _} {first : A} {last : B} {otherFirst : C} {otherLast : D}
    (left : HEq first otherFirst) (right : HEq last otherLast) :
    HEq (first, last) (otherFirst, otherLast) := by
  cases left
  cases right
  rfl

/-- The original star leaf reader retains exactly the two boundary-source values of its same signed source tree. -/
public theorem leaves_original {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (backward : Filling.ReverseCacheFrom corners) (period : Filling.PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (firstAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds corners.terminal)
    (lastAnchor : Endpoint.Observation Realized.Canonical.canonical Realized.Canonical.canonicalFolds base)
    (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false
      (Filling.starFrom_refinement corners backward period original) firstAnchor lastAnchor) :
    HEq (SignedSources.boundaryLeaf false (Filling.starFrom_refinement corners backward period original) actual)
        (⟨⟨period, rfl⟩, (leaves corners backward period original firstAnchor lastAnchor actual).1⟩ :
          (retained : {value : Filling.PeriodCacheFrom corners // value = period}) ×
            SignedSources.Original false retained.val) ∧
      HEq (SignedSources.boundaryLeaf true (Filling.starFrom_refinement corners backward period original) actual)
        (⟨⟨corners, rfl⟩, (leaves corners backward period original firstAnchor lastAnchor actual).2⟩ :
          (retained : {value : Filling.CornerCacheFrom (common := common) path base // value = corners}) ×
            SignedSources.Original true retained.val) := by
  let same := Filling.periodFrom_terminal corners period
  let face := (Refinement.ofOriginal period).cast rfl same
  let returned := Refinement.backward corners backward original
  have front := SignedSources.boundaryLeaf_joined_left face returned rfl actual
  have back := SignedSources.boundaryLeaf_joined_right face returned rfl actual
  exact ⟨front.trans (SignedSources.boundaryLeaf_forwardAtCast false period same
      firstAnchor actual.middleAnchor actual.left),
    back.trans (heq_of_eq (SignedSources.boundaryLeaf_backward corners backward original true actual.right))⟩

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Values

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary.Values

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

variable {vertexCount faceCount : Nat} {mesh : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing mesh}
  {orders : VectorData (Surface.Triangulation.LinkOrder mesh) vertexCount}
  {faceInputs : VectorData Purelib.Geometry.Surfaces.Triangulation.FaceData faceCount}
  {manifold : Surface.Triangulation.Manifold gluing orders}
  {surfaceRealization : Purelib.Geometry.Surfaces.Triangulation.Realization manifold faceInputs}
  {quadratic : Rational} {commonOriginal : CommonParameter surfaceRealization.bank quadratic}
  {seamBank : Bank commonOriginal} {baseFace : Fin faceCount}
  {word : Word commonOriginal baseFace baseFace} {filling : Filling seamBank word}

/-- Reindexing the same full readings transports only its original right boundary-leaf type. -/
private theorem readings_leaf (value : Filling.Realizer filling)
    (canonical : Diamond.Source quadratic) (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (before after : Filling.Realizer.Readings value input nonzero) (same : before = after)
    (actual : SignedSources.Pair canonical period before.2.1.2 before.1.2) (atEnd : Bool) :
    HEq (SignedSources.boundaryLeaf atEnd after.1.2
      (Eq.ndrec (motive := fun retained : Filling.Realizer.Readings value input nonzero =>
        SignedSources.Pair canonical period retained.2.1.2 retained.1.2) actual same).rightSources)
      (SignedSources.boundaryLeaf atEnd before.1.2 actual.rightSources) := by
  cases same
  rfl

/-- The retained source-at-builder view projects the same complete boundary source, without normalizing the builder. -/
private theorem builder_leaf (value : Filling.Realizer filling) (arcs : seamBank.Arcs)
    (canonical : Diamond.Source quadratic) (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (observed : Filling.Realizer.SourceObservation value arcs canonical period input nonzero) (atEnd : Bool) :
    HEq (SignedSources.boundaryLeaf atEnd (value.build input nonzero).2
      (sourcesAtBuilder value arcs canonical period input nonzero observed).rightSources)
      (SignedSources.boundaryLeaf atEnd observed.1.val.1.2 observed.2.rightSources) := by
  dsimp only [sourcesAtBuilder]
  exact readings_leaf value canonical period input nonzero observed.1.val _
    (observed.1.property.trans (value.readings_eq arcs input nonzero)) observed.2 atEnd

/-- Realizer equality preserves the original complete saved right boundary leaf. -/
private theorem realizer_leaf (first last : Filling.Realizer filling) (same : first = last)
    (arcs : seamBank.Arcs) (canonical : Diamond.Source quadratic)
    (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (observed : Filling.Realizer.SourceObservation first arcs canonical period input nonzero) (atEnd : Bool) :
    HEq (SignedSources.boundaryLeaf atEnd
      (Eq.ndrec (motive := fun retained =>
        Filling.Realizer.SourceObservation retained arcs canonical period input nonzero) observed same).1.val.1.2
      (Eq.ndrec (motive := fun retained =>
        Filling.Realizer.SourceObservation retained arcs canonical period input nonzero) observed same).2.rightSources)
      (SignedSources.boundaryLeaf atEnd observed.1.val.1.2 observed.2.rightSources) := by
  cases same
  rfl

/-- The saved ray projection changes only its two supplied endpoint indices. -/
private theorem rays_leaf {first last : Direction 1} {vertices : List Canonical}
    (firstValue lastValue : Direction 1) (firstOriginal : firstValue = first) (lastOriginal : lastValue = last)
    (path : Refinement common.positive first last vertices) (atEnd : Bool)
    {firstAnchor : Diamond.Source.Endpoint.Observation
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds first}
    {lastAnchor : Diamond.Source.Endpoint.Observation
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds last}
    (actual : SignedSources Realized.Canonical.canonical Realized.Canonical.canonicalFolds false
      path firstAnchor lastAnchor) :
    HEq (atRays firstValue lastValue firstOriginal lastOriginal path atEnd actual)
      (SignedSources.boundaryLeaf atEnd path actual) := by
  subst first
  subst last
  rfl

/-- The retained boundary coordinate transport changes no complete source-leaf value. -/
private theorem builder_cast {face : Fin 8} {seamWord : Word common face face}
    {originalFilling : Filling Seams.bank seamWord}
    (value : Filling.Realizer originalFilling) (atEnd : Bool)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (coordinates : value.transport.Coordinates input nonzero)
    (original : coordinates = value.build input nonzero)
    (leaf : SignedSources.BoundaryLeaf atEnd (_negative := false) coordinates.2) :
    HEq (atBuilder value atEnd input nonzero coordinates original leaf) leaf := by
  cases original
  rfl

/-- The retained realizer transport changes no complete source-leaf value. -/
private theorem realizer_cast {face : Fin 8} {seamWord : Word common face face}
    {originalFilling : Filling Seams.bank seamWord}
    (first last : Filling.Realizer originalFilling) (same : first = last) (atEnd : Bool)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (leaf : SignedSources.BoundaryLeaf atEnd (_negative := false) (first.build input nonzero).2) :
    HEq (atRealizer first last same atEnd input nonzero leaf) leaf := by
  cases same
  rfl

/-- Read the exact same original saved leaf through its supplied ray-index view. -/
private theorem saved_pair (vertex : Fin 6) :
    HEq (savedPair vertex)
      (SignedSources.boundaryLeaf false (interior vertex).1.val.1.2 (interior vertex).2.rightSources,
       SignedSources.boundaryLeaf true (interior vertex).1.val.1.2 (interior vertex).2.rightSources) := by
  dsimp only [savedPair]
  exact Star.Values.pair_heq (rays_leaf _ _ _ _ _ false _) (rays_leaf _ _ _ _ _ true _)

/-- The coordinate and realizer transports retain the same complete boundary leaf. -/
private theorem builder_realizer_cast {face : Fin 8} {seamWord : Word common face face}
    {filling : Filling Seams.bank seamWord} (source target : Filling.Realizer filling)
    (same : source = target) (atEnd : Bool) (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (coordinates : source.transport.Coordinates input nonzero)
    (original : coordinates = source.build input nonzero)
    (leaf : SignedSources.BoundaryLeaf atEnd (_negative := false) coordinates.2) :
    HEq (atRealizer source target same atEnd input nonzero
      (atBuilder source atEnd input nonzero coordinates original leaf)) leaf :=
  (realizer_cast source target same atEnd input nonzero _).trans
    (builder_cast source atEnd input nonzero coordinates original leaf)

/-- Exact component readbacks recover the whole retained original pair. -/
private theorem pair_heq_of_components {A B C D : Type _} {first : A} {last : B} (original : C × D)
    (left : HEq first original.1) (right : HEq last original.2) : HEq (first, last) original := by
  cases original
  exact Star.Values.pair_heq left right

/-- Both original boundary-source casts retain the complete supplied saved pair. -/
private theorem pair_original (vertex : Fin 6) : HEq (Boundary.pair vertex) (savedPair vertex) := by
  dsimp only [Boundary.pair]
  let saved := interior vertex
  let leaves := savedPair vertex
  let input := Filling.linkVector (realization := Reference.realization) vertex
  have nonzero := Filling.linkVector_nonzero (realization := Reference.realization) vertex
  have original := (source_coordinates vertex).trans (coordinates_original vertex)
  have first := builder_realizer_cast (realizer vertex) (starRealizer vertex) (realizer_original vertex)
    false input nonzero saved.1.val.1 original leaves.1
  have last := builder_realizer_cast (realizer vertex) (starRealizer vertex) (realizer_original vertex)
    true input nonzero saved.1.val.1 original leaves.2
  have retained := pair_heq_of_components leaves first last
  exact retained

/-- The original builder source view retains the complete same boundary leaf at either signed endpoint. -/
private theorem builder_original (vertex : Fin 6) (atEnd : Bool) :
    HEq (SignedSources.boundaryLeaf atEnd
      ((starRealizer vertex).build
        (Filling.linkVector (realization := Reference.realization) vertex)
        (Filling.linkVector_nonzero (realization := Reference.realization) vertex)).2
      (builderSources vertex).rightSources)
      (SignedSources.boundaryLeaf atEnd (interior vertex).1.val.1.2 (interior vertex).2.rightSources) :=
  (builder_leaf (starRealizer vertex) arcs Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (starObserved vertex) atEnd).trans
    (realizer_leaf (realizer vertex) (starRealizer vertex) (realizer_original vertex) arcs
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (interior vertex) atEnd)

/-- The retained boundary bank is exactly the same two original leaves read from the saved builder-source view. -/
public theorem banks_builder (vertex : Fin 6) :
    Boundary.banks.get vertex =
      (SignedSources.boundaryLeaf false
          ((starRealizer vertex).build
            (Filling.linkVector (realization := Reference.realization) vertex)
            (Filling.linkVector_nonzero (realization := Reference.realization) vertex)).2
          (builderSources vertex).rightSources,
        SignedSources.boundaryLeaf true
          ((starRealizer vertex).build
            (Filling.linkVector (realization := Reference.realization) vertex)
            (Filling.linkVector_nonzero (realization := Reference.realization) vertex)).2
          (builderSources vertex).rightSources) := by
  have saved := (heq_of_eq (Boundary.banks_original vertex)).trans
    ((pair_original vertex).trans (saved_pair vertex))
  have builder := Star.Values.pair_heq (builder_original vertex false) (builder_original vertex true)
  exact eq_of_heq (saved.trans builder.symm)

/-- Reindexing complete readings preserves the original whole right-output pointer. -/
private theorem readings_output (value : Filling.Realizer filling)
    (canonical : Diamond.Source quadratic) (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (before after : Filling.Realizer.Readings value input nonzero) (same : before = after)
    (actual : SignedSources.Pair canonical period before.2.1.2 before.1.2) :
    (Eq.ndrec (motive := fun retained : Filling.Realizer.Readings value input nonzero =>
      SignedSources.Pair canonical period retained.2.1.2 retained.1.2) actual same).right.output =
      actual.right.output := by
  cases same
  rfl

/-- The original builder-index source view reads its same saved whole output. -/
private theorem builder_output (value : Filling.Realizer filling) (arcs : seamBank.Arcs)
    (canonical : Diamond.Source quadratic) (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (observed : Filling.Realizer.SourceObservation value arcs canonical period input nonzero) :
    (sourcesAtBuilder value arcs canonical period input nonzero observed).right.output = observed.2.right.output := by
  dsimp only [sourcesAtBuilder]
  exact readings_output value canonical period input nonzero observed.1.val _
    (observed.1.property.trans (value.readings_eq arcs input nonzero)) observed.2

/-- Original realizer equality preserves the same independently observed whole right output. -/
private theorem realizer_output (first last : Filling.Realizer filling) (same : first = last)
    (arcs : seamBank.Arcs) (canonical : Diamond.Source quadratic)
    (period : CoherentNamed × GeometricApproximation)
    (input : Point Rational) (nonzero : input ≠ ⟨0, 0⟩)
    (observed : Filling.Realizer.SourceObservation first arcs canonical period input nonzero) :
    (Eq.ndrec (motive := fun retained =>
      Filling.Realizer.SourceObservation retained arcs canonical period input nonzero) observed same).2.right.output =
      observed.2.right.output := by
  cases same
  rfl

/-- The original star source controller concerns exactly the independently saved filled output. -/
public theorem output_original (vertex : Fin 6) :
    (builderSources vertex).right.output = (interior vertex).2.right.output :=
  (builder_output (starRealizer vertex) arcs Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (starObserved vertex)).trans
    (realizer_output (realizer vertex) (starRealizer vertex) (realizer_original vertex) arcs
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds
      (Filling.linkVector (realization := Reference.realization) vertex)
      (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (interior vertex))

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Boundary.Values
