module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Boundary

/-!
# Complete sources on retained vertex stars

The original shifted corner and period caches determine the signed endpoint
leaves of a retained star realizer. Endpoint-index transport adopts their
complete supplied observations without rebuilding geometry or source data.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Realizer

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

set_option genInjectivity false in
/-- The same positive face-period and negative original-corner sources retain their entire realization parents. -/
structure StarSources {first last : Corner owner}
    {path : Incidence.Path surface.incidence first last}
    {base : Direction parameter} (corners : CornerCacheFrom (common := common) path base)
    (period : PeriodCacheFrom corners) where
  /-- The retained positive face-period boundary leaf. -/
  periodLeaf : (retained : {value : PeriodCacheFrom corners // value = period}) ×
    RefinementSources.Original false retained.val
  /-- The retained negative original-corner boundary leaf. -/
  cornersLeaf : (retained : {value : CornerCacheFrom (common := common) path base // value = corners}) ×
    RefinementSources.Original true retained.val

include vertexCount faceCount owner gluing orders inputs surface realization parameter common in
/-- The first signed leaf of the supplied star refinement is its original period cache. -/
private theorem starSources_period_type
    {first last : Corner owner}
    {path : Incidence.Path surface.incidence first last}
    {base : Direction parameter} (corners : CornerCacheFrom (common := common) path base)
    (backward : ReverseCacheFrom corners) (period : PeriodCacheFrom corners)
    (original : backward.original = corners.chain) :
    RefinementSources.BoundaryLeaf false (_negative := false)
        (starFrom_refinement corners backward period original) =
      ((retained : {value : PeriodCacheFrom corners // value = period}) ×
        RefinementSources.Original false retained.val) :=
  RefinementSources.boundaryLeaf_cast_type (negative := false)
    rfl (periodFrom_terminal corners period) (Refinement.ofOriginal period) false

/-- Adopt the two completed star leaves using only their original endpoint-index transport.

Both complete source observations and realization caches are supplied.
The cast changes their dependent types; it builds no geometry or sources.
-/
def starSources
    {first last : Corner owner}
    {path : Incidence.Path surface.incidence first last}
    {base : Direction parameter} (corners : CornerCacheFrom (common := common) path base)
    (backward : ReverseCacheFrom corners) (period : PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (actual : RefinementSources.BoundaryLeaf false (_negative := false)
        (starFrom_refinement corners backward period original) ×
      RefinementSources.BoundaryLeaf true (_negative := false)
        (starFrom_refinement corners backward period original)) : StarSources corners period :=
  ⟨Eq.ndrec (motive := fun value : Type 3 => value) actual.1
      (starSources_period_type corners backward period original),
    actual.2⟩

include vertexCount faceCount owner gluing orders inputs surface realization parameter common in
/-- The star adopter retains both original complete boundary-source leaves. -/
theorem starSources_original
    {first last : Corner owner}
    {path : Incidence.Path surface.incidence first last}
    {base : Direction parameter} (corners : CornerCacheFrom (common := common) path base)
    (backward : ReverseCacheFrom corners) (period : PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (actual : RefinementSources.BoundaryLeaf false (_negative := false)
        (starFrom_refinement corners backward period original) ×
      RefinementSources.BoundaryLeaf true (_negative := false)
        (starFrom_refinement corners backward period original)) :
    HEq (starSources corners backward period original actual).periodLeaf actual.1 ∧
      HEq (starSources corners backward period original actual).cornersLeaf actual.2 :=
  ⟨eqRec_heq (φ := fun value : Type 3 => value)
      (starSources_period_type corners backward period original) actual.1,
    HEq.rfl⟩

/-- The original shifted star sources keep their same cached transport, corner path and complete positive period. -/
abbrev StarCacheSources {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (cached : StarCache bank vertex closed) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let base := common.ray (referenceCorner (surface.links vertex).first.face)
    (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)
  let corners := common.cornerPathFrom path base
  StarSources corners (common.facePeriod (surface.links vertex).first.face corners.terminal)

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank in
/-- The original star builder's first signed leaf retains the shifted original period source parent. -/
private theorem starCacheSources_period_type {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    RefinementSources.BoundaryLeaf false (_negative := false)
        ((realize arcs cached.filling).build vector nonzero).2 =
      (let path := (surface.links vertex).closedPath closed
       let target := cached.transport.reverse bank
       let base := common.ray (referenceCorner (surface.links vertex).first.face)
         (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)
       let corners := common.cornerPathFrom path base
       let period := common.facePeriod (surface.links vertex).first.face corners.terminal
       (retained : {value : PeriodCacheFrom corners // value = period}) ×
         RefinementSources.Original false retained.val) := by
  dsimp only [StarCache.filling, StarCache.fillingAt, realize, Realizer.ofStar, Realizer.build, starCoordinates]
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let corners := common.cornerPathFrom path
    (common.ray (referenceCorner (surface.links vertex).first.face)
      (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
  let backward := corners.chain.reverse
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners backward period rfl
  have endpoint := star_reference_terminal vertex closed path rfl cached.transport cached.corners cached.backward
    cached.original_eq cached.period target vector nonzero corners
  exact (RefinementSources.boundaryLeaf_cast_type (negative := false) endpoint rfl coordinate false).trans
    (starSources_period_type corners backward period rfl)

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank in
/-- The original star builder's last signed leaf retains the shifted original corner source parent. -/
private theorem starCacheSources_corners_type {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    RefinementSources.BoundaryLeaf true (_negative := false)
        ((realize arcs cached.filling).build vector nonzero).2 =
      (let path := (surface.links vertex).closedPath closed
       let target := cached.transport.reverse bank
       let base := common.ray (referenceCorner (surface.links vertex).first.face)
         (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)
       let corners := common.cornerPathFrom path base
       (retained : {value : CornerCacheFrom (common := common) path base // value = corners}) ×
         RefinementSources.Original true retained.val) := by
  dsimp only [StarCache.filling, StarCache.fillingAt, realize, Realizer.ofStar, Realizer.build, starCoordinates]
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let corners := common.cornerPathFrom path
    (common.ray (referenceCorner (surface.links vertex).first.face)
      (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
  let backward := corners.chain.reverse
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners backward period rfl
  have endpoint := star_reference_terminal vertex closed path rfl cached.transport cached.corners cached.backward
    cached.original_eq cached.period target vector nonzero corners
  exact RefinementSources.boundaryLeaf_cast_type (negative := false) endpoint rfl coordinate true

/-- Adopt the already projected builder leaves as their same original shifted-star source tuples.

The realizer and cache determine only erased indices. The supplied pair is
retained in full, with no call to a coordinate, geometry or source factory.
-/
def starSourcesOfCache {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : RefinementSources.BoundaryLeaf false (_negative := false)
        ((realize arcs cached.filling).build vector nonzero).2 ×
      RefinementSources.BoundaryLeaf true (_negative := false)
        ((realize arcs cached.filling).build vector nonzero).2) : StarCacheSources cached vector nonzero :=
  ⟨Eq.ndrec (motive := fun value : Type 3 => value) actual.1
      (starCacheSources_period_type arcs cached vector nonzero),
    Eq.ndrec (motive := fun value : Type 3 => value) actual.2
      (starCacheSources_corners_type arcs cached vector nonzero)⟩

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank in
/-- The cache adopter changes only dependent indices and retains both supplied source leaves. -/
theorem starSourcesOfCache_original {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : RefinementSources.BoundaryLeaf false (_negative := false)
        ((realize arcs cached.filling).build vector nonzero).2 ×
      RefinementSources.BoundaryLeaf true (_negative := false)
        ((realize arcs cached.filling).build vector nonzero).2) :
    HEq (starSourcesOfCache arcs cached vector nonzero actual).periodLeaf actual.1 ∧
      HEq (starSourcesOfCache arcs cached vector nonzero actual).cornersLeaf actual.2 :=
  ⟨eqRec_heq (φ := fun value : Type 3 => value)
      (starCacheSources_period_type arcs cached vector nonzero) actual.1,
    eqRec_heq (φ := fun value : Type 3 => value)
      (starCacheSources_corners_type arcs cached vector nonzero) actual.2⟩

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Sources.Observation (WithSources)

variable (canonical : Diamond.Source parameter) (periodFolds : CoherentNamed × GeometricApproximation)

/-- The same original star source tuple retains both endpoint caches and its saved whole observation. -/
abbrev StarObservation {first last : Corner owner}
    {path : Incidence.Path surface.incidence first last} {base : Direction parameter}
    (corners : CornerCacheFrom (common := common) path base) (backward : ReverseCacheFrom corners)
    (period : PeriodCacheFrom corners) (original : backward.original = corners.chain) :=
  WithSources (canonical := canonical) (period := periodFolds) (negative := false)
    (starFrom_refinement corners backward period original)

/-- The actual builder's complete observation is indexed by its same shifted corner and original period caches. -/
abbrev StarCacheObservation {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (cached : StarCache bank vertex closed) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let base := common.ray (referenceCorner (surface.links vertex).first.face)
    (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero)
  let corners := common.cornerPathFrom path base
  StarObservation (common := common) canonical periodFolds corners corners.chain.reverse
    (common.facePeriod (surface.links vertex).first.face corners.terminal) rfl

/-- Adopt the same complete saved builder observation using only its original endpoint equality.

Both anchors, the original source tree and its complete whole observation
remain supplied. The typed certificates retain the whole value and its
same output; no coordinate, programme, head or observation is prepared.
-/
def starObservationOfCache {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := canonical) (period := periodFolds) (negative := false)
      ((realize arcs cached.filling).build vector nonzero).2) :
    {value : StarCacheObservation (common := common) canonical periodFolds cached vector nonzero //
      @HEq _ value _ actual ∧ value.output = actual.output} := by
  dsimp only [StarCache.filling, StarCache.fillingAt, realize, Realizer.ofStar, Realizer.build, starCoordinates,
    StarCacheObservation, StarObservation] at actual ⊢
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let corners := common.cornerPathFrom path
    (common.ray (referenceCorner (surface.links vertex).first.face)
      (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
  let backward := corners.chain.reverse
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners backward period rfl
  have endpoint := star_reference_terminal vertex closed path rfl cached.transport cached.corners cached.backward
    cached.original_eq cached.period target vector nonzero corners
  exact WithSources.ofEndpointCast (parameter := parameter) (positive := common.positive)
    (canonical := canonical) (period := periodFolds) (negative := false)
    endpoint rfl coordinate actual

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank canonical periodFolds in
/-- The builder adopter retains its entire supplied original source and observation tuple. -/
theorem starObservationOfCache_original {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := canonical) (period := periodFolds) (negative := false)
      ((realize arcs cached.filling).build vector nonzero).2) :
    @HEq _ (starObservationOfCache (common := common) (bank := bank) canonical periodFolds
      arcs cached vector nonzero actual).val _ actual :=
  (starObservationOfCache (common := common) (bank := bank) canonical periodFolds
    arcs cached vector nonzero actual).property.1

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank canonical periodFolds in
/-- Read the same saved complete whole output after the original builder endpoint transport. -/
theorem starObservationOfCache_output {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := canonical) (period := periodFolds) (negative := false)
      ((realize arcs cached.filling).build vector nonzero).2) :
    (starObservationOfCache (common := common) (bank := bank) canonical periodFolds
      arcs cached vector nonzero actual).val.output = actual.output :=
  (starObservationOfCache (common := common) (bank := bank) canonical periodFolds
    arcs cached vector nonzero actual).property.2

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank canonical periodFolds in
/-- The original star-cache adopter preserves the full pair of supplied boundary source leaves.

The genuine retained inverse transport and original corner/period caches
supply the endpoint cast. Its whole-observation equality transports both
complete source leaves; no coordinate, programme or observation factory
runs and no output, count or projected-phase equality replaces the pair.
-/
theorem starObservationOfCache_boundaries {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := canonical) (period := periodFolds) (negative := false)
      ((realize arcs cached.filling).build vector nonzero).2) :
    let path := (surface.links vertex).closedPath closed
    let target := cached.transport.reverse bank
    let corners := common.cornerPathFrom path
      (common.ray (referenceCorner (surface.links vertex).first.face)
        (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
    let period := common.facePeriod (surface.links vertex).first.face corners.terminal
    let coordinate := starFrom_refinement corners corners.chain.reverse period rfl
    let adopted := starObservationOfCache (common := common) (bank := bank) canonical periodFolds
      arcs cached vector nonzero actual
    HEq (WithSources.boundaryPair coordinate adopted.val)
      (WithSources.boundaryPair ((realize arcs cached.filling).build vector nonzero).2 actual) := by
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let corners := common.cornerPathFrom path
    (common.ray (referenceCorner (surface.links vertex).first.face)
      (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners corners.chain.reverse period rfl
  have endpoint := star_reference_terminal vertex closed path rfl cached.transport cached.corners cached.backward
    cached.original_eq cached.period target vector nonzero corners
  have original := starObservationOfCache_original (common := common) (bank := bank) canonical periodFolds
    arcs cached vector nonzero actual
  dsimp only [StarCache.filling, StarCache.fillingAt, realize, ofStar, build, starCoordinates] at actual original ⊢
  exact WithSources.boundaryPair_cast endpoint rfl coordinate actual _ original

/-- Endpoint-index casts preserve each individual projected boundary leaf of a retained whole observation. -/
private theorem boundaryLeaves_cast {first last otherFirst otherLast : Direction parameter} {vertices}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Rational.Polygon.Turning.Realization.Refinement common.positive first last vertices)
    (before : WithSources (canonical := canonical) (period := periodFolds) (negative := false)
      (path.cast firstSame lastSame))
    (after : WithSources (canonical := canonical) (period := periodFolds) (negative := false) path)
    (same : HEq after before) :
    HEq (WithSources.boundaryPair path after).1
        (WithSources.boundaryPair (path.cast firstSame lastSame) before).1 ∧
      HEq (WithSources.boundaryPair path after).2
        (WithSources.boundaryPair (path.cast firstSame lastSame) before).2 := by
  cases firstSame
  cases lastSame
  have pathEq := Rational.Polygon.Turning.Realization.Refinement.cast_rfl path
  revert before same
  rewrite [pathEq]
  intro before same
  have equal : after = before := eq_of_heq same
  cases equal
  exact ⟨HEq.rfl, HEq.rfl⟩

include vertexCount faceCount owner gluing orders inputs surface realization parameter common
  bank canonical periodFolds in
/-- The original star-cache adopter preserves each individual projected boundary source leaf. -/
theorem starObservationOfCache_boundaryLeaves {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (arcs : bank.Arcs) (cached : StarCache bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := canonical) (period := periodFolds) (negative := false)
      ((realize arcs cached.filling).build vector nonzero).2) :
    let path := (surface.links vertex).closedPath closed
    let target := cached.transport.reverse bank
    let corners := common.cornerPathFrom path
      (common.ray (referenceCorner (surface.links vertex).first.face)
        (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
    let period := common.facePeriod (surface.links vertex).first.face corners.terminal
    let coordinate := starFrom_refinement corners corners.chain.reverse period rfl
    let adopted := starObservationOfCache (common := common) (bank := bank) canonical periodFolds
      arcs cached vector nonzero actual
    HEq (WithSources.boundaryPair coordinate adopted.val).1
        (WithSources.boundaryPair ((realize arcs cached.filling).build vector nonzero).2 actual).1 ∧
      HEq (WithSources.boundaryPair coordinate adopted.val).2
        (WithSources.boundaryPair ((realize arcs cached.filling).build vector nonzero).2 actual).2 := by
  let path := (surface.links vertex).closedPath closed
  let target := cached.transport.reverse bank
  let corners := common.cornerPathFrom path
    (common.ray (referenceCorner (surface.links vertex).first.face)
      (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))
  let period := common.facePeriod (surface.links vertex).first.face corners.terminal
  let coordinate := starFrom_refinement corners corners.chain.reverse period rfl
  have endpoint := star_reference_terminal vertex closed path rfl cached.transport cached.corners cached.backward
    cached.original_eq cached.period target vector nonzero corners
  have original := starObservationOfCache_original (common := common) (bank := bank) canonical periodFolds
    arcs cached vector nonzero actual
  dsimp only [StarCache.filling, StarCache.fillingAt, realize, ofStar, build, starCoordinates] at actual original ⊢
  exact boundaryLeaves_cast (common := common) canonical periodFolds endpoint rfl coordinate actual _ original

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Realizer
