module

import Purelib.Algebra.Field.ExplicitField
import Purelib.Topology.Surface.Triangulation.Preparation

import Purelib.Topology.Surface.Triangulation.Link.Path

import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Approximation.Gaussian.Equivalence

import Purelib.Examples.Geometry.Sphere.Reference
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based

/-!
# Matched original star leaves and weighted source comparisons

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Values

open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Sources.Observation (WithSources)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Read both full original boundary values of a supplied complete observation tuple. -/
private def boundaries {first last : Direction 1} {vertices : List Canonical}
    (path : Refinement common.positive first last vertices)
    (actual : WithSources (canonical := Realized.Canonical.canonical)
      (period := Realized.Canonical.canonicalFolds) (negative := false) path) :=
  (SignedSources.boundaryLeaf false path actual.sources,
    SignedSources.boundaryLeaf true path actual.sources)

/-- The shared original-owner projection preserves the full original boundary-pair expression. -/
private theorem boundaries_shared {first last : Direction 1} {vertices : List Canonical}
    (path : Refinement common.positive first last vertices)
    (actual : WithSources (canonical := Realized.Canonical.canonical)
      (period := Realized.Canonical.canonicalFolds) (negative := false) path) :
    WithSources.boundaryPair path actual = boundaries path actual :=
  WithSources.boundaryPair_original path actual

/-- The original cache determines the same shifted corner parent, used only in the source's erased indices. -/
private abbrev cacheCorners {vertex : Fin 6} {closed : (Octahedron.orders vertex).closed = true}
    (cached : Filling.StarCache Seams.bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  let path := (Octahedron.surface.links vertex).closedPath closed
  let target := cached.transport.reverse Seams.bank
  common.cornerPathFrom path
    (common.ray (referenceCorner (Octahedron.surface.links vertex).first.face)
      (transform target.map.matrix vector) (transform_nonzero target.map vector nonzero))

/-- The complete star observation adopter retains both exact source leaves through its original endpoint equality. -/
private theorem adoption_pair {vertex : Fin 6} {closed : (Octahedron.orders vertex).closed = true}
    (cached : Filling.StarCache Seams.bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := Realized.Canonical.canonical)
      (period := Realized.Canonical.canonicalFolds) (negative := false)
      ((Filling.realize arcs cached.filling).build vector nonzero).2) :
    let corners := cacheCorners cached vector nonzero
    let period := common.facePeriod (Octahedron.surface.links vertex).first.face corners.terminal
    let path := Filling.starFrom_refinement corners corners.chain.reverse period rfl
    let adopted := Filling.Realizer.starObservationOfCache (common := common) (bank := Seams.bank)
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds arcs cached vector nonzero actual
    HEq (boundaries path adopted.val).1
        (boundaries ((Filling.realize arcs cached.filling).build vector nonzero).2 actual).1 ∧
      HEq (boundaries path adopted.val).2
        (boundaries ((Filling.realize arcs cached.filling).build vector nonzero).2 actual).2 := by
  let corners := cacheCorners cached vector nonzero
  let period := common.facePeriod (Octahedron.surface.links vertex).first.face corners.terminal
  let path := Filling.starFrom_refinement corners corners.chain.reverse period rfl
  let adopted := Filling.Realizer.starObservationOfCache (common := common) (bank := Seams.bank)
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds arcs cached vector nonzero actual
  have compared := Filling.Realizer.starObservationOfCache_boundaryLeaves (common := common) (bank := Seams.bank)
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds arcs cached vector nonzero actual
  have leftFirst := congrArg Prod.fst (boundaries_shared path adopted.val)
  have rightFirst := congrArg Prod.fst
    (boundaries_shared ((Filling.realize arcs cached.filling).build vector nonzero).2 actual)
  have leftLast := congrArg Prod.snd (boundaries_shared path adopted.val)
  have rightLast := congrArg Prod.snd
    (boundaries_shared ((Filling.realize arcs cached.filling).build vector nonzero).2 actual)
  exact ⟨(heq_of_eq leftFirst.symm).trans (compared.1.trans (heq_of_eq rightFirst)),
    (heq_of_eq leftLast.symm).trans (compared.2.trans (heq_of_eq rightLast))⟩

/-- The original signed source leaves keep their full period and corner realization parents. -/
private def starPair {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (backward : Filling.ReverseCacheFrom corners) (period : Filling.PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (actual : Filling.Realizer.StarObservation Realized.Canonical.canonical
      Realized.Canonical.canonicalFolds corners backward period original) :
    Filling.Realizer.StarSources corners period :=
  let selected := leaves corners backward period original actual.firstAnchor actual.lastAnchor actual.sources
  ⟨⟨⟨period, rfl⟩, selected.1⟩, ⟨⟨corners, rfl⟩, selected.2⟩⟩

/-- Both cache-adoption routes retain the same whole original pair, rather than merely equal outputs or counts. -/
private theorem cache_pair {vertex : Fin 6} {closed : (Octahedron.orders vertex).closed = true}
    (cached : Filling.StarCache Seams.bank vertex closed)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : WithSources (canonical := Realized.Canonical.canonical)
      (period := Realized.Canonical.canonicalFolds) (negative := false)
      ((Filling.realize arcs cached.filling).build vector nonzero).2) :
    let corners := cacheCorners cached vector nonzero
    let period := common.facePeriod (Octahedron.surface.links vertex).first.face corners.terminal
    let adopted := Filling.Realizer.starObservationOfCache (common := common) (bank := Seams.bank)
      Realized.Canonical.canonical Realized.Canonical.canonicalFolds arcs cached vector nonzero actual
    Filling.Realizer.starSourcesOfCache arcs cached vector nonzero
      (boundaries ((Filling.realize arcs cached.filling).build vector nonzero).2 actual) =
      starPair corners corners.chain.reverse period rfl adopted.val := by
  let corners := cacheCorners cached vector nonzero
  let period := common.facePeriod (Octahedron.surface.links vertex).first.face corners.terminal
  let adopted := Filling.Realizer.starObservationOfCache (common := common) (bank := Seams.bank)
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds arcs cached vector nonzero actual
  have original := Filling.Realizer.starSourcesOfCache_original arcs cached vector nonzero
    (boundaries ((Filling.realize arcs cached.filling).build vector nonzero).2 actual)
  have sourceSame := adoption_pair cached vector nonzero actual
  have selected := Star.Values.leaves_original corners corners.chain.reverse period rfl
    adopted.val.firstAnchor adopted.val.lastAnchor adopted.val.sources
  exact congrArg₂ Filling.Realizer.StarSources.mk
    (eq_of_heq (original.1.trans (sourceSame.1.symm.trans selected.1)))
    (eq_of_heq (original.2.trans (sourceSame.2.symm.trans selected.2)))

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Values

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → SignedSources
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Sources.Observation (WithSources)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The original observation remains a supplied tuple, used here only in erased source-identity statements. -/
private abbrev raw (vertex : Fin 6) :=
  let saved := builderSources vertex
  WithSources.ofObservation (parameter := 1) (positive := common.positive)
    (canonical := Realized.Canonical.canonical) (period := Realized.Canonical.canonicalFolds) (negative := false)
    (firstAnchor := saved.firstAnchor) (lastAnchor := saved.lastAnchor)
    (builderPath vertex) saved.rightSources saved.right

/-- The same supplied tuple has its original star indices by the retained complete-value adopter. -/
private abbrev adopted (vertex : Fin 6) :=
  Filling.Realizer.starObservationOfCache (common := common) (bank := Seams.bank)
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds arcs (closedCache vertex).star
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (raw vertex)

/-- The original signed source pair is only a type index for adoption of the already completed weighted caches. -/
private abbrev sourcePair (vertex : Fin 6) :=
  Values.starPair (corners vertex) (corners vertex).chain.reverse (period vertex) rfl (adopted vertex).val

/-- Both retained weighted banks keep the same original period and corner sources as the saved star telescope. -/
private theorem selected_original (vertex : Fin 6) :
    Boundary.Selected.banks.get vertex = sourcePair vertex := by
  let saved := builderSources vertex
  have supplied : Values.boundaries (builderPath vertex) (raw vertex) =
      (SignedSources.boundaryLeaf
          false (builderPath vertex) saved.rightSources,
        SignedSources.boundaryLeaf
          true (builderPath vertex) saved.rightSources) := by
    have original := WithSources.ofObservation_original (parameter := 1) (positive := common.positive)
      (canonical := Realized.Canonical.canonical) (period := Realized.Canonical.canonicalFolds) (negative := false)
      (firstAnchor := saved.firstAnchor) (lastAnchor := saved.lastAnchor)
      (builderPath vertex) saved.rightSources saved.right
    exact congrArg (Values.boundaries (builderPath vertex)) original
  let fromPair := Filling.Realizer.starSourcesOfCache arcs (closedCache vertex).star
    (Filling.linkVector (realization := Reference.realization) vertex)
    (Filling.linkVector_nonzero (realization := Reference.realization) vertex)
  exact (Boundary.Selected.banks_original vertex).trans
    ((congrArg fromPair (Boundary.Values.banks_builder vertex)).trans
      ((congrArg fromPair supplied.symm).trans
        (Values.cache_pair (closedCache vertex).star
          (Filling.linkVector (realization := Reference.realization) vertex)
          (Filling.linkVector_nonzero (realization := Reference.realization) vertex) (raw vertex))))

/-- Package the complete original leaf parents without changing either supplied source. -/
private def leafPair {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (period : Filling.PeriodCacheFrom corners)
    (selected : SignedSources.Original false period × SignedSources.Original true corners) :
    Filling.Realizer.StarSources corners period :=
  ⟨⟨⟨period, rfl⟩, selected.1⟩, ⟨⟨corners, rfl⟩, selected.2⟩⟩

/-- The same original star source projection has its complete literal parent/source tuple equation. -/
private theorem star_pair {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (backward : Filling.ReverseCacheFrom corners) (period : Filling.PeriodCacheFrom corners)
    (original : backward.original = corners.chain)
    (actual : Filling.Realizer.StarObservation Realized.Canonical.canonical
      Realized.Canonical.canonicalFolds corners backward period original) :
    Values.starPair corners backward period original actual =
      leafPair corners period (leaves corners backward period original actual.firstAnchor actual.lastAnchor
        actual.sources) := rfl

/-- Read the exact same selected source leaves from the retained whole-star tuple. -/
private theorem source_original (vertex : Fin 6) :
    (meanings.get vertex).2.1.val =
      leaves (corners vertex) (corners vertex).chain.reverse (period vertex) rfl
        (adopted vertex).val.firstAnchor (adopted vertex).val.lastAnchor (adopted vertex).val.sources :=
  (meanings.get vertex).2.1.property

/-- Both original saved weighted tuples belong to exactly the actual cached whole-star source leaves. -/
private theorem actual_pair (vertex : Fin 6) :
    Boundary.Selected.banks.get vertex =
      leafPair (corners vertex) (period vertex) (meanings.get vertex).2.1.val :=
  (selected_original vertex).trans
    ((star_pair (corners vertex) (corners vertex).chain.reverse (period vertex) rfl (adopted vertex).val).trans
      (congrArg (leafPair (corners vertex) (period vertex)) (source_original vertex).symm))

/-- The two existing weighted banks retain the complete original tuple parents. -/
private abbrev CompletedPair {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (period : Filling.PeriodCacheFrom corners) (actual : Filling.Realizer.StarSources corners period) :=
  Boundary.Selected.Weighted.Completed actual.periodLeaf.1.val actual.periodLeaf.2.sources
      actual.periodLeaf.2.observation ×
    Boundary.Selected.Weighted.Completed actual.cornersLeaf.1.val actual.cornersLeaf.2.sources
      actual.cornersLeaf.2.observation

/-- Exact leaf-indexed weighted tuples keep the same source and observation owners directly. -/
public abbrev CompletedLeaves {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (period : Filling.PeriodCacheFrom corners)
    (selected : SignedSources.Original false period × SignedSources.Original true corners) :=
  Boundary.Selected.Weighted.Completed period selected.1.sources selected.1.observation ×
    Boundary.Selected.Weighted.Completed corners selected.2.sources selected.2.observation

/-- Adopt both original completed weighted tuple pointers at their exact supplied leaf indices. -/
private def weightedFrom {first last : Corner Octahedron.owner}
    {path : Incidence.Path Octahedron.surface.incidence first last} {base : Direction 1}
    (corners : Filling.CornerCacheFrom (common := common) path base)
    (period : Filling.PeriodCacheFrom corners)
    (selected : SignedSources.Original false period × SignedSources.Original true corners)
    (actual : Filling.Realizer.StarSources corners period) (cached : CompletedPair corners period actual)
    (same : actual = leafPair corners period selected) : CompletedLeaves corners period selected := by
  let result := Eq.ndrec (motive := fun value => CompletedPair corners period value) cached same
  dsimp only [CompletedPair, leafPair, CompletedLeaves] at result ⊢
  exact result

/-- The entry wrapper consumes the old weighted tuple directly; every geometry and source index is erased. -/
public def weighted (vertex : Fin 6) :
    CompletedLeaves (corners vertex) (period vertex) (meanings.get vertex).2.1.val :=
  weightedFrom (corners vertex) (period vertex) (meanings.get vertex).2.1.val
    (Boundary.Selected.banks.get vertex) (Boundary.Selected.Weighted.completed.get vertex) (actual_pair vertex)

/-- Retain the same six completed weighted tuples before any whole-source comparison callback. -/
public def weightedBanks := DependentVector.ofFn weighted

/-- Read the existing positive-leaf weighted controller at the same explicitly displayed source head. -/
public def firstCompared (vertex : Fin 6) :
    NamedEquivalent (meanings.get vertex).2.1.val.1.observation.summary.folds.1.name
      (weightedBanks.get vertex).1.output.name :=
  (weightedBanks.get vertex).1.meaning

/-- Read the existing forward corner-leaf weighted controller at its same displayed original head. -/
public def lastCompared (vertex : Fin 6) :
    NamedEquivalent (meanings.get vertex).2.1.val.2.observation.summary.folds.1.name
      (weightedBanks.get vertex).2.output.name :=
  (weightedBanks.get vertex).2.meaning

/-- Compose the same whole and two weighted controllers at their six explicit retained head values. -/
public def referenceOfHeads (sourceOutput beforeTarget firstHead lastHead firstTarget lastTarget : CoherentNamed)
    (whole : NamedEquivalent sourceOutput.name beforeTarget.name)
    (beforeOriginal : beforeTarget = CoherentNamed.add firstHead (CoherentNamed.neg lastHead))
    (firstCompared : NamedEquivalent firstHead.name firstTarget.name)
    (lastCompared : NamedEquivalent lastHead.name lastTarget.name) :
    (output : CoherentNamed) ×
    {_controller : NamedEquivalent sourceOutput.name output.name //
      output = CoherentNamed.add firstTarget (CoherentNamed.neg lastTarget)} :=
  let before : NamedEquivalent sourceOutput.name
      (CoherentNamed.add firstHead (CoherentNamed.neg lastHead)).name :=
    Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent sourceOutput.name target.name)
      whole beforeOriginal
  let target := CoherentNamed.add firstTarget (CoherentNamed.neg lastTarget)
  let compared := before.trans
    (Congruence.coherentAdd_respects firstHead firstTarget (CoherentNamed.neg lastHead)
      (CoherentNamed.neg lastTarget) firstCompared (coherentNeg_respects lastHead lastTarget lastCompared))
  ⟨target, ⟨compared, rfl⟩⟩

/-- Compare the saved whole star using both exact cached weighted tuples and their original source observations. -/
public def reference (vertex : Fin 6) :=
  referenceOfHeads (builderSources vertex).right.output (meanings.get vertex).2.2.1
    (meanings.get vertex).2.1.val.1.observation.summary.folds.1
    (meanings.get vertex).2.1.val.2.observation.summary.folds.1
    (weightedBanks.get vertex).1.output (weightedBanks.get vertex).2.output
    (meanings.get vertex).2.2.2.val (meanings.get vertex).2.2.2.property
    (firstCompared vertex) (lastCompared vertex)

/-- Retain all six same-source weighted reference comparisons once. -/
public def references := DependentVector.ofFn reference

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched
