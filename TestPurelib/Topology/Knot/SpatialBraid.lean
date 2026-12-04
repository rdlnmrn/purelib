module

import Purelib.Topology.Knot.Braid.Artin
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Spatial.BraidClosure
import Purelib.Topology.Knot.Spatial.Moves
import Purelib.Topology.Knot.Spatial.Polygon
import Purelib.Topology.Knot.Torus.Basic
import Purelib.Topology.Knot.Torus.Linking

/-!
# Regression checks for spatial polygonal braid closures and moves

Exercises rational polygonal spatial link embeddings, certified torus link
embeddings, exterior vertex preservation under equal-length Artin rewrites,
and Markov-to-spatial equivalence transport.
-/

namespace TestPurelib.Topology.Knot.SpatialBraid

open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Spatial.BraidClosure
open Purelib.Topology.Knot.Spatial.Moves
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Torus.Basic
open Purelib.Topology.Knot.Torus.Linking

private def trefoilSingularity : PowerSingularity := ⟨2, 3, by decide, by decide⟩
private def torus35Singularity : PowerSingularity := ⟨3, 5, by decide, by decide⟩
private def torus46Singularity : PowerSingularity := ⟨4, 6, by decide, by decide⟩

/-- The canonical rational polygonal `(2, 3)` trefoil is embedded in `ℚ³`. -/
private theorem trefoil_spatial_embedded : (torusSpatialLink trefoilSingularity).Embedded :=
  ⟨torusSpatialCertificate trefoilSingularity⟩

/-- The canonical rational polygonal `(2, 3)` trefoil has one polygonal component. -/
private theorem trefoil_spatial_componentCount :
    (torusSpatialLink trefoilSingularity).componentCount = 1 := by
  rw [torusSpatialLink_componentCount]
  decide

/-- The canonical rational polygonal `(3, 5)` torus knot is a single embedded component. -/
private theorem torus35_spatial_singleComponent :
    (torusSpatialLink torus35Singularity).componentCount = 1 :=
  (torusSpatialLink_singleComponent_iff torus35Singularity).mpr
    ((closure_isKnot_iff_gcdOne torus35Singularity).mpr (by decide))

/-- The canonical rational polygonal `(4, 6)` torus link has two embedded polygonal components. -/
private theorem torus46_spatial_componentCount :
    (torusSpatialLink torus46Singularity).componentCount = 2 := by
  rw [torusSpatialLink_componentCount]
  decide

/-- Stabilizing the trefoil lifts to a certified spatial ambient equivalence preserving `componentCount = 1`. -/
private theorem trefoil_stabilize_spatial_transport :
    let stabilized := stabilize trefoilSingularity.closure (by decide) .positive
    SpatialEquivalent (torusSpatialLink trefoilSingularity) (spatialClosure stabilized) ∧
      (spatialClosure stabilized).componentCount = 1 := by
  have hMove : Markov.Equivalent trefoilSingularity.closure
      (stabilize trefoilSingularity.closure (by decide) .positive) :=
    Markov.Equivalent.step (Markov.Move.stabilize trefoilSingularity.closure (by decide) .positive)
  have hTrans := torus_spatial_transport trefoilSingularity
    (stabilize trefoilSingularity.closure (by decide) .positive) hMove
  exact ⟨hTrans.1, hTrans.2.trans (by decide)⟩

/-- Positive Artin braid relation on 3 strands lifts to a spatial ambient equivalence. -/
private theorem braid3_artin_spatial_equiv :
    let g0 : Generator 3 := Generator.lower 0 .positive
    let g1 : Generator 3 := Generator.upper 0 .positive
    SpatialEquivalent (spatialClosure ⟨3, [g0, g1, g0]⟩) (spatialClosure ⟨3, [g1, g0, g1]⟩) := by
  have hStep : Artin.Equivalent
      ([Generator.lower 0 .positive, Generator.upper 0 .positive, Generator.lower 0 .positive] : Word 3)
      ([Generator.upper 0 .positive, Generator.lower 0 .positive, Generator.upper 0 .positive] : Word 3) :=
    Artin.Equivalent.step (Artin.Rewrite.artin [] [] 0 .positive)
  exact spatialEquivalent_of_artin hStep

private def braidArtinLeft : Word 3 :=
  [Generator.lower 0 .positive, Generator.upper 0 .positive, Generator.lower 0 .positive]

private def braidArtinRight : Word 3 :=
  [Generator.upper 0 .positive, Generator.lower 0 .positive, Generator.upper 0 .positive]

/-- Equal-length Artin braid rewrites preserve exterior vertices identically outside the rewritten slab. -/
private theorem braid3_artin_exterior_vertex_preserved (s : Fin 3) :
    strandVertex ⟨3, [] ++ braidArtinLeft ++ []⟩ s 0 =
      strandVertex ⟨3, [] ++ braidArtinRight ++ []⟩ s 0 :=
  strandVertex_eq_outside_local_rewrite [] braidArtinLeft braidArtinRight [] rfl
    (Word.artin_permutationSame 0 .positive) s 0 (Or.inl (by decide))

end TestPurelib.Topology.Knot.SpatialBraid
