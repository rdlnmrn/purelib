module

import Purelib.Data.Nat.GCD.Extended
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Closure.Basic
import Purelib.Topology.Knot.Closure.Orbits
import Purelib.Topology.Knot.Torus.Basic
import Purelib.Topology.Knot.Torus.Family
import Purelib.Topology.Knot.Torus.Linking

/-!
# Regression checks for orbit counts, Markov equivalence, and torus families

Exercises canonical orbit component counts, Markov-move invariance, the
converse torus-knot theorem, uniform pairwise torus linking numbers, and
family-level torus semigroup/Alexander/genus certificates.
-/

namespace TestPurelib.Topology.Knot.TorusFamily

open Purelib.Data.Nat.GCD
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Closure
open Purelib.Topology.Knot.Torus.Basic
open Purelib.Topology.Knot.Torus.Family
open Purelib.Topology.Knot.Torus.Linking

private def trefoilSingularity : PowerSingularity := ⟨2, 3, by decide, by decide⟩
private def torus57Singularity : PowerSingularity := ⟨5, 7, by decide, by decide⟩
private def torus46Singularity : PowerSingularity := ⟨4, 6, by decide, by decide⟩
private def torus69Singularity : PowerSingularity := ⟨6, 9, by decide, by decide⟩

/-- The `(5, 7)` torus knot receives its complete invariant package directly from the family theorem. -/
private def torus57Cert :=
  torusKnotInvariantCertificateOfGcdOne torus57Singularity (by decide)

/-- The `(5, 7)` torus knot has genus `12` (`(5 - 1)(7 - 1) / 2`). -/
private theorem torus57_genus : torus57Cert.surface.genus = 12 := by
  rw [torus57Cert.surface.genus_eq]
  decide

/-- The `(5, 7)` torus closure is a single-component knot. -/
private theorem torus57_isKnot : torus57Singularity.closure.IsKnot := torus57Cert.isKnot

/-- The `(4, 6)` torus link has two components and is therefore not a knot. -/
private theorem torus46_not_isKnot : ¬ torus46Singularity.closure.IsKnot := by
  intro hKnot
  have hGcd := (closure_isKnot_iff_gcdOne torus46Singularity).mp hKnot
  exact (by decide : (Extended.compute 4 6).gcd ≠ 1) hGcd

/-- Orbit decomposition recovers `gcd(4, 6) = 2` components for the `(4, 6)` torus link. -/
private theorem torus46_componentCount :
    Orbits.componentCount torus46Singularity.closure = 2 := by
  rw [orbits_componentCount_eq_gcd]
  decide

/-- Every pair of distinct components in the `(4, 6)` torus link has linking number `6`. -/
private theorem torus46_linking :
    (pairCertificate torus46Singularity ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).linking = 6 := by
  rw [pairCertificate_linking_eq_div]
  decide

/-- Every pair of distinct components in the `(6, 9)` three-component torus link has linking number `6`. -/
private theorem torus69_linking :
    (pairCertificate torus69Singularity ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)).linking = 6 := by
  rw [pairCertificate_linking_eq_div]
  decide

/-- Stabilizing the trefoil braid closure preserves its single-component knothood via Markov equivalence. -/
private theorem trefoil_stabilize_isKnot :
    (stabilize trefoilSingularity.closure (by decide) .positive).IsKnot := by
  have hEq : Equivalent trefoilSingularity.closure
      (stabilize trefoilSingularity.closure (by decide) .positive) :=
    Equivalent.step (Move.stabilize trefoilSingularity.closure (by decide) .positive)
  have hKnot : trefoilSingularity.closure.IsKnot :=
    (closure_isKnot_iff_gcdOne trefoilSingularity).mpr (by decide)
  exact hEq.isKnot_iff.mp hKnot

/-- Mirroring the `(5, 7)` torus knot preserves its single-component knothood. -/
private theorem torus57_mirror_isKnot :
    (mirror torus57Singularity.closure).IsKnot :=
  (isKnot_mirror_iff torus57Singularity.closure).mpr torus57_isKnot

end TestPurelib.Topology.Knot.TorusFamily
