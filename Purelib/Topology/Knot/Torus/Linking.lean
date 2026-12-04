module

public import Purelib.Topology.Knot.Closure.Linking.Certificate
public import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Torus.Components
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Extended
import Purelib.Topology.Knot.Torus.Basic
import Purelib.Tactic.Ring

/-!
# Torus-knot knothood biconditional and uniform pairwise linking interface

Re-exports the torus knothood biconditionals and uniform pairwise linking number
`(p / d) * (q / d) = (p * q) / d²` (`d = gcd(p, q)`) from `Torus.Components`, and
connects `Orbits.componentCount` to `PowerSingularity.componentCount`.
-/

namespace Purelib.Topology.Knot.Torus.Linking

open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.Topology.Knot.Closure
open Purelib.Topology.Knot.Closure.Labeling
open Purelib.Topology.Knot.Closure.Linking
open Purelib.Topology.Knot.Torus.Basic

public section

/-- If a torus closure is a single cycle then its computed gcd is one. -/
theorem gcdOne_of_closure_isKnot (singularity : PowerSingularity)
    (isKnot : singularity.closure.IsKnot) :
    (Extended.compute singularity.p singularity.q).gcd = 1 :=
  (PowerSingularity.closure_isKnot_iff_gcdOne singularity).mp isKnot

/-- A torus braid closure is a knot if and only if its computed Euclidean gcd is one. -/
theorem closure_isKnot_iff_gcdOne (singularity : PowerSingularity) :
    singularity.closure.IsKnot ↔ (Extended.compute singularity.p singularity.q).gcd = 1 :=
  PowerSingularity.closure_isKnot_iff_gcdOne singularity

/-- A torus braid closure is a knot if and only if its component count equals one. -/
theorem closure_isKnot_iff_componentCount_one (singularity : PowerSingularity) :
    singularity.closure.IsKnot ↔ singularity.componentCount = 1 :=
  PowerSingularity.closure_isKnot_iff_componentCount_eq_one singularity

/-- Canonical residue component labeling (`strand ↦ strand mod gcd(p, q)`) for any torus link `(p, q)`. -/
@[expose] def residueLabeling (singularity : PowerSingularity) :
    ComponentLabeling singularity.closure singularity.componentCount :=
  PowerSingularity.componentLabeling singularity

/-- Orbit component count of any torus closure `(p, q)` equals `gcd(p, q)`. -/
theorem orbits_componentCount_eq_gcd (singularity : PowerSingularity) :
    Orbits.componentCount singularity.closure = singularity.componentCount :=
  (Orbits.labeling_count_eq (residueLabeling singularity)).symm

/-- The exact signed crossing sum between any two distinct torus-link components is `2 * (p / d) * (q / d)`. -/
theorem torus_signedCrossingSum (singularity : PowerSingularity)
    (first second : Fin singularity.componentCount) (diff : first ≠ second) :
    Scan.signedCrossingSum singularity.braidWord (residueLabeling singularity).componentOfStrand first second =
      2 * (((singularity.p / singularity.componentCount) *
        (singularity.q / singularity.componentCount) : Nat) : Int) := by
  have h := PowerSingularity.signedCrossingSum_torus singularity first second diff
  rw [Int.natCast_mul]
  exact h

/-- Family-level uniform pairwise linking certificate for any torus link `(p, q)` with linking number `p*q/d^2`. -/
@[expose] def pairCertificate (singularity : PowerSingularity)
    (first second : Fin singularity.componentCount) (diff : first ≠ second) :
    Certificate.PairCertificate (residueLabeling singularity) first second where
  different := diff
  linking := (((singularity.p / singularity.componentCount) *
    (singularity.q / singularity.componentCount) : Nat) : Int)
  twice_linking := torus_signedCrossingSum singularity first second diff

/-- Pure arithmetic identity `(p / d) * (q / d) = (p * q) / (d * d)` for any torus singularity. -/
theorem torus_linking_div_eq (singularity : PowerSingularity) :
    (singularity.p / singularity.componentCount) *
        (singularity.q / singularity.componentCount) =
      (singularity.p * singularity.q) /
        (singularity.componentCount * singularity.componentCount) := by
  let d := singularity.componentCount
  have hdPos : 0 < d := singularity.componentCount_positive
  have hd2Pos : 0 < d * d := Nat.mul_pos hdPos hdPos
  have hpDiv : (singularity.p / d) * d = singularity.p :=
    Division.div_mul_cancel singularity.componentCount_dvd_p
  have hqDiv : (singularity.q / d) * d = singularity.q :=
    Division.div_mul_cancel singularity.componentCount_dvd_q
  have hProd : singularity.p * singularity.q =
      (d * d) * ((singularity.p / d) * (singularity.q / d)) := by
    calc
      singularity.p * singularity.q
          = ((singularity.p / d) * d) * ((singularity.q / d) * d) := by rw [hpDiv, hqDiv]
      _ = (d * d) * ((singularity.p / d) * (singularity.q / d)) := by ring1
  rw [hProd, Division.mul_div_cancel_left _ hd2Pos]

/-- The uniform torus linking number equals `(p * q) / d^2`. -/
theorem pairCertificate_linking_eq_div (singularity : PowerSingularity)
    (first second : Fin singularity.componentCount) (diff : first ≠ second) :
    (pairCertificate singularity first second diff).linking =
      (((singularity.p * singularity.q) / (singularity.componentCount * singularity.componentCount) : Nat) : Int) :=
  congrArg (fun v : Nat => (v : Int)) (torus_linking_div_eq singularity)

end

end Purelib.Topology.Knot.Torus.Linking
