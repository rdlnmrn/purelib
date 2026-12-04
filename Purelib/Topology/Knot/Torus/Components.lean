module
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Data.Nat.Remainder.Arithmetic
import Purelib.Data.Int.Division
import Purelib.Topology.Knot.Torus.Knot
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Nat.GCD.Coprime
import Purelib.Data.Nat.GCD.Extended
import Purelib.Topology.Knot.Braid.PositiveBand.Cycle
import Purelib.Topology.Knot.Braid.PositiveBand.Permutation
import Purelib.Topology.Knot.Braid.Generator.NaturalAction
import Purelib.Data.Nat.Permutation.Adjacent

public import Purelib.Data.Nat.GCD.Scalar
import Purelib.Topology.Knot.Braid.PositiveBand.Basic
import Purelib.Topology.Knot.Braid.Word.Power
public import Purelib.Topology.Knot.Closure.Components
public import Purelib.Topology.Knot.Closure.Labeling
public import Purelib.Topology.Knot.Closure.Linking.Certificate
public import Purelib.Topology.Knot.Closure.Linking.Scan
public import Purelib.Topology.Knot.Torus.Basic
import Purelib.Topology.Knot.Closure.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Fin.Bijection.Basic

open Purelib.Data.Nat.GCD

open Purelib.Topology.Knot

open Purelib.Topology.Knot.Closure

open Purelib.Topology.Knot.Braid.PositiveBand

open Purelib.Topology.Knot.Closure.Components

open Purelib.Topology.Knot.Torus

open Purelib.Data

open Purelib.Data.Nat.Permutation

section
public section

/-!
# Finite closure-component certificates

A finite permutation decomposes into finite cycles.  For the torus family all
cycles have the same displayed length, so an exact component result is most
economically represented by a uniform-cycle certificate: component count
times orbit length is the strand count, every strand returns at that orbit
length, and no positive shorter return is possible.

For `(σ₁…σₚ₋₁)^q`, the component count is the output of the
project's structurally recursive certified Euclidean algorithm.  The proof
uses its divisibility data and quotient Bézout certificate; it does not use
upstream `Nat.gcd`.
-/

namespace Purelib.Topology.Knot.Torus.Basic.PowerSingularity

open Purelib.Topology.Knot.Braid

/-- Executable torus-link component count. -/
@[expose] def componentCount (singularity : Torus.Basic.PowerSingularity) : Nat :=
  Scalar.gcd singularity.p singularity.q

/-- Common length of every strand orbit in the torus closure. -/
@[expose] def componentOrbitLength (singularity : Torus.Basic.PowerSingularity) : Nat :=
  singularity.p / singularity.componentCount

/-- The torus component count is positive for retained positive exponents. -/
theorem componentCount_positive (singularity : Torus.Basic.PowerSingularity) :
    0 < singularity.componentCount :=
  Scalar.gcd_positive_right
    singularity.p singularity.qPositive

/-- The computed component count divides the strand exponent. -/
theorem componentCount_dvd_p (singularity : Torus.Basic.PowerSingularity) :
    singularity.componentCount ∣ singularity.p :=
  (Scalar.gcd_dvd singularity.p singularity.q).1

/-- The computed component count divides the band exponent. -/
theorem componentCount_dvd_q (singularity : Torus.Basic.PowerSingularity) :
    singularity.componentCount ∣ singularity.q :=
  (Scalar.gcd_dvd singularity.p singularity.q).2

open Purelib.Topology.Knot.Torus.Basic in
/-- The component count times the common orbit length equals the strand exponent. -/
theorem componentCount_mul_orbitLength (singularity : Torus.Basic.PowerSingularity) :
    singularity.componentCount * singularity.componentOrbitLength =
      singularity.p := by
  rw [PowerSingularity.componentOrbitLength, Nat.mul_comm]
  exact Nat.Division.div_mul_cancel singularity.componentCount_dvd_p

/-- A full component orbit performs a strand-count multiple of positive bands.

The multiple is the band exponent divided by the computed common divisor. -/
theorem totalBands_at_orbitLength (singularity : Torus.Basic.PowerSingularity) :
    singularity.q * singularity.componentOrbitLength =
      singularity.p * (singularity.q / singularity.componentCount) := by
  let divisor := singularity.componentCount
  have pFactor : singularity.p / divisor * divisor = singularity.p :=
    Nat.Division.div_mul_cancel singularity.componentCount_dvd_p
  have qFactor : singularity.q / divisor * divisor = singularity.q :=
    Nat.Division.div_mul_cancel singularity.componentCount_dvd_q
  change singularity.q * (singularity.p / divisor) =
    singularity.p * (singularity.q / divisor)
  calc
    singularity.q * (singularity.p / divisor) =
        (singularity.q / divisor * divisor) *
          (singularity.p / divisor) := by rw [qFactor]
    _ = (singularity.p / divisor * divisor) *
          (singularity.q / divisor) := by ring1
    _ = singularity.p * (singularity.q / divisor) := by rw [pFactor]

/-- Every strand returns after the computed component orbit length. -/
theorem closure_return_at_componentOrbitLength
    (singularity : Torus.Basic.PowerSingularity) (index : Fin singularity.p) :
    Data.Fin.Bijection.iterateForward
      singularity.closure.permutation singularity.componentOrbitLength index =
        index := by
  change Data.Fin.Bijection.iterateForward
    (Word.repeatWord (PositiveBand.Basic.positiveBand singularity.p) singularity.q).permutation
    singularity.componentOrbitLength index = index
  rw [Word.repeatWord_iterate, singularity.totalBands_at_orbitLength]
  exact Cycle.positiveBand_return_at_multiple singularity.pPositive
    (singularity.q / singularity.componentCount) index

/-- Cancel the positive computed common divisor from a torus return divisibility equation.

Divisibility of q times steps by p implies divisibility of steps times reduced q by reduced p. -/
theorem reducedDivides_of_fullDivides (singularity : Torus.Basic.PowerSingularity)
    {steps : Nat} (fullDivides : singularity.p ∣ singularity.q * steps) :
    singularity.componentOrbitLength ∣
      steps * (singularity.q / singularity.componentCount) := by
  let divisor := singularity.componentCount
  let reducedP := singularity.p / divisor
  let reducedQ := singularity.q / divisor
  have pFactor : reducedP * divisor = singularity.p :=
    Nat.Division.div_mul_cancel singularity.componentCount_dvd_p
  have qFactor : reducedQ * divisor = singularity.q :=
    Nat.Division.div_mul_cancel singularity.componentCount_dvd_q
  obtain ⟨factor, factorization⟩ := fullDivides
  refine ⟨factor, ?_⟩
  change steps * reducedQ = reducedP * factor
  have scaled : (steps * reducedQ) * divisor = (reducedP * factor) * divisor := by
    calc
      (steps * reducedQ) * divisor =
          (reducedQ * divisor) * steps := by ring1
      _ = singularity.q * steps := by rw [qFactor]
      _ = singularity.p * factor := factorization
      _ = (reducedP * divisor) * factor := by rw [pFactor]
      _ = (reducedP * factor) * divisor := by ring1
  have divided := congrArg (fun value => value / divisor) scaled
  rw [Nat.mul_comm (steps * reducedQ) divisor, Nat.mul_comm (reducedP * factor) divisor,
    Nat.Division.mul_div_cancel_left _ singularity.componentCount_positive,
    Nat.Division.mul_div_cancel_left _ singularity.componentCount_positive] at divided
  exact divided

open Purelib.Topology.Knot.Torus.Basic in
/-- No strand returns before the positive computed component orbit length.

The step count is required to be positive and strictly below that length. -/
theorem closure_no_early_return_before_componentOrbitLength
    (singularity : Torus.Basic.PowerSingularity) (index : Fin singularity.p)
    (steps : Nat) (stepsPositive : 0 < steps)
    (stepsSmall : steps < singularity.componentOrbitLength) :
    Data.Fin.Bijection.iterateForward
      singularity.closure.permutation steps index ≠ index := by
  intro returned
  have fullDivides := PowerSingularity.return_dvd_p
    singularity steps index returned
  have reducedDivides := singularity.reducedDivides_of_fullDivides fullDivides
  let coprime := Coprime.quotientCoprimeCertificate
    singularity.p singularity.qPositive
  have dividesSteps : singularity.componentOrbitLength ∣ steps := by
    rw [PowerSingularity.componentOrbitLength, PowerSingularity.componentCount, Scalar.gcd_eq_compute]
    exact coprime.dvd_of_dvd_mul_right (by
      simpa only [-eq_self, -iff_self, PowerSingularity.componentOrbitLength, PowerSingularity.componentCount,
        Scalar.gcd_eq_compute]
        using reducedDivides)
  obtain ⟨factor, factorization⟩ := dividesSteps
  have factorPositive : 0 < factor := by
    by_cases zero : factor = 0
    · subst factor
      simp only [-eq_self, -iff_self, Nat.mul_zero] at factorization
      exact (Nat.ne_of_gt stepsPositive factorization).elim
    · exact Nat.pos_of_ne_zero zero
  have orbitLengthAtMostSteps : singularity.componentOrbitLength ≤ steps := by
    calc
      singularity.componentOrbitLength ≤
          singularity.componentOrbitLength * factor :=
        Nat.le_mul_of_pos_right singularity.componentOrbitLength factorPositive
      _ = steps := factorization.symm
  exact Nat.not_lt_of_ge orbitLengthAtMostSteps stepsSmall

/-- Construct exact uniform-component evidence for the finite torus closure.

The component count is the computed gcd, the common orbit length is p divided by that gcd, and the certificate retains
both return and no-early-return proofs. -/
@[expose] def componentCertificate (singularity : Torus.Basic.PowerSingularity) :
    Closure.Components.UniformComponentCertificate
      singularity.closure where
  componentCount := singularity.componentCount
  orbitLength := singularity.componentOrbitLength
  count_mul_orbitLength := singularity.componentCount_mul_orbitLength
  return_at_orbitLength :=
    singularity.closure_return_at_componentOrbitLength
  no_early_return :=
    singularity.closure_no_early_return_before_componentOrbitLength

/-- The certificate component count equals the gcd returned by the retained Euclidean computation. -/
@[simp] theorem componentCertificate_count (singularity : Torus.Basic.PowerSingularity) :
    singularity.componentCertificate.componentCount =
      (Extended.compute singularity.p singularity.q).gcd :=
  Scalar.gcd_eq_compute singularity.p singularity.q

/-- The certificate orbit length is p divided by the gcd returned by Euclidean computation. -/
@[simp] theorem componentCertificate_orbitLength
    (singularity : Torus.Basic.PowerSingularity) :
    singularity.componentCertificate.orbitLength =
      singularity.p /
        (Extended.compute singularity.p singularity.q).gcd := by
  change singularity.p / Scalar.gcd singularity.p singularity.q = _
  rw [Scalar.gcd_eq_compute]

/-! ## Converse torus-knot theorem -/

/-- If a torus closure is a single-component knot, its component count is one. -/
theorem componentCount_eq_one_of_closure_isKnot
    (singularity : Torus.Basic.PowerSingularity)
    (isKnot : singularity.closure.IsKnot) :
    singularity.componentCount = 1 := by
  by_cases hOne : singularity.componentCount = 1
  · exact hOne
  · exfalso
    have hPos : 0 < singularity.componentCount := singularity.componentCount_positive
    have hGeTwo : 2 ≤ singularity.componentCount := by omega
    have hProd : singularity.componentCount * singularity.componentOrbitLength = singularity.p :=
      singularity.componentCount_mul_orbitLength
    have hOrbitPos : 0 < singularity.componentOrbitLength := by
      by_cases h0 : singularity.componentOrbitLength = 0
      · rw [h0, Nat.mul_zero] at hProd
        have := singularity.pPositive
        omega
      · omega
    have hOrbitLt : singularity.componentOrbitLength < singularity.p := by
      have hMul : 2 * singularity.componentOrbitLength ≤
          singularity.componentCount * singularity.componentOrbitLength :=
        Nat.mul_le_mul_right singularity.componentOrbitLength hGeTwo
      omega
    exact isKnot.no_early_return ⟨0, singularity.pPositive⟩ singularity.componentOrbitLength
      hOrbitPos hOrbitLt (singularity.closure_return_at_componentOrbitLength ⟨0, singularity.pPositive⟩)

/-- Exact characterization: a torus closure is a knot if and only if its component count is one. -/
theorem closure_isKnot_iff_componentCount_eq_one
    (singularity : Torus.Basic.PowerSingularity) :
    singularity.closure.IsKnot ↔ singularity.componentCount = 1 := by
  constructor
  · exact componentCount_eq_one_of_closure_isKnot singularity
  · intro hCount
    have hGcdOne : (Extended.compute singularity.p singularity.q).gcd = 1 := by
      rw [← Scalar.gcd_eq_compute]
      exact hCount
    exact Torus.PowerSingularity.closure_isKnot_of_gcdOne singularity hGcdOne

/-- Exact characterization: a torus closure is a knot if and only if the Euclidean gcd of `(p, q)` is one. -/
theorem closure_isKnot_iff_gcdOne
    (singularity : Torus.Basic.PowerSingularity) :
    singularity.closure.IsKnot ↔ (Extended.compute singularity.p singularity.q).gcd = 1 := by
  constructor
  · intro hKnot
    rw [← Scalar.gcd_eq_compute]
    exact componentCount_eq_one_of_closure_isKnot singularity hKnot
  · exact Torus.PowerSingularity.closure_isKnot_of_gcdOne singularity

/-! ## Canonical component labeling and general pairwise linking formula -/

private theorem iterateForward_torus_balance
    (singularity : Torus.Basic.PowerSingularity) (steps : Nat) (index : Fin singularity.p) :
    ∃ wraps : Nat,
      (Data.Fin.Bijection.iterateForward singularity.closure.permutation steps index).val +
        singularity.q * steps = index.val + wraps * singularity.p := by
  change ∃ wraps : Nat,
      (Data.Fin.Bijection.iterateForward
          (Word.repeatWord (PositiveBand.Basic.positiveBand singularity.p) singularity.q).permutation
          steps index).val + singularity.q * steps = index.val + wraps * singularity.p
  rw [Word.repeatWord_iterate]
  exact Cycle.positiveBand_iterate_balance singularity.pPositive (singularity.q * steps) index

/-- Canonical residue component labeling for any torus link `(p, q)`.

Two strands receive the same label modulo `d = gcd(p, q)` if and only if they lie in the same orbit of the closure
permutation. -/
@[expose] def componentLabeling (singularity : Torus.Basic.PowerSingularity) :
    Closure.Labeling.ComponentLabeling singularity.closure singularity.componentCount where
  componentOfStrand strand := ⟨strand.val % singularity.componentCount,
    Nat.mod_lt strand.val singularity.componentCount_positive⟩
  preserved strand := by
    apply Fin.ext
    change (singularity.closure.permutation.forward strand).val % singularity.componentCount =
      strand.val % singularity.componentCount
    have hStep := iterateForward_torus_balance singularity 1 strand
    rcases hStep with ⟨wraps, hBal⟩
    change (singularity.closure.permutation.forward strand).val + singularity.q * 1 =
      strand.val + wraps * singularity.p at hBal
    rw [Nat.mul_one] at hBal
    rcases singularity.componentCount_dvd_p with ⟨kp, hkp⟩
    rcases singularity.componentCount_dvd_q with ⟨kq, hkq⟩
    have hLhsMod : ((singularity.closure.permutation.forward strand).val + singularity.q) %
        singularity.componentCount =
        (singularity.closure.permutation.forward strand).val % singularity.componentCount := by
      rw [hkq, Nat.add_comm, Nat.Remainder.mul_add_mod]
    have hRhsMod : (strand.val + wraps * singularity.p) % singularity.componentCount =
        strand.val % singularity.componentCount := by
      rw [hkp, show wraps * (singularity.componentCount * kp) =
        singularity.componentCount * (wraps * kp) by ring1, Nat.add_comm, Nat.Remainder.mul_add_mod]
    rw [← hLhsMod, hBal, hRhsMod]
  represented component := by
    rcases singularity.componentCount_dvd_p with ⟨kp, hkp⟩
    have hkpPos : 0 < kp := by
      by_cases h0 : kp = 0
      · rw [h0, Nat.mul_zero] at hkp
        have := singularity.pPositive
        omega
      · omega
    have hdLeP : singularity.componentCount ≤ singularity.p := by
      rw [hkp]
      exact Nat.le_mul_of_pos_right singularity.componentCount hkpPos
    refine ⟨⟨component.val, Nat.lt_of_lt_of_le component.isLt hdLeP⟩, ?_⟩
    apply Fin.ext
    exact Nat.Remainder.mod_eq_of_lt component.isLt
  separated first second hSame := by
    let d := singularity.componentCount
    let p' := singularity.p / d
    let q' := singularity.q / d
    have hdPos : 0 < d := singularity.componentCount_positive
    have hpFactor : p' * d = singularity.p :=
      Nat.Division.div_mul_cancel singularity.componentCount_dvd_p
    have hqFactor : q' * d = singularity.q :=
      Nat.Division.div_mul_cancel singularity.componentCount_dvd_q
    have hp'Pos : 0 < p' := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0, Nat.zero_mul] at hpFactor
      have := singularity.pPositive
      omega
    have hModEq : first.val % d = second.val % d := congrArg Fin.val hSame
    have hCoprime := Coprime.quotientCoprimeCertificate singularity.p singularity.qPositive
    have hId : hCoprime.left * (p' : Int) + hCoprime.right * (q' : Int) = 1 := by
      have hid := hCoprime.identity
      simpa only [d, p', q', componentCount, Scalar.gcd_eq_compute] using hid
    let diffInt : Int := ((first.val / d : Nat) : Int) - ((second.val / d : Nat) : Int)
    let k : Nat := Purelib.Data.Int.Division.remNat (diffInt * hCoprime.right) p'
    have hkLtP' : k < p' := Purelib.Data.Int.Division.remNat_lt (diffInt * hCoprime.right) hp'Pos
    have hkLtP : k < singularity.p := by
      have hp'LeP : p' ≤ singularity.p := by
        rw [← hpFactor]
        exact Nat.le_mul_of_pos_right p' hdPos
      omega
    refine ⟨⟨k, hkLtP⟩, ?_⟩
    have hBal := iterateForward_torus_balance singularity k first
    rcases hBal with ⟨wraps, hBalEq⟩
    apply Fin.ext
    let out := Data.Fin.Bijection.iterateForward singularity.closure.permutation k first
    change out.val = second.val
    have hDivModFirst : first.val = (first.val / d) * d + first.val % d := by
      have h := Nat.Division.mod_add_div first.val d
      calc
        first.val = first.val % d + d * (first.val / d) := h.symm
        _ = (first.val / d) * d + first.val % d := by ring1
    have hDivModSecond : second.val = (second.val / d) * d + second.val % d := by
      have h := Nat.Division.mod_add_div second.val d
      calc
        second.val = second.val % d + d * (second.val / d) := h.symm
        _ = (second.val / d) * d + second.val % d := by ring1
    have hFirstSubSecond : (first.val : Int) - (second.val : Int) = diffInt * (d : Int) := by
      have hf : (first.val : Int) = ((first.val / d : Nat) : Int) * (d : Int) + (first.val % d : Nat) := by
        have h := congrArg (fun x : Nat => (x : Int)) hDivModFirst
        simpa only [Int.natCast_add, Int.natCast_mul] using h
      have hs : (second.val : Int) = ((second.val / d : Nat) : Int) * (d : Int) + (second.val % d : Nat) := by
        have h := congrArg (fun x : Nat => (x : Int)) hDivModSecond
        simpa only [Int.natCast_add, Int.natCast_mul] using h
      rw [hf, hs, hModEq]
      dsimp only [diffInt]
      ring1
    have hDivModK : (p' : Int) * ((diffInt * hCoprime.right) / (p' : Int)) + (k : Int) =
        diffInt * hCoprime.right :=
      Purelib.Data.Int.Division.ediv_add_remNat (diffInt * hCoprime.right) hp'Pos
    have hCong : (q' : Int) * (k : Int) - diffInt =
        -(diffInt * hCoprime.left + ((diffInt * hCoprime.right) / (p' : Int)) * (q' : Int)) * (p' : Int) := by
      calc
        (q' : Int) * (k : Int) - diffInt =
            (q' : Int) * (diffInt * hCoprime.right - (p' : Int) * ((diffInt * hCoprime.right) / (p' : Int))) -
              diffInt * (hCoprime.left * (p' : Int) + hCoprime.right * (q' : Int)) := by
          have hkSub : (k : Int) =
              diffInt * hCoprime.right - (p' : Int) * ((diffInt * hCoprime.right) / (p' : Int)) := by
            omega
          rw [← hkSub, hId]
          ring1
        _ = -(diffInt * hCoprime.left + ((diffInt * hCoprime.right) / (p' : Int)) * (q' : Int)) * (p' : Int) := by
          ring1
    have hOutSub : (out.val : Int) - (second.val : Int) =
        ((wraps : Int) + (diffInt * hCoprime.left + ((diffInt * hCoprime.right) / (p' : Int)) * (q' : Int))) *
          (singularity.p : Int) := by
      have hBalInt : (out.val : Int) + (singularity.q : Int) * (k : Int) =
          (first.val : Int) + (wraps : Int) * (singularity.p : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hBalEq
        simpa only [Int.natCast_add, Int.natCast_mul] using h
      have hpInt : (singularity.p : Int) = (p' : Int) * (d : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hpFactor
        simpa only [Int.natCast_mul] using h.symm
      have hqInt : (singularity.q : Int) = (q' : Int) * (d : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hqFactor
        simpa only [Int.natCast_mul] using h.symm
      calc
        (out.val : Int) - (second.val : Int) =
            ((first.val : Int) - (second.val : Int)) - (singularity.q : Int) * (k : Int) +
              (wraps : Int) * (singularity.p : Int) := by omega
        _ = -((q' : Int) * (k : Int) - diffInt) * (d : Int) + (wraps : Int) * (singularity.p : Int) := by
          rw [hFirstSubSecond, hqInt]; ring1
        _ = (diffInt * hCoprime.left + ((diffInt * hCoprime.right) / (p' : Int)) * (q' : Int)) *
              ((p' : Int) * (d : Int)) + (wraps : Int) * (singularity.p : Int) := by
          rw [hCong]; ring1
        _ = ((wraps : Int) + (diffInt * hCoprime.left + ((diffInt * hCoprime.right) / (p' : Int)) * (q' : Int))) *
              (singularity.p : Int) := by
          rw [← hpInt]; ring1
    let mult : Int := (wraps : Int) +
      (diffInt * hCoprime.left + ((diffInt * hCoprime.right) / (p' : Int)) * (q' : Int))
    have hOutLtNat : out.val < singularity.p := out.isLt
    have hSecLtNat : second.val < singularity.p := second.isLt
    have hOutLt : (out.val : Int) < (singularity.p : Int) := by omega
    have hSecLt : (second.val : Int) < (singularity.p : Int) := by omega
    have hOutSubMult : (out.val : Int) - (second.val : Int) = mult * (singularity.p : Int) := hOutSub
    have hMulLeNat : ∀ {a b : Int} (c : Nat), a ≤ b → a * (c : Int) ≤ b * (c : Int) := by
      intro a b c hab
      induction c with
      | zero =>
          change a * 0 ≤ b * 0
          omega
      | succ k ih =>
          have hStepA : a * ((k + 1 : Nat) : Int) = a * (k : Int) + a := by
            have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [hc]; ring1
          have hStepB : b * ((k + 1 : Nat) : Int) = b * (k : Int) + b := by
            have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [hc]; ring1
          rw [hStepA, hStepB]
          omega
    have hMultZero : mult = 0 := by
      by_cases hm0 : mult = 0
      · exact hm0
      · by_cases hpos : 1 ≤ mult
        · have : (singularity.p : Int) ≤ mult * (singularity.p : Int) := by
            have h := hMulLeNat singularity.p hpos
            have h1 : (1 : Int) * (singularity.p : Int) = (singularity.p : Int) := by ring1
            rw [h1] at h
            exact h
          omega
        · have hneg : mult ≤ -1 := by omega
          have : mult * (singularity.p : Int) ≤ -(singularity.p : Int) := by
            have h := hMulLeNat singularity.p hneg
            have h1 : (-1 : Int) * (singularity.p : Int) = -(singularity.p : Int) := by ring1
            rw [h1] at h
            exact h
          omega
    have hEqInt : (out.val : Int) - (second.val : Int) = 0 := by
      rw [hMultZero] at hOutSubMult
      calc
        (out.val : Int) - (second.val : Int) = 0 * (singularity.p : Int) := hOutSubMult
        _ = 0 := by ring1
    omega

private def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

private theorem sumInt_zero (f : Nat → Int) : sumInt 0 f = 0 := rfl

private theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

private theorem sumInt_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ j, j < n → f j = g j) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumInt_succ, sumInt_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumInt_add_range (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun j => f (a + j)) := by
  induction b with
  | zero =>
      rw [Nat.add_zero, sumInt_zero]
      ring1
  | succ k ih =>
      have hStep : a + (k + 1) = (a + k) + 1 := by omega
      rw [hStep, sumInt_succ, sumInt_succ, ih]
      ring1

private theorem sumInt_indicator_eq (n target : Nat) (ht : target < n) :
    sumInt n (fun j => if j = target then (1 : Int) else 0) = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
      rw [sumInt_succ]
      by_cases hkt : k = target
      · subst hkt
        have hZero : sumInt k (fun j => if j = k then (1 : Int) else 0) = 0 := by
          have hAllZero : ∀ m, (∀ j, j < m → j ≠ k) →
              sumInt m (fun j => if j = k then (1 : Int) else 0) = 0 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ r ihr =>
                rw [sumInt_succ, ihr (fun j hj => hm j (by omega)), ite_eq_right (hm r (by omega))]
                ring1
          exact hAllZero k (fun j hj => by omega)
        rw [hZero]
        change (0 : Int) + (if k = k then 1 else 0) = 1
        rw [ite_eq_left rfl]
        ring1
      · rw [ih (by omega), ite_eq_right hkt]
        ring1

private theorem sumInt_mod_block (d : Nat) (dPos : 0 < d) (r : Nat) (hr : r < d) (start : Nat) :
    sumInt d (fun j => if (start + j) % d = r then (1 : Int) else 0) = 1 := by
  let target : Nat := (d + r - start % d) % d
  have htLt : target < d := Nat.mod_lt _ dPos
  have hModTarget : ∀ j, j < d →
      (if (start + j) % d = r then (1 : Int) else 0) = (if j = target then 1 else 0) := by
    intro j hj
    have hsMod : start % d < d := Nat.mod_lt start dPos
    have hTargetVal : (start % d + target) % d = r := by
      by_cases hle : start % d ≤ r
      · have ht : target = r - start % d := by
          dsimp only [target]
          have h1 : d + r - start % d = d * 1 + (r - start % d) := by omega
          rw [h1, Nat.Remainder.mul_add_mod]
          exact Nat.Remainder.mod_eq_of_lt (by omega)
        rw [ht, show start % d + (r - start % d) = r by omega]
        exact Nat.Remainder.mod_eq_of_lt hr
      · have ht : target = d + r - start % d := by
          dsimp only [target]
          exact Nat.Remainder.mod_eq_of_lt (by omega)
        rw [ht, show start % d + (d + r - start % d) = d * 1 + r by omega, Nat.Remainder.mul_add_mod]
        exact Nat.Remainder.mod_eq_of_lt hr
    have hSumMod : (start + j) % d = (start % d + j) % d :=
      (Nat.Remainder.Arithmetic.add_mod_left start j d).symm
    by_cases hjt : j = target
    · subst hjt
      rw [ite_eq_left (hSumMod.trans hTargetVal), ite_eq_left rfl]
    · have hNe : (start + j) % d ≠ r := by
        intro hEq
        have h1 : (start % d + j) % d = r := hSumMod.symm.trans hEq
        have hSame : j = target := by
          by_cases hA : start % d + j < d
          · have hr1 : start % d + j = r := (Nat.Remainder.mod_eq_of_lt hA).symm.trans h1
            by_cases hB : start % d + target < d
            · have hr2 : start % d + target = r := (Nat.Remainder.mod_eq_of_lt hB).symm.trans hTargetVal
              omega
            · have hr2 : start % d + target - d = r := by
                have hSub := Nat.Remainder.mod_eq_sub_mod (by omega : d ≤ start % d + target)
                rw [Nat.Remainder.mod_eq_of_lt (by omega : start % d + target - d < d)] at hSub
                exact hSub.symm.trans hTargetVal
              omega
          · have hr1 : start % d + j - d = r := by
              have hSub := Nat.Remainder.mod_eq_sub_mod (by omega : d ≤ start % d + j)
              rw [Nat.Remainder.mod_eq_of_lt (by omega : start % d + j - d < d)] at hSub
              exact hSub.symm.trans h1
            by_cases hB : start % d + target < d
            · have hr2 : start % d + target = r := (Nat.Remainder.mod_eq_of_lt hB).symm.trans hTargetVal
              omega
            · have hr2 : start % d + target - d = r := by
                have hSub := Nat.Remainder.mod_eq_sub_mod (by omega : d ≤ start % d + target)
                rw [Nat.Remainder.mod_eq_of_lt (by omega : start % d + target - d < d)] at hSub
                exact hSub.symm.trans hTargetVal
              omega
        exact hjt hSame
      rw [ite_eq_right hNe, ite_eq_right hjt]
  rw [sumInt_congr hModTarget]
  exact sumInt_indicator_eq d target htLt

private theorem sumInt_mod_blocks (d : Nat) (dPos : 0 < d) (r : Nat) (hr : r < d)
    (blocks start : Nat) :
    sumInt (blocks * d) (fun j => if (start + j) % d = r then (1 : Int) else 0) = (blocks : Int) := by
  induction blocks generalizing start with
  | zero =>
      rw [Nat.zero_mul, sumInt_zero]
      rfl
  | succ k ih =>
      have hMul : (k + 1) * d = k * d + d := by ring1
      rw [hMul, sumInt_add_range, ih start]
      have hLast : sumInt d (fun j => if (start + (k * d + j)) % d = r then (1 : Int) else 0) = 1 := by
        have hEq : ∀ j, j < d →
            (if (start + (k * d + j)) % d = r then (1 : Int) else 0) =
              (if (start + k * d + j) % d = r then 1 else 0) := by
          intro j _
          rw [Nat.add_assoc]
        rw [sumInt_congr hEq]
        exact sumInt_mod_block d dPos r hr (start + k * d)
      rw [hLast]
      omega

private def advanceLabelsWord {strands : Nat} :
    Linking.Scan.PositionLabels strands → Word strands → Linking.Scan.PositionLabels strands
  | labels, [] => labels
  | labels, generator :: remaining =>
      advanceLabelsWord (Linking.Scan.advanceLabels labels generator) remaining

private theorem advanceLabelsWord_append {strands : Nat}
    (labels : Linking.Scan.PositionLabels strands) (first second : Word strands) :
    advanceLabelsWord labels (first ++ second) =
      advanceLabelsWord (advanceLabelsWord labels first) second := by
  induction first generalizing labels with
  | nil => rfl
  | cons g rest ih => exact ih (Linking.Scan.advanceLabels labels g)

private theorem signedCrossingSumFrom_append {strands componentCount : Nat}
    (comp : Fin strands → Fin componentCount) (c₁ c₂ : Fin componentCount)
    (labels : Linking.Scan.PositionLabels strands) (first second : Word strands) :
    Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels (first ++ second) =
      Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels first +
        Linking.Scan.signedCrossingSumFrom comp c₁ c₂ (advanceLabelsWord labels first) second := by
  induction first generalizing labels with
  | nil =>
      change Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels second =
        0 + Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels second
      ring1
  | cons g rest ih =>
      change Linking.Scan.crossingContribution comp c₁ c₂ labels g +
          Linking.Scan.signedCrossingSumFrom comp c₁ c₂ (Linking.Scan.advanceLabels labels g) (rest ++ second) =
        (Linking.Scan.crossingContribution comp c₁ c₂ labels g +
          Linking.Scan.signedCrossingSumFrom comp c₁ c₂ (Linking.Scan.advanceLabels labels g) rest) +
          Linking.Scan.signedCrossingSumFrom comp c₁ c₂
            (advanceLabelsWord (Linking.Scan.advanceLabels labels g) rest) second
      rw [ih (Linking.Scan.advanceLabels labels g)]
      ring1

private theorem positivePrefix_advance_and_sum {strands componentCount : Nat}
    (strandsPos : 0 < strands)
    (comp : Fin strands → Fin componentCount) (c₁ c₂ : Fin componentCount)
    (labels : Linking.Scan.PositionLabels strands) :
    ∀ (steps : Nat) (bound : steps ≤ strands - 1),
      (∀ pos : Fin strands,
        advanceLabelsWord labels (PositiveBand.Permutation.positivePrefix strands steps bound) pos =
          if hlt : pos.val < steps then
            labels ⟨pos.val + 1, by omega⟩
          else if pos.val = steps then
            labels ⟨0, strandsPos⟩
          else
            labels pos) ∧
      Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels
          (PositiveBand.Permutation.positivePrefix strands steps bound) =
        sumInt steps (fun j =>
          if hj : j + 1 < strands then
            if Linking.Scan.isSelectedPair c₁ c₂
                (comp (labels ⟨0, strandsPos⟩)) (comp (labels ⟨j + 1, hj⟩)) then 1 else 0
          else 0)
  | 0, _bound => by
      constructor
      · intro pos
        change labels pos = _
        rw [dite_eq_right (by omega)]
        by_cases h0 : pos.val = 0
        · rw [ite_eq_left h0]
          exact congrArg labels (Fin.ext h0)
        · rw [ite_eq_right h0]
      · rfl
  | steps + 1, bound => by
      have earlierBound : steps ≤ strands - 1 := by omega
      have ih := positivePrefix_advance_and_sum strandsPos comp c₁ c₂ labels steps earlierBound
      let g : Generator strands := Generator.positiveGenerator ⟨steps, by omega⟩
      have hSplit : PositiveBand.Permutation.positivePrefix strands (steps + 1) bound =
          PositiveBand.Permutation.positivePrefix strands steps earlierBound ++ [g] :=
        PositiveBand.Permutation.positivePrefix_succ strands steps bound
      have hgLeft : g.left = ⟨steps, by omega⟩ := by
        apply Fin.ext; rfl
      have hgRight : g.right = ⟨steps + 1, by omega⟩ := by
        apply Fin.ext; rfl
      constructor
      · intro pos
        rw [hSplit, advanceLabelsWord_append]
        change advanceLabelsWord labels (PositiveBand.Permutation.positivePrefix strands steps earlierBound)
            (g.permutation.forward pos) = _
        rw [ih.1 (g.permutation.forward pos)]
        have hSwap : (g.permutation.forward pos).val = Adjacent.adjacentNatSwap steps pos.val :=
          Generator.NaturalAction.generator_permutation_val g pos
        unfold Adjacent.adjacentNatSwap at hSwap
        by_cases hlt : pos.val < steps
        · have hNotEq : pos.val ≠ steps := by omega
          have hNotSucc : pos.val ≠ steps + 1 := by omega
          rw [ite_eq_right hNotEq, ite_eq_right hNotSucc] at hSwap
          have hFwd : g.permutation.forward pos = pos := Fin.ext hSwap
          rw [hFwd, dite_eq_left hlt, dite_eq_left (by omega : pos.val < steps + 1)]
        · by_cases heq : pos.val = steps
          · rw [ite_eq_left heq] at hSwap
            have hFwd : g.permutation.forward pos = ⟨steps + 1, by omega⟩ := Fin.ext hSwap
            rw [hFwd]
            dsimp only
            rw [dite_eq_right (by omega : ¬ steps + 1 < steps),
              ite_eq_right (by omega : steps + 1 ≠ steps),
              dite_eq_left (by omega : pos.val < steps + 1)]
            exact congrArg labels (Fin.ext (show steps + 1 = pos.val + 1 by omega))
          · by_cases hsucc : pos.val = steps + 1
            · rw [ite_eq_right heq, ite_eq_left hsucc] at hSwap
              have hFwd : g.permutation.forward pos = ⟨steps, by omega⟩ := Fin.ext hSwap
              rw [hFwd]
              dsimp only
              rw [dite_eq_right (Nat.lt_irrefl steps), ite_eq_left rfl,
                dite_eq_right (by omega : ¬ pos.val < steps + 1), ite_eq_left hsucc]
            · rw [ite_eq_right heq, ite_eq_right hsucc] at hSwap
              have hFwd : g.permutation.forward pos = pos := Fin.ext hSwap
              rw [hFwd, dite_eq_right (by omega), ite_eq_right heq, dite_eq_right (by omega : ¬ pos.val < steps + 1),
                ite_eq_right hsucc]
      · rw [hSplit, signedCrossingSumFrom_append, ih.2, sumInt_succ]
        apply congrArg (fun x => sumInt steps _ + x)
        change Linking.Scan.crossingContribution comp c₁ c₂
            (advanceLabelsWord labels (PositiveBand.Permutation.positivePrefix strands steps earlierBound)) g + 0 = _
        have hAddZero : ∀ x : Int, x + 0 = x := fun _ => by ring1
        rw [hAddZero]
        unfold Linking.Scan.crossingContribution
        rw [hgLeft, hgRight, ih.1 ⟨steps, by omega⟩, ih.1 ⟨steps + 1, by omega⟩]
        dsimp only
        rw [dite_eq_right (Nat.lt_irrefl steps), ite_eq_left rfl,
          dite_eq_right (by omega : ¬ steps + 1 < steps), ite_eq_right (by omega : steps + 1 ≠ steps),
          dite_eq_left (by omega : steps + 1 < strands)]
        rfl

private def shiftLabels (strands : Nat) (strandsPos : 0 < strands) (offset : Nat) :
    Linking.Scan.PositionLabels strands :=
  fun pos => ⟨(offset + pos.val) % strands, Nat.mod_lt _ strandsPos⟩

private theorem signedCrossingSumFrom_congr {strands componentCount : Nat}
    (comp : Fin strands → Fin componentCount) (c₁ c₂ : Fin componentCount)
    {labels₁ labels₂ : Linking.Scan.PositionLabels strands}
    (hEq : ∀ pos, labels₁ pos = labels₂ pos) (word : Word strands) :
    Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels₁ word =
      Linking.Scan.signedCrossingSumFrom comp c₁ c₂ labels₂ word := by
  induction word generalizing labels₁ labels₂ with
  | nil => rfl
  | cons g rest ih =>
      have hHead : Linking.Scan.crossingContribution comp c₁ c₂ labels₁ g =
          Linking.Scan.crossingContribution comp c₁ c₂ labels₂ g := by
        unfold Linking.Scan.crossingContribution
        rw [hEq g.left, hEq g.right]
      change Linking.Scan.crossingContribution comp c₁ c₂ labels₁ g +
          Linking.Scan.signedCrossingSumFrom comp c₁ c₂ (Linking.Scan.advanceLabels labels₁ g) rest =
        Linking.Scan.crossingContribution comp c₁ c₂ labels₂ g +
          Linking.Scan.signedCrossingSumFrom comp c₁ c₂ (Linking.Scan.advanceLabels labels₂ g) rest
      exact congrArg₂ (· + ·) hHead
        (ih (labels₁ := Linking.Scan.advanceLabels labels₁ g)
          (labels₂ := Linking.Scan.advanceLabels labels₂ g)
          (fun pos => hEq (g.permutation.forward pos)))

private theorem advanceLabelsWord_congr {strands : Nat}
    {labels₁ labels₂ : Linking.Scan.PositionLabels strands}
    (hEq : ∀ pos, labels₁ pos = labels₂ pos) (word : Word strands) (pos : Fin strands) :
    advanceLabelsWord labels₁ word pos = advanceLabelsWord labels₂ word pos := by
  induction word generalizing labels₁ labels₂ with
  | nil => exact hEq pos
  | cons g rest ih => exact ih (fun p => hEq (g.permutation.forward p))

private theorem positiveBand_advance_shiftLabels (strands : Nat) (strandsPos : 0 < strands)
    (offset : Nat) (pos : Fin strands) :
    advanceLabelsWord (shiftLabels strands strandsPos offset) (PositiveBand.Basic.positiveBand strands) pos =
      shiftLabels strands strandsPos (offset + 1) pos := by
  have h := (positivePrefix_advance_and_sum strandsPos (fun _ : Fin strands => (⟨0, by decide⟩ : Fin 1))
    ⟨0, by decide⟩ ⟨0, by decide⟩ (shiftLabels strands strandsPos offset) (strands - 1) (by omega)).1 pos
  rw [PositiveBand.Permutation.positiveBand_eq_prefix, h]
  unfold shiftLabels
  apply Fin.ext
  by_cases hlt : pos.val < strands - 1
  · rw [dite_eq_left hlt]
    change (offset + (pos.val + 1)) % strands = (offset + 1 + pos.val) % strands
    rw [show offset + (pos.val + 1) = offset + 1 + pos.val by omega]
  · have hEq : pos.val = strands - 1 := by omega
    rw [dite_eq_right hlt, ite_eq_left hEq]
    change (offset + 0) % strands = (offset + 1 + pos.val) % strands
    rw [hEq, Nat.add_zero, show offset + 1 + (strands - 1) = strands * 1 + offset by omega,
      Nat.Remainder.mul_add_mod]

private theorem repeatBand_advance_shiftLabels (strands : Nat) (strandsPos : 0 < strands) :
    ∀ (reps : Nat) (pos : Fin strands),
      advanceLabelsWord (shiftLabels strands strandsPos 0)
          (Word.repeatWord (PositiveBand.Basic.positiveBand strands) reps) pos =
        shiftLabels strands strandsPos reps pos
  | 0, _ => rfl
  | reps + 1, pos => by
      rw [Word.repeatWord_succ, advanceLabelsWord_append,
        advanceLabelsWord_congr (repeatBand_advance_shiftLabels strands strandsPos reps) _,
        positiveBand_advance_shiftLabels strands strandsPos reps pos]

private def torusResidueComp (singularity : Torus.Basic.PowerSingularity)
    (strand : Fin singularity.p) : Fin singularity.componentCount :=
  ⟨strand.val % singularity.componentCount,
    Nat.mod_lt strand.val singularity.componentCount_positive⟩

private theorem sumInt_band_torus
    (singularity : Torus.Basic.PowerSingularity)
    (first second : Fin singularity.componentCount) (different : first ≠ second)
    (offset : Nat) :
    Linking.Scan.signedCrossingSumFrom (torusResidueComp singularity) first second
        (shiftLabels singularity.p singularity.pPositive offset)
        (PositiveBand.Basic.positiveBand singularity.p) =
      if offset % singularity.componentCount = first.val ∨
          offset % singularity.componentCount = second.val
        then ((singularity.p / singularity.componentCount : Nat) : Int)
        else 0 := by
  let d := singularity.componentCount
  have hdPos : 0 < d := singularity.componentCount_positive
  have h := (positivePrefix_advance_and_sum singularity.pPositive
    (torusResidueComp singularity) first second
    (shiftLabels singularity.p singularity.pPositive offset) (singularity.p - 1) (by omega)).2
  rw [PositiveBand.Permutation.positiveBand_eq_prefix, h]
  have hModMod : ∀ m : Nat, (m % singularity.p) % d = m % d := by
    intro m
    rcases singularity.componentCount_dvd_p with ⟨kp, hkp⟩
    have hDiv := Nat.Division.mod_add_div m singularity.p
    have hEq : m = (m / singularity.p * kp) * d + m % singularity.p := by
      calc
        m = m % singularity.p + singularity.p * (m / singularity.p) := hDiv.symm
        _ = m % singularity.p + (d * kp) * (m / singularity.p) := by rw [hkp]
        _ = (m / singularity.p * kp) * d + m % singularity.p := by ring1
    conv_rhs => rw [hEq]
    rw [Nat.mul_comm (m / singularity.p * kp) d, Nat.Remainder.mul_add_mod]
  have hTerm : ∀ j, j < singularity.p - 1 →
      (if hj : j + 1 < singularity.p then
        if Linking.Scan.isSelectedPair first second
            (torusResidueComp singularity
              (shiftLabels singularity.p singularity.pPositive offset ⟨0, singularity.pPositive⟩))
            (torusResidueComp singularity
              (shiftLabels singularity.p singularity.pPositive offset ⟨j + 1, hj⟩))
          then (1 : Int) else 0
       else 0) =
      (if (offset % d = first.val ∧ (offset + (j + 1)) % d = second.val) ∨
          (offset % d = second.val ∧ (offset + (j + 1)) % d = first.val)
        then (1 : Int) else 0) := by
    intro j hj
    rw [dite_eq_left (by omega : j + 1 < singularity.p)]
    unfold Linking.Scan.isSelectedPair torusResidueComp shiftLabels
    dsimp only
    have hL : (offset + 0) % singularity.p % d = offset % d := by
      rw [Nat.add_zero]; exact hModMod offset
    have hR : (offset + (j + 1)) % singularity.p % d = (offset + (j + 1)) % d :=
      hModMod (offset + (j + 1))
    have hCond :
        ((⟨(offset + 0) % singularity.p % d, Nat.mod_lt _ hdPos⟩ : Fin d) = first ∧
          (⟨(offset + (j + 1)) % singularity.p % d, Nat.mod_lt _ hdPos⟩ : Fin d) = second) ∨
        ((⟨(offset + 0) % singularity.p % d, Nat.mod_lt _ hdPos⟩ : Fin d) = second ∧
          (⟨(offset + (j + 1)) % singularity.p % d, Nat.mod_lt _ hdPos⟩ : Fin d) = first) ↔
        (offset % d = first.val ∧ (offset + (j + 1)) % d = second.val) ∨
        (offset % d = second.val ∧ (offset + (j + 1)) % d = first.val) := by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨hL.symm.trans (congrArg Fin.val h1), hR.symm.trans (congrArg Fin.val h2)⟩
        · right; exact ⟨hL.symm.trans (congrArg Fin.val h1), hR.symm.trans (congrArg Fin.val h2)⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨Fin.ext (hL.trans h1), Fin.ext (hR.trans h2)⟩
        · right; exact ⟨Fin.ext (hL.trans h1), Fin.ext (hR.trans h2)⟩
    by_cases hc : (offset % d = first.val ∧ (offset + (j + 1)) % d = second.val) ∨
        (offset % d = second.val ∧ (offset + (j + 1)) % d = first.val)
    · rw [decide_eq_true (hCond.mpr hc), ite_eq_left hc]; rfl
    · rw [decide_eq_false (fun h' => hc (hCond.mp h')), ite_eq_right hc]; rfl
  rw [sumInt_congr hTerm]
  have hpFactor : (singularity.p / d) * d = singularity.p :=
    Nat.Division.div_mul_cancel singularity.componentCount_dvd_p
  have hDiffVal : first.val ≠ second.val := fun h => different (Fin.ext h)
  have hShiftSum : ∀ r : Nat, r < d → offset % d ≠ r →
      sumInt (singularity.p - 1) (fun j => if (offset + (j + 1)) % d = r then (1 : Int) else 0) =
        ((singularity.p / d : Nat) : Int) := by
    intro r hr hNe
    have hAll := sumInt_mod_blocks d hdPos r hr (singularity.p / d) offset
    rw [hpFactor] at hAll
    have hSplit : singularity.p = 1 + (singularity.p - 1) := by
      have := singularity.pPositive; omega
    conv_lhs at hAll => rw [hSplit]
    rw [sumInt_add_range] at hAll
    have hFirstZero : sumInt 1 (fun j => if (offset + j) % d = r then (1 : Int) else 0) = 0 := by
      rw [sumInt_succ, sumInt_zero, Nat.add_zero, ite_eq_right hNe]
      ring1
    have hZeroAdd : ∀ x : Int, 0 + x = x := fun _ => by ring1
    rw [hFirstZero, hZeroAdd] at hAll
    have hCongr : ∀ j, j < singularity.p - 1 →
        (if (offset + (j + 1)) % d = r then (1 : Int) else 0) =
          (if (offset + (1 + j)) % d = r then 1 else 0) := by
      intro j _; rw [Nat.add_comm j 1]
    rw [sumInt_congr hCongr]
    exact hAll
  by_cases h1 : offset % d = first.val
  · rw [ite_eq_left (Or.inl h1)]
    have hNe2 : offset % d ≠ second.val := by rw [h1]; exact hDiffVal
    have hSimp : ∀ j, j < singularity.p - 1 →
        (if (offset % d = first.val ∧ (offset + (j + 1)) % d = second.val) ∨
            (offset % d = second.val ∧ (offset + (j + 1)) % d = first.val)
          then (1 : Int) else 0) =
        (if (offset + (j + 1)) % d = second.val then 1 else 0) := by
      intro j _
      by_cases h2 : (offset + (j + 1)) % d = second.val
      · rw [ite_eq_left (Or.inl ⟨h1, h2⟩), ite_eq_left h2]
      · rw [ite_eq_right (by rintro (⟨_, ha⟩ | ⟨hb, _⟩); exact h2 ha; exact hNe2 hb), ite_eq_right h2]
    rw [sumInt_congr hSimp]
    exact hShiftSum second.val second.isLt hNe2
  · by_cases h2 : offset % d = second.val
    · rw [ite_eq_left (Or.inr h2)]
      have hSimp : ∀ j, j < singularity.p - 1 →
          (if (offset % d = first.val ∧ (offset + (j + 1)) % d = second.val) ∨
              (offset % d = second.val ∧ (offset + (j + 1)) % d = first.val)
            then (1 : Int) else 0) =
          (if (offset + (j + 1)) % d = first.val then 1 else 0) := by
        intro j _
        by_cases hf : (offset + (j + 1)) % d = first.val
        · rw [ite_eq_left (Or.inr ⟨h2, hf⟩), ite_eq_left hf]
        · rw [ite_eq_right (by rintro (⟨ha, _⟩ | ⟨_, hb⟩); exact h1 ha; exact hf hb), ite_eq_right hf]
      rw [sumInt_congr hSimp]
      exact hShiftSum first.val first.isLt h1
    · rw [ite_eq_right (by rintro (ha | hb); exact h1 ha; exact h2 hb)]
      have hAllZero : ∀ m,
          sumInt m (fun j =>
            if (offset % d = first.val ∧ (offset + (j + 1)) % d = second.val) ∨
                (offset % d = second.val ∧ (offset + (j + 1)) % d = first.val)
              then (1 : Int) else 0) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ k ihk =>
            rw [sumInt_succ, ihk, ite_eq_right (by rintro (⟨ha, _⟩ | ⟨hb, _⟩); exact h1 ha; exact h2 hb)]
            ring1
      exact hAllZero (singularity.p - 1)

private theorem signedCrossingSumFrom_repeatBand
    (singularity : Torus.Basic.PowerSingularity)
    (first second : Fin singularity.componentCount) (different : first ≠ second) :
    ∀ (reps : Nat),
      Linking.Scan.signedCrossingSumFrom (torusResidueComp singularity) first second
          (shiftLabels singularity.p singularity.pPositive 0)
          (Word.repeatWord (PositiveBand.Basic.positiveBand singularity.p) reps) =
        ((singularity.p / singularity.componentCount : Nat) : Int) *
          sumInt reps (fun t =>
            (if (0 + t) % singularity.componentCount = first.val then (1 : Int) else 0) +
            (if (0 + t) % singularity.componentCount = second.val then (1 : Int) else 0))
  | 0 => by
      change (0 : Int) = _ * 0
      ring1
  | reps + 1 => by
      rw [Word.repeatWord_succ, signedCrossingSumFrom_append,
        signedCrossingSumFrom_repeatBand singularity first second different reps,
        signedCrossingSumFrom_congr (torusResidueComp singularity) first second
          (repeatBand_advance_shiftLabels singularity.p singularity.pPositive reps) _,
        sumInt_band_torus singularity first second different reps, sumInt_succ]
      have hStep :
          (if reps % singularity.componentCount = first.val ∨
              reps % singularity.componentCount = second.val
            then ((singularity.p / singularity.componentCount : Nat) : Int)
            else 0) =
          ((singularity.p / singularity.componentCount : Nat) : Int) *
            ((if (0 + reps) % singularity.componentCount = first.val then (1 : Int) else 0) +
             (if (0 + reps) % singularity.componentCount = second.val then (1 : Int) else 0)) := by
        rw [Nat.zero_add]
        have hDiffVal : first.val ≠ second.val := fun h => different (Fin.ext h)
        by_cases h1 : reps % singularity.componentCount = first.val
        · have h2 : reps % singularity.componentCount ≠ second.val := by rw [h1]; exact hDiffVal
          rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2]; ring1
        · by_cases h2 : reps % singularity.componentCount = second.val
          · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]; ring1
          · rw [ite_eq_right (by rintro (ha | hb); exact h1 ha; exact h2 hb), ite_eq_right h1, ite_eq_right h2]; ring1
      rw [hStep]
      ring1

/-- General torus-link signed crossing sum: any two distinct components of `(p, q)` have signed crossing sum
`2 * (p / d) * (q / d)` where `d = gcd(p, q)`. -/
theorem signedCrossingSum_torus
    (singularity : Torus.Basic.PowerSingularity)
    (first second : Fin singularity.componentCount) (different : first ≠ second) :
    Linking.Scan.signedCrossingSum singularity.closure.word
        singularity.componentLabeling.componentOfStrand first second =
      2 * (((singularity.p / singularity.componentCount : Nat) : Int) *
        ((singularity.q / singularity.componentCount : Nat) : Int)) := by
  change Linking.Scan.signedCrossingSumFrom (torusResidueComp singularity) first second
    (Linking.Scan.identityLabels singularity.p)
    (Word.repeatWord (PositiveBand.Basic.positiveBand singularity.p) singularity.q) = _
  have hIdEq : ∀ pos : Fin singularity.p,
      Linking.Scan.identityLabels singularity.p pos =
        shiftLabels singularity.p singularity.pPositive 0 pos := by
    intro pos
    apply Fin.ext
    change pos.val = (0 + pos.val) % singularity.p
    rw [Nat.zero_add]
    exact (Nat.Remainder.mod_eq_of_lt pos.isLt).symm
  rw [signedCrossingSumFrom_congr (torusResidueComp singularity) first second hIdEq _,
    signedCrossingSumFrom_repeatBand singularity first second different singularity.q]
  have hSumAdd : ∀ (n : Nat) (f g : Nat → Int),
      sumInt n (fun t => f t + g t) = sumInt n f + sumInt n g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ k ih => rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]; ring1
  rw [hSumAdd]
  have hqFactor : (singularity.q / singularity.componentCount) * singularity.componentCount =
      singularity.q := Nat.Division.div_mul_cancel singularity.componentCount_dvd_q
  conv_lhs => rw [← hqFactor]
  rw [sumInt_mod_blocks singularity.componentCount singularity.componentCount_positive
      first.val first.isLt (singularity.q / singularity.componentCount) 0,
    sumInt_mod_blocks singularity.componentCount singularity.componentCount_positive
      second.val second.isLt (singularity.q / singularity.componentCount) 0]
  ring1

/-- Family pairwise linking certificate for any two distinct components of any torus link `(p, q)`:
`lk(C_i, C_j) = (p / d) * (q / d)` where `d = gcd(p, q)`. -/
@[expose] def pairwiseLinkingCertificate
    (singularity : Torus.Basic.PowerSingularity)
    (first second : Fin singularity.componentCount) (different : first ≠ second) :
    Linking.Certificate.PairCertificate singularity.componentLabeling first second where
  different := different
  linking := ((singularity.p / singularity.componentCount : Nat) : Int) *
    ((singularity.q / singularity.componentCount : Nat) : Int)
  twice_linking := signedCrossingSum_torus singularity first second different

end Purelib.Topology.Knot.Torus.Basic.PowerSingularity

end
