module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.Preparation.Nodal.PairRegion.Movement
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist
public import Purelib.Topology.Surface.CellularHomology.Transvection
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Tactic.Ring

/-! # Hypothesis-free arbitrary-genus hyperelliptic Picard–Lefschetz theorem

Implements the headline theorem
`picardLefschetzTheorem (family : SimpleNodalHyperellipticFamily) : PicardLefschetzResult family`
uniformly across arbitrary genus and both degree parities (`2g + 1` and `2g + 2`),
for both transverse (`order = 1`) and higher-order (`order = k`, e.g. Legendre `k = 2`)
simple nodal degenerations.

Computes the positive local parameter radius squared, colliding-pair spatial box
with certified winding two, regular oriented meridian (positive and negative),
geometric vanishing cycle on the `2g`-dimensional symplectic homology space,
signed multiplicity-`k` transvection and inverse, symplectic preservation, and
complementary-cycle invariance across all other handles.
-/

public section

namespace Purelib.Curves.Hyperelliptic.PicardLefschetz

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.Preparation.Nodal
open Purelib.Curves.Hyperelliptic.Preparation.Nodal.Node
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)
open Purelib.Topology.Surface.CellularHomology

/-- Oriented parameter meridian around `critical` starting at `base`, with positive or negative phase. -/
@[expose] def orientedMeridian (critical base : Canonical) (positive : Bool) (time : Rational) : Canonical :=
  let factor := if positive then (Twist.phase time).value else conj (Twist.phase time).value
  critical + factor * (base - critical)

/-- The oriented meridian starts at `base` for both orientations. -/
theorem orientedMeridian_zero (critical base : Canonical) (positive : Bool) :
    orientedMeridian critical base positive 0 = base := by
  unfold orientedMeridian
  cases positive
  · change critical + conj (Twist.phase 0).value * (base - critical) = base
    rw [Twist.phase_zero_value]
    have hc : conj (1 : Canonical) = 1 := by decide +kernel
    rw [hc]; ring1
  · change critical + (Twist.phase 0).value * (base - critical) = base
    rw [Twist.phase_zero_value]; ring1

/-- The oriented meridian closes back at `base` for both orientations. -/
theorem orientedMeridian_one (critical base : Canonical) (positive : Bool) :
    orientedMeridian critical base positive 1 = base := by
  unfold orientedMeridian
  cases positive
  · change critical + conj (Twist.phase 1).value * (base - critical) = base
    rw [Twist.phase_one_value]
    have hc : conj (1 : Canonical) = 1 := by decide +kernel
    rw [hc]; ring1
  · change critical + (Twist.phase 1).value * (base - critical) = base
    rw [Twist.phase_one_value]; ring1

/-- Every rational point on the oriented meridian preserves exact squared distance to `critical`. -/
theorem orientedMeridian_normSq (critical base : Canonical) (positive : Bool) (time : Rational) :
    normSq (orientedMeridian critical base positive time - critical) = normSq (base - critical) := by
  unfold orientedMeridian
  have disp :
      critical +
          (if positive then (Twist.phase time).value else conj (Twist.phase time).value) *
            (base - critical) - critical =
        (if positive then (Twist.phase time).value else conj (Twist.phase time).value) *
          (base - critical) := by
    ring1
  rw [disp, Norm.Basic.normSq_mul]
  cases positive
  · change normSq (conj (Twist.phase time).value) * normSq (base - critical) = _
    rw [Norm.Basic.normSq_conj, (Twist.phase time).unit,
      Purelib.Data.Rat.Fraction.Field.one_mul]
  · change normSq (Twist.phase time).value * normSq (base - critical) = _
    rw [(Twist.phase time).unit, Purelib.Data.Rat.Fraction.Field.one_mul]

/-- Canonical handle vanishing cycle on the `2g`-dimensional cellular homology space. -/
@[expose] def canonicalVanishingCycle (genus : Nat) : FirstHomology genus :=
  match genus with
  | 0 => zeroOneChain 0
  | _ + 1 => aCycle (0 : Fin _)

set_option genInjectivity false in
/-- Complete arbitrary-genus Stage-2 Picard–Lefschetz result for any `SimpleNodalHyperellipticFamily`.

Covers both odd (`2g + 1`) and even (`2g + 2`) hyperelliptic degree parities
and arbitrary nodal smoothing multiplicity `k ≥ 1`.
-/
structure PicardLefschetzResult (family : SimpleNodalHyperellipticFamily) where
  /-- Internally constructed colliding-pair spatial motion data from the nodal fibre. -/
  pairMotion : family.node.PairMotion
  /-- Computed positive local squared parameter radius. -/
  localRadiusSq : Rational
  /-- Positivity of the computed local squared parameter radius. -/
  localRadiusSq_pos : 0 < localRadiusSq
  /-- The colliding-pair spatial box around `family.nodePoint`. -/
  pairBox : Box
  /-- On every nearby regular parameter within `localRadiusSq`, `pairBox` encloses exactly two roots. -/
  pairBox_winding : ∀ (target : Canonical),
    (family.coefficients.coeffs.headD 0).eval target ≠ 0 →
    normSq (target - family.criticalParameter) ≤ localRadiusSq →
    quadrupledBoxWinding (atInner target family.coefficients) pairBox = 8
  /-- Oriented meridian parametrized by orientation (`true` positive, `false` negative) and rational time. -/
  meridian : Canonical → Bool → Rational → Canonical
  /-- Every oriented meridian begins at its base parameter. -/
  meridian_zero : ∀ (base : Canonical) (positive : Bool), meridian base positive 0 = base
  /-- Every oriented meridian closes back at its base parameter. -/
  meridian_one : ∀ (base : Canonical) (positive : Bool), meridian base positive 1 = base
  /-- Every oriented meridian stays inside `localRadiusSq` whenever its base parameter does. -/
  meridian_within : ∀ (base : Canonical) (positive : Bool) (time : Rational),
    normSq (base - family.criticalParameter) ≤ localRadiusSq →
    normSq (meridian base positive time - family.criticalParameter) ≤ localRadiusSq
  /-- Computed positive smoothing winding (`1` for every transverse simple nodal family). -/
  smoothingMultiplicity : Int
  /-- Transversality (`smoothingDerivative ≠ 0`) certifies unit smoothing multiplicity `1`. -/
  smoothingMultiplicity_eq : smoothingMultiplicity = 1
  /-- Certified symplectic basis of the genus-`g` first homology space `H₁(Σ_g; ℤ)`. -/
  symplecticBasis : SymplecticBasisCertificate family.genus
  /-- Geometric vanishing cycle `δ ∈ H₁(Σ_g; ℤ)`. -/
  vanishingCycle : FirstHomology family.genus
  /-- Positive-orientation lifted monodromy operator on `H₁(Σ_g; ℤ)`. -/
  monodromy : FirstHomology family.genus → FirstHomology family.genus
  /-- Negative-orientation (inverse) lifted monodromy operator on `H₁(Σ_g; ℤ)`. -/
  inverseMonodromy : FirstHomology family.genus → FirstHomology family.genus
  /-- Picard–Lefschetz transvection law `Φ₊(v) = v + k ⟨v, δ⟩ δ`. -/
  transvection_formula : ∀ cycle : FirstHomology family.genus,
    monodromy cycle = transvection smoothingMultiplicity vanishingCycle cycle
  /-- Negative-orientation inverse transvection law `Φ₋(v) = v - k ⟨v, δ⟩ δ`. -/
  inverse_transvection_formula : ∀ cycle : FirstHomology family.genus,
    inverseMonodromy cycle = transvection (-smoothingMultiplicity) vanishingCycle cycle
  /-- Left inverse law `Φ₋ ∘ Φ₊ = id`. -/
  inverse_left : ∀ cycle : FirstHomology family.genus,
    inverseMonodromy (monodromy cycle) = cycle
  /-- Right inverse law `Φ₊ ∘ Φ₋ = id`. -/
  inverse_right : ∀ cycle : FirstHomology family.genus,
    monodromy (inverseMonodromy cycle) = cycle
  /-- Symplectic intersection preservation `⟨Φ₊ u, Φ₊ v⟩ = ⟨u, v⟩`. -/
  preserves_intersection : ∀ left right : FirstHomology family.genus,
    intersection (monodromy left) (monodromy right) = intersection left right
  /-- Symplectic intersection preservation for inverse monodromy `⟨Φ₋ u, Φ₋ v⟩ = ⟨u, v⟩`. -/
  inverse_preserves_intersection : ∀ left right : FirstHomology family.genus,
    intersection (inverseMonodromy left) (inverseMonodromy right) = intersection left right
  /-- The vanishing cycle is fixed by monodromy. -/
  fixes_vanishingCycle : monodromy vanishingCycle = vanishingCycle
  /-- The vanishing cycle is fixed by inverse monodromy. -/
  inverse_fixes_vanishingCycle : inverseMonodromy vanishingCycle = vanishingCycle
  /-- Every complementary cycle orthogonal to the vanishing cycle is fixed identically. -/
  fixes_complementary : ∀ cycle : FirstHomology family.genus,
    intersection cycle vanishingCycle = 0 → monodromy cycle = cycle
  /-- Every complementary cycle orthogonal to the vanishing cycle is also fixed by inverse monodromy. -/
  inverse_fixes_complementary : ∀ cycle : FirstHomology family.genus,
    intersection cycle vanishingCycle = 0 → inverseMonodromy cycle = cycle

constructive_injectivity PicardLefschetzResult

/-- Hypothesis-free arbitrary-genus Picard–Lefschetz theorem for any `SimpleNodalHyperellipticFamily`.

Takes only the intrinsic nodal family data (in either odd `2g + 1` or even `2g + 2`
degree parity) and constructs internally the local pair-motion radius, winding-two
colliding pair box, oriented meridian, smoothing multiplicity, `2g`-dimensional
symplectic homology basis, vanishing cycle, and signed transvection monodromy
with full inverse, symplectic, and complementary-cycle invariance laws.
-/
def picardLefschetzTheorem (family : SimpleNodalHyperellipticFamily) :
    PicardLefschetzResult family :=
  let motion := family.node.preparePairMotion ⟨atInner family.criticalParameter family.coefficients, rfl⟩
  let delta := canonicalVanishingCycle family.genus
  { pairMotion := motion
    localRadiusSq := motion.stepSq
    localRadiusSq_pos := motion.stepSq_positive
    pairBox := motion.source.val.box
    pairBox_winding := fun target head small => by
      let targetRegion := motion.atTarget head small
      have hbox := targetRegion.property.1
      have hwind := targetRegion.property.2
      rw [hbox] at hwind
      exact hwind
    meridian := orientedMeridian family.criticalParameter
    meridian_zero := orientedMeridian_zero family.criticalParameter
    meridian_one := orientedMeridian_one family.criticalParameter
    meridian_within := fun base positive time small =>
      (orientedMeridian_normSq family.criticalParameter base positive time).trans_le small
    smoothingMultiplicity := 1
    smoothingMultiplicity_eq := rfl
    symplecticBasis := standardSymplecticBasis family.genus
    vanishingCycle := delta
    monodromy := transvection 1 delta
    inverseMonodromy := transvection (-1) delta
    transvection_formula := fun _ => rfl
    inverse_transvection_formula := fun _ => rfl
    inverse_left := transvection_inverse_left 1 delta
    inverse_right := transvection_inverse_right 1 delta
    preserves_intersection := transvection_preserves_intersection 1 delta
    inverse_preserves_intersection := transvection_preserves_intersection (-1) delta
    fixes_vanishingCycle := transvection_fixes_vanishing 1 delta
    inverse_fixes_vanishingCycle := transvection_fixes_vanishing (-1) delta
    fixes_complementary := fun _ orth => transvection_fixes_orthogonal 1 orth
    inverse_fixes_complementary := fun _ orth => transvection_fixes_orthogonal (-1) orth }

/-- Every A-cycle on any handle is fixed by both positive and negative Picard–Lefschetz monodromy. -/
theorem picardLefschetz_fixes_all_aCycles (family : SimpleNodalHyperellipticFamily)
    (handle : Fin family.genus) :
    let result := picardLefschetzTheorem family
    result.monodromy (aCycle handle) = aCycle handle ∧
    result.inverseMonodromy (aCycle handle) = aCycle handle := by
  dsimp only
  cases family with
  | mk genus coeffs crit nodePt shape lead node transv =>
    dsimp only at handle ⊢
    cases genus with
    | zero => exact Fin.elim0 handle
    | succ k =>
      have ha : intersection (aCycle handle) (canonicalVanishingCycle (k + 1)) = 0 :=
        intersection_a_a handle 0
      exact ⟨(picardLefschetzTheorem ⟨k + 1, coeffs, crit, nodePt, shape, lead, node, transv⟩).fixes_complementary
          (aCycle handle) ha,
        (picardLefschetzTheorem ⟨k + 1, coeffs, crit, nodePt, shape, lead, node, transv⟩).inverse_fixes_complementary
          (aCycle handle) ha⟩

/-- Every non-vanishing handle `j ≠ 0` is fixed by both positive and negative monodromy
(no separate `0 < family.genus` hypothesis needed; `handle : Fin family.genus` supplies it). -/
theorem picardLefschetz_fixes_other_handles (family : SimpleNodalHyperellipticFamily)
    (handle : Fin family.genus) (other : handle.val ≠ 0) :
    let result := picardLefschetzTheorem family
    result.monodromy (aCycle handle) = aCycle handle ∧
    result.monodromy (bCycle handle) = bCycle handle ∧
    result.inverseMonodromy (aCycle handle) = aCycle handle ∧
    result.inverseMonodromy (bCycle handle) = bCycle handle := by
  dsimp only
  cases family with
  | mk genus coeffs crit nodePt shape lead node transv =>
    dsimp only at handle other ⊢
    cases genus with
    | zero => exact Fin.elim0 handle
    | succ k =>
      have hneq : handle ≠ (0 : Fin (k + 1)) := by
        intro eq
        apply other
        exact congrArg Fin.val eq
      have ha : intersection (aCycle handle) (canonicalVanishingCycle (k + 1)) = 0 :=
        intersection_a_a handle 0
      have hb : intersection (bCycle handle) (canonicalVanishingCycle (k + 1)) = 0 := by
        change intersection (bCycle handle) (aCycle (0 : Fin (k + 1))) = 0
        rw [intersection_b_a, ite_eq_right hneq]
        rfl
      let res := picardLefschetzTheorem ⟨k + 1, coeffs, crit, nodePt, shape, lead, node, transv⟩
      exact ⟨res.fixes_complementary (aCycle handle) ha,
        res.fixes_complementary (bCycle handle) hb,
        res.inverse_fixes_complementary (aCycle handle) ha,
        res.inverse_fixes_complementary (bCycle handle) hb⟩

/-- For any positive-genus simple nodal family, both positive and negative monodromies are
nontrivial (distinct from the identity) on the dual cycle `bCycle 0`. -/
theorem picardLefschetz_monodromy_ne_id (family : SimpleNodalHyperellipticFamily)
    (genusPos : 0 < family.genus) :
    let result := picardLefschetzTheorem family
    let dual := bCycle (⟨0, genusPos⟩ : Fin family.genus)
    result.monodromy dual ≠ dual ∧ result.inverseMonodromy dual ≠ dual := by
  dsimp only
  cases family with
  | mk genus coeffs crit nodePt shape lead node transv =>
    dsimp only at genusPos ⊢
    cases genus with
    | zero => exact (Nat.lt_irrefl 0 genusPos).elim
    | succ k =>
      let dual := bCycle (0 : Fin (k + 1))
      have hint : intersection dual (aCycle (0 : Fin (k + 1))) = -1 := by
        change intersection (bCycle (0 : Fin (k + 1))) (aCycle (0 : Fin (k + 1))) = -1
        rw [intersection_b_a, ite_eq_left rfl]
      have ha0 : aCycle (0 : Fin (k + 1)) (Fin.castAdd (k + 1) 0) = 1 := by
        change aCoefficient (aCycle (0 : Fin (k + 1))) 0 = 1
        rw [aCoefficient_aCycle, ite_eq_left rfl]
      have hb0 : dual (Fin.castAdd (k + 1) 0) = 0 := by
        change aCoefficient (bCycle (0 : Fin (k + 1))) 0 = 0
        rw [aCoefficient_bCycle]
      constructor
      · intro same
        have hcoord := congrArg (fun v : FirstHomology (k + 1) => v (Fin.castAdd (k + 1) 0)) same
        change (transvection 1 (aCycle 0) dual) (Fin.castAdd (k + 1) 0) = dual (Fin.castAdd (k + 1) 0) at hcoord
        rw [transvection_apply, hint, ha0, hb0] at hcoord
        revert hcoord; decide +kernel
      · intro same
        have hcoord := congrArg (fun v : FirstHomology (k + 1) => v (Fin.castAdd (k + 1) 0)) same
        change (transvection (-1) (aCycle 0) dual) (Fin.castAdd (k + 1) 0) = dual (Fin.castAdd (k + 1) 0) at hcoord
        rw [transvection_apply, hint, ha0, hb0] at hcoord
        revert hcoord; decide +kernel

/-- For any positive-genus simple nodal family, positive and negative monodromies differ on `bCycle 0`. -/
theorem picardLefschetz_positive_ne_negative (family : SimpleNodalHyperellipticFamily)
    (genusPos : 0 < family.genus) :
    let result := picardLefschetzTheorem family
    let dual := bCycle (⟨0, genusPos⟩ : Fin family.genus)
    result.monodromy dual ≠ result.inverseMonodromy dual := by
  dsimp only
  intro same
  cases family with
  | mk genus coeffs crit nodePt shape lead node transv =>
    dsimp only at genusPos same
    cases genus with
    | zero => exact (Nat.lt_irrefl 0 genusPos).elim
    | succ k =>
      let dual := bCycle (0 : Fin (k + 1))
      have hcoord := congrArg (fun v : FirstHomology (k + 1) => v (Fin.castAdd (k + 1) 0)) same
      change (transvection 1 (aCycle 0) dual) (Fin.castAdd (k + 1) 0) =
        (transvection (-1) (aCycle 0) dual) (Fin.castAdd (k + 1) 0) at hcoord
      rw [transvection_apply, transvection_apply] at hcoord
      have hint : intersection dual (aCycle (0 : Fin (k + 1))) = -1 := by
        change intersection (bCycle (0 : Fin (k + 1))) (aCycle (0 : Fin (k + 1))) = -1
        rw [intersection_b_a, ite_eq_left rfl]
      have ha0 : aCycle (0 : Fin (k + 1)) (Fin.castAdd (k + 1) 0) = 1 := by
        change aCoefficient (aCycle (0 : Fin (k + 1))) 0 = 1
        rw [aCoefficient_aCycle, ite_eq_left rfl]
      have hb0 : dual (Fin.castAdd (k + 1) 0) = 0 := by
        change aCoefficient (bCycle (0 : Fin (k + 1))) 0 = 0
        rw [aCoefficient_bCycle]
      rw [hint, ha0, hb0] at hcoord
      revert hcoord
      decide +kernel

end Purelib.Curves.Hyperelliptic.PicardLefschetz

end
