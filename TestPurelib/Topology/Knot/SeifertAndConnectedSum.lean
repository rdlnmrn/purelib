module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.BivariateInt
import Purelib.Polynomial.Laurent.Integer
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Braid.TemperleyLieb
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Invariants.Homfly
import Purelib.Topology.Knot.Invariants.Signature
import Purelib.Topology.Knot.Operations.ConnectedSum
import Purelib.Topology.Knot.Surface.Seifert

/-!
# Regression checks for Seifert surfaces, Murasugi–Trotter signature, and connected sum

Kernel-checks (`decide +kernel`) canonical braid Seifert genus, Seifert Alexander polynomial
agreement with the Burau Alexander polynomial (`seifertAlexanderPoly = alexanderPoly`),
Murasugi–Trotter knot signatures and mirror antisymmetry across benchmark knots and links,
multiplicativity of Jones and HOMFLY-PT polynomials and additivity of genus and signature
under connected sum `c₁ # c₂`, and constructive Markov separation of the granny knot
(`3_1 # 3_1`) from the square knot (`3_1 # 3_1*`).
-/

namespace TestPurelib.Topology.Knot.SeifertAndConnectedSum

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.Signature
open Purelib.Topology.Knot.Operations.ConnectedSum
open Purelib.Topology.Knot.Surface.Seifert

/-- Granny knot `3_1 # 3_1`. -/
private def grannyKnot : Closure := connectedSum rightTrefoil rightTrefoil

/-- Square knot `3_1 # 3_1*`. -/
private def squareKnot : Closure := connectedSum rightTrefoil leftTrefoil

/-- Composite knot `3_1 # 4_1`. -/
private def trefoilSumFig8 : Closure := connectedSum rightTrefoil figureEight

/-! ## Seifert genus and Seifert-vs-Burau Alexander agreement -/

private theorem seifertGenus_table :
    [unknot, rightTrefoil, leftTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35].map seifertGenus =
    [0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4] := by
  decide +kernel

/-- Seifert-matrix Alexander polynomial `det(t V - Vᵀ)` matches the reduced-Burau Alexander
polynomial on all 13 connected benchmark knots and links. -/
private theorem seifert_matches_burau_alexander :
    [unknot, hopfPos, rightTrefoil, leftTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35, whitehead].all
      (fun c => decide (seifertAlexanderPoly c = alexanderPoly c)) = true := by
  decide +kernel

/-! ## Murasugi–Trotter knot signature and mirror antisymmetry -/

private theorem signature_table :
    [unknot, hopfPos, rightTrefoil, leftTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35].map knotSignature =
    [0, -1, -2, 2, 0, -4, -2, -2, 0, -6, -6, -8] := by
  decide +kernel

private theorem knot_nullity_zero_all :
    [unknot, rightTrefoil, leftTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35].all
      (fun c => decide (knotNullity c = 0)) = true := by
  decide +kernel

/-! ## Connected sum laws and granny knot vs. square knot separation -/

private theorem connectedSum_genus_additive :
    seifertGenus grannyKnot = 2 ∧
    seifertGenus squareKnot = 2 ∧
    seifertGenus trefoilSumFig8 = 2 := by
  decide +kernel

private theorem connectedSum_signature_additive :
    knotSignature grannyKnot = -4 ∧
    knotSignature squareKnot = 0 ∧
    knotSignature trefoilSumFig8 = -2 := by
  decide +kernel

private theorem connectedSum_jones_multiplicative :
    braidJones grannyKnot = Integer.mul (braidJones rightTrefoil) (braidJones rightTrefoil) ∧
    braidJones squareKnot = Integer.mul (braidJones rightTrefoil) (braidJones leftTrefoil) ∧
    braidJones trefoilSumFig8 = Integer.mul (braidJones rightTrefoil) (braidJones figureEight) := by
  decide +kernel

private theorem connectedSum_homfly_multiplicative :
    homflyPoly grannyKnot = BivariateInt.mul (homflyPoly rightTrefoil) (homflyPoly rightTrefoil) ∧
    homflyPoly squareKnot = BivariateInt.mul (homflyPoly rightTrefoil) (homflyPoly leftTrefoil) := by
  decide +kernel

/-- Granny knot (`3_1 # 3_1`) and square knot (`3_1 # 3_1*`) share the exact same Alexander
polynomial `(1 - t + t²)²` and knot determinant `9`. -/
private theorem granny_square_same_alexander :
    alexanderPoly grannyKnot = alexanderPoly squareKnot ∧
    knotDet grannyKnot = 9 ∧
    knotDet squareKnot = 9 := by
  decide +kernel

/-- Square knot (`3_1 # 3_1*`) has palindromic Jones and HOMFLY-PT polynomials and signature `0`. -/
private theorem squareKnot_amphichiral_invariants :
    Integer.invertVar (braidJones squareKnot) = braidJones squareKnot ∧
    BivariateInt.invertV (homflyPoly squareKnot) = homflyPoly squareKnot ∧
    knotSignature squareKnot = 0 := by
  rw [connectedSum_jones_multiplicative.2.1, connectedSum_homfly_multiplicative.2,
      connectedSum_signature_additive.2.1]
  decide +kernel

/-- Constructive proof that the granny knot (`3_1 # 3_1`) and the square knot (`3_1 # 3_1*`)
are NOT Markov-equivalent, proved via `braidJones_markov` despite their identical Alexander
polynomials and knot determinants. -/
private theorem granny_not_markov_square : ¬Markov.Equivalent grannyKnot squareKnot := by
  intro hEq
  have hJ : braidJones grannyKnot = braidJones squareKnot := braidJones_markov hEq
  rw [connectedSum_jones_multiplicative.1, connectedSum_jones_multiplicative.2.1] at hJ
  have hNe : Integer.mul (braidJones rightTrefoil) (braidJones rightTrefoil) ≠
      Integer.mul (braidJones rightTrefoil) (braidJones leftTrefoil) := by decide +kernel
  exact hNe hJ

/-- Constructive proof that the granny knot (`3_1 # 3_1`) is chiral under Markov equivalence. -/
private theorem granny_markov_chiral : ¬Markov.Equivalent grannyKnot (Markov.mirror grannyKnot) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by
    rw [connectedSum_jones_multiplicative.1]; decide +kernel)

/-- General mirror signature antisymmetry (`knotSignature_mirror`) and mirror nullity invariance
(`knotNullity_mirror`) proved constructively for every braid closure `c : Closure`. -/
private theorem signature_and_nullity_mirror_general (c : Closure) :
    knotSignature (Markov.mirror c) = -knotSignature c ∧
    knotNullity (Markov.mirror c) = knotNullity c :=
  ⟨knotSignature_mirror c, knotNullity_mirror c⟩

end TestPurelib.Topology.Knot.SeifertAndConnectedSum
