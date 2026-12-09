module

import Purelib.Algebra.Field.Finite.Seven
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Projective.Plane.Basic
import Purelib.Geometry.Projective.Plane.Conic
import Purelib.Geometry.Projective.Plane.Parametrization
import Purelib.Geometry.Poncelet.Flags
import Purelib.Geometry.Poncelet.Bicentric

/-!
# Regressions for projective plane duality, branch-free conics, and `PGL₃` invariance

Covers `ℙ²(K)` join/meet duality, branch-free `otherPoint` involutivity, uniqueness, and
tangency characterization, `ConicParam.ofPoint` 5-line parametrization round-trips, and
`PGL₃(K)` equivariance of conics, `otherPoint`, and Poncelet steps over `ℚ` and `𝔽₇`.
-/

namespace TestPurelib.Geometry.Poncelet.ProjectiveConics

open Purelib.Algebra.Field.Finite
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Plane
open Purelib.Geometry.Poncelet

/-- `(2 : Rational) ≠ 0`. -/
theorem twoNeQ : (2 : Rational) ≠ 0 := by decide +kernel

/-- `(2 : 𝔽₇) ≠ 0`. -/
theorem twoNeF7 : (2 : Seven.Element) ≠ 0 := by decide +kernel

/-- First rational projective point `P₁ = [5 : 0 : 1]` on `x² + y² = 25`. -/
def p1 : P2Point Rational := ⟨⟨5, 0, 1⟩, by decide +kernel⟩
/-- Second rational point `P₂ = [3 : 4 : 1]` on `x² + y² = 25`. -/
def p2 : P2Point Rational := ⟨⟨3, 4, 1⟩, by decide +kernel⟩
/-- Third rational point `P₃ = [-3 : 4 : 1]` on `x² + y² = 25`. -/
def p3 : P2Point Rational := ⟨⟨-3, 4, 1⟩, by decide +kernel⟩

/-- The circle `x² + y² = 25`. -/
def circle25 : SmoothConic Rational := outerCircle 25 (by decide +kernel)

/-- Non-trivial projective transformation `g ∈ PGL₃(ℚ)` (shear + translation). -/
def shearG : PGL3 Rational :=
  ⟨⟨⟨1, 2, 1⟩, ⟨0, 1, -1⟩, ⟨1, 0, 2⟩⟩, by decide +kernel⟩

/-- Helper: distinctness of `p1` and `p2`. -/
theorem p1_ne_p2 : ¬ p1.Eq p2 := fun h =>
  Bool.noConfusion ((by decide +kernel : p1.beq p2 = false).symm.trans
    ((P2Point.beq_eq_true_iff p1 p2).mpr h))

/-- Helper: distinctness of `p2` and `p3`. -/
theorem p2_ne_p3 : ¬ p2.Eq p3 := fun h =>
  Bool.noConfusion ((by decide +kernel : p2.beq p3 = false).symm.trans
    ((P2Point.beq_eq_true_iff p2 p3).mpr h))

/-- Projective join/meet duality: joining `P₁, P₂` is incident with both and meets the line
`P₂ P₃` at `P₂`. -/
theorem regression_p2_duality :
    let ℓ12 := join p1 p2 p1_ne_p2
    let ℓ23 := join p2 p3 p2_ne_p3
    have hNe : ¬ ℓ12.Eq ℓ23 := fun h =>
      Bool.noConfusion ((by decide +kernel : ℓ12.beq ℓ23 = false).symm.trans
        ((P2Line.beq_eq_true_iff ℓ12 ℓ23).mpr h))
    Incident p1 ℓ12 ∧ Incident p2 ℓ12 ∧
    (meet ℓ12 ℓ23 hNe).Eq p2 := by
  intro ℓ12 ℓ23 hNe
  refine ⟨incident_left_join p1 p2 p1_ne_p2, incident_right_join p1 p2 p1_ne_p2, ?_⟩
  exact (P2Point.beq_eq_true_iff _ _).mp (by decide +kernel)

/-- Branch-free `otherPoint` recovers `P₂` from `P₁` along `P₁ P₂`, is involutive, and fixes
`P₁` on its tangent line `x - 5 z = 0`. -/
theorem regression_otherPoint_laws :
    let ℓ12 := join p1 p2 p1_ne_p2
    have hOn1 : circle25.contains p1 := by unfold SmoothConic.contains; decide +kernel
    let q := otherPoint twoNeQ circle25 p1 ℓ12 hOn1 (incident_left_join p1 p2 p1_ne_p2)
    let qBack := otherPoint twoNeQ circle25 q ℓ12
      (otherPoint_contains twoNeQ circle25 p1 ℓ12 hOn1 (incident_left_join p1 p2 p1_ne_p2))
      (otherPoint_incident twoNeQ circle25 p1 ℓ12 hOn1 (incident_left_join p1 p2 p1_ne_p2))
    let ℓTan : P2Line Rational := ⟨⟨1, 0, -5⟩, by decide +kernel⟩
    have hIncT : Incident p1 ℓTan := by unfold Incident; decide +kernel
    q.Eq p2 ∧ qBack.Eq p1 ∧ (otherPoint twoNeQ circle25 p1 ℓTan hOn1 hIncT).Eq p1 := by
  intro ℓ12 hOn1 q qBack ℓTan hIncT
  refine ⟨(P2Point.beq_eq_true_iff _ _).mp (by decide +kernel),
    otherPoint_involutive twoNeQ circle25 p1 ℓ12 hOn1 (incident_left_join p1 p2 p1_ne_p2),
    (otherPoint_fixed_iff twoNeQ circle25 p1 ℓTan hOn1 hIncT).mpr
      (by unfold SmoothConic.isTangent SmoothConic.contains SmoothConic.dual P2Line.toDual; decide +kernel)⟩

/-- `ConicParam.ofPoint` parametrizes `x² + y² = 25` from `P₁` with exact round-trip inverse on
`P₁`, `P₂`, and `P₃`. -/
theorem regression_conic_parametrization :
    have hOn1 : circle25.contains p1 := by unfold SmoothConic.contains; decide +kernel
    let cp := ConicParam.ofPoint twoNeQ circle25 p1 hOn1
    let u1 := cp.inv p1
    let u2 := cp.inv p2
    let u3 := cp.inv p3
    circle25.contains (cp.eval twoNeQ u2.1 u2.2 (cp.inv_ne_zero twoNeQ p2)) ∧
    (cp.eval twoNeQ u1.1 u1.2 (cp.inv_ne_zero twoNeQ p1)).Eq p1 ∧
    (cp.eval twoNeQ u2.1 u2.2 (cp.inv_ne_zero twoNeQ p2)).Eq p2 ∧
    (cp.eval twoNeQ u3.1 u3.2 (cp.inv_ne_zero twoNeQ p3)).Eq p3 := by
  intro hOn1 cp u1 u2 u3
  have hOn2 : circle25.contains p2 := by unfold SmoothConic.contains; decide +kernel
  have hOn3 : circle25.contains p3 := by unfold SmoothConic.contains; decide +kernel
  exact ⟨cp.evalVec_qform u2.1 u2.2,
    cp.eval_inv twoNeQ p1 hOn1,
    cp.eval_inv twoNeQ p2 hOn2,
    cp.eval_inv twoNeQ p3 hOn3⟩

/-- `PGL₃(ℚ)` commutes with conic containment and Poncelet `iterateStep`. -/
theorem regression_pgl3_invariance :
    let inner := innerCircle (64 / 25 : Rational) (by decide +kernel) 3
    let q0 : PonceletFlag circle25 inner :=
      PonceletFlag.ofPointAndSqrt p1 (by unfold SmoothConic.contains; decide +kernel)
        (48 / 25) (by decide +kernel)
    (circle25.act shearG).contains (shearG.actPoint p2) ∧
    ((q0.act shearG).iterateStep twoNeQ 3).Eq ((q0.iterateStep twoNeQ 3).act shearG) ∧
    ((q0.act shearG).iterateStep twoNeQ 3).Eq (q0.act shearG) := by
  intro inner q0
  have hClose : (q0.iterateStep twoNeQ 3).Eq q0 :=
    (PonceletFlag.beq_eq_true_iff _ _).mp (by decide +kernel)
  have hAct := PonceletFlag.iterateStep_act twoNeQ shearG 3 q0
  refine ⟨(circle25.contains_act_iff shearG p2).mpr
      (by unfold SmoothConic.contains; decide +kernel), hAct, ?_⟩
  exact hAct.trans (PonceletFlag.act_congr shearG hClose)

/-- Finite-field `ConicParam` round-trip over `𝔽₇`. -/
theorem regression_f7_conic_param :
    let C7 : SmoothConic Seven.Element := outerCircle 1 (by decide +kernel)
    let P : P2Point Seven.Element := ⟨⟨1, 0, 1⟩, by decide +kernel⟩
    let Q : P2Point Seven.Element := ⟨⟨0, 1, 1⟩, by decide +kernel⟩
    have hOnP : C7.contains P := by unfold SmoothConic.contains; decide +kernel
    let cp := ConicParam.ofPoint twoNeF7 C7 P hOnP
    (cp.eval twoNeF7 (cp.inv Q).1 (cp.inv Q).2 (cp.inv_ne_zero twoNeF7 Q)).Eq Q := by
  intro C7 P Q hOnP cp
  have hOnQ : C7.contains Q := by unfold SmoothConic.contains; decide +kernel
  exact cp.eval_inv twoNeF7 Q hOnQ

end TestPurelib.Geometry.Poncelet.ProjectiveConics
