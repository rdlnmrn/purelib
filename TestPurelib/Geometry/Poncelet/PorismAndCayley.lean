module

import Purelib.Curves.Elliptic.Associativity
import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Projective.Plane.Basic
import Purelib.Geometry.Projective.Plane.Conic
import Purelib.Geometry.Poncelet
import Purelib.Tactic.QuotientFreeOmega

/-!
# Regressions for Poncelet porism, biquadratic charts, closure certificates, and general pencils

Exercises:
- general asymmetric (off-diagonal `PGL₃`-sheared) conic pairs over `ℚ`;
- both `BiqChart` branches (`a₀ ≠ 0` generic and `a₀ = 0` inflection);
- all three branches of `decideClosure` (`closed`, `degenerate`, `noClosureUpTo`);
- Poncelet's General Pencil Theorem, mixed-conic 3-gon closure, and Poncelet commutativity
  `T_{P₂} ∘ T_{P₁} ≃ T_{P₁} ∘ T_{P₂}`.
-/

namespace TestPurelib.Geometry.Poncelet.PorismAndCayley

open Purelib.Curves.Elliptic (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Plane
open Purelib.Geometry.Poncelet

/-- `(2 : Rational) ≠ 0`. -/
theorem twoNeQ : (2 : Rational) ≠ 0 := by decide +kernel

/-- Asymmetric `PGL₃(ℚ)` shear transforming circles into general off-diagonal conics (`det = 1`). -/
def asymG : PGL3 Rational :=
  ⟨⟨⟨1, 1, 2⟩, ⟨0, 1, -1⟩, ⟨1, 0, 4⟩⟩, by decide +kernel⟩

/-- General asymmetric conic pair obtained by applying `asymG` to the Euler `(25, 64/25, 3)` pair. -/
def asymOuter : SmoothConic Rational := (outerCircle 25 (by decide +kernel)).act asymG
/-- Inner conic of the general asymmetric pair. -/
def asymInner : SmoothConic Rational :=
  (innerCircle (64 / 25) (by decide +kernel) 3).act asymG

/-- The asymmetric pair retains `PGL₃`-invariant `ponceletDivPoly` and `ponceletCayleyDet`,
and closes in 3 steps from its transformed flag. -/
theorem regression_asymmetric_porism_and_cayley :
    let hSm0 : PencilSmooth (outerCircle (25 : Rational) (by decide +kernel))
        (innerCircle (64 / 25 : Rational) (by decide +kernel) 3) := by
      unfold PencilSmooth; decide +kernel
    let hSmA : PencilSmooth asymOuter asymInner := pencilSmooth_act asymG hSm0
    let q0 : PonceletFlag (outerCircle (25 : Rational) (by decide +kernel))
        (innerCircle (64 / 25 : Rational) (by decide +kernel) 3) :=
      PonceletFlag.ofPointAndSqrt ⟨⟨5, 0, 1⟩, by decide +kernel⟩
        (by unfold SmoothConic.contains; decide +kernel) (48 / 25) (by decide +kernel)
    let qA : PonceletFlag asymOuter asymInner := q0.act asymG
    ponceletDivPoly asymOuter asymInner hSmA 3 = 0 ∧
    ponceletCayleyDet asymOuter asymInner 3 = 0 ∧
    (qA.iterateStep twoNeQ 3).Eq qA := by
  intro hSm0 hSmA q0 qA
  have hDiv : ponceletDivPoly asymOuter asymInner hSmA 3 = 0 := by
    change ponceletDivPoly ((outerCircle (25 : Rational) _).act asymG)
      ((innerCircle (64 / 25 : Rational) _ 3).act asymG) (pencilSmooth_act asymG hSm0) 3 = 0
    rw [ponceletDivPoly_act asymG hSm0 3]; decide +kernel
  have hCay : ponceletCayleyDet asymOuter asymInner 3 = 0 :=
    (ponceletDivPoly_eq_zero_iff_cayleyDet_eq_zero twoNeQ hSmA (by omega0)).mp hDiv
  have hClose : (qA.iterateStep twoNeQ 3).Eq qA :=
    (poncelet_closure_iff_divPoly twoNeQ hSmA qA 3).mpr hDiv
  exact ⟨hDiv, hCay, hClose⟩

/-- Both `BiqChart` branches (`a₀ ≠ 0` generic and `a₀ = 0` inflection) satisfy the exact
plane-cubic Weierstrass coefficient formulas (`biqCurve_eq_generic`, `biqCurve_eq_inflection`). -/
theorem regression_biqChart_both_branches :
    let chGen : BiqChart Rational := ⟨1, 0, 1, 1, 1, 0, by decide +kernel, by decide +kernel⟩
    let chFlex : BiqChart Rational := ⟨1, 1, 0, 1, 0, 1, by decide +kernel, by decide +kernel⟩
    chGen.a0 ≠ 0 ∧ chFlex.a0 = 0 ∧
    (chGen.biqCurve twoNeQ).b2 = -2 ∧
    (chFlex.biqCurve twoNeQ).b2 = 1 / 4 := by
  intro chGen chFlex
  have hGen := chGen.biqCurve_eq_generic twoNeQ (by decide +kernel)
  have hFlex := chFlex.biqCurve_eq_inflection twoNeQ rfl
  refine ⟨by decide +kernel, rfl, ?_, ?_⟩
  · rw [hGen.1]; decide +kernel
  · rw [hFlex.1]; decide +kernel

/-- `decideClosure` certifies `.closed 3 ...` on the Euler pair, `.degenerate ...` on internally
tangent circles (`R = 5, r = 2, d = 3`), and `.noClosureUpTo 6 ...` on non-closing circles
(`R = 5, r = 2, d = 1`). -/
theorem regression_closure_certificates :
    let C : SmoothConic Rational := outerCircle 25 (by decide +kernel)
    let D3 : SmoothConic Rational := innerCircle (64 / 25) (by decide +kernel) 3
    let Ddeg : SmoothConic Rational := innerCircle 4 (by decide +kernel) 3
    let Dno : SmoothConic Rational := innerCircle 4 (by decide +kernel) 1
    (match decideClosure twoNeQ C D3 6 with
     | .closed 3 _ _ _ _ _ _ _ => true
     | _ => false) = true ∧
    (match decideClosure twoNeQ C Ddeg 6 with
     | .degenerate _ => true
     | _ => false) = true ∧
    (match decideClosure twoNeQ C Dno 6 with
     | .noClosureUpTo _ _ _ => true
     | _ => false) = true := by
  decide +kernel

/-! ## Poncelet's General Pencil Theorem and Commutativity -/

/-- Smooth non-closing base pencil `(x² + y² = 9, (x - 1)² + y² = 1)` (all-integer pencil cubic!). -/
def penC : SmoothConic Rational := outerCircle 9 (by decide +kernel)
/-- Base inner conic `(x - 1)² + y² = 1`. -/
def penD : SmoothConic Rational := innerCircle 1 (by decide +kernel) 1
/-- Smoothness of the base pencil `(penC, penD)`. -/
theorem penSmooth : PencilSmooth penC penD := by unfold PencilSmooth; decide +kernel

/-- First oriented pencil conic `op₁` (`P₁ = (0, 9)` on `E_pencil`, i.e., `D` itself). -/
def op1 : OrientedPencilConic penC penD penSmooth :=
  OrientedPencilConic.base penC penD penSmooth

/-- Second oriented pencil conic `op₂` (`P₂ = (-8, -1)` on `E_pencil`). -/
def op2 : OrientedPencilConic penC penD penSmooth :=
  ⟨-8, -1, by decide +kernel, by decide +kernel⟩

/-- Third oriented pencil conic `op₃` (`P₃ = P₁ + P₂ = (-135/16, 99/64)` on `E_pencil`). -/
def op3 : OrientedPencilConic penC penD penSmooth :=
  ⟨-(135 / 16), 99 / 64, by decide +kernel, by decide +kernel⟩

/-- First oriented starting state `s₀ = ([0 : 3 : 1], η = 3)` on `penC`. -/
def penState0 : PencilState penC penD :=
  ⟨⟨⟨0, 3, 1⟩, by decide +kernel⟩, 3, by unfold SmoothConic.contains; decide +kernel, by decide +kernel⟩

/-- Second oriented starting state `s₁ = ([0 : -3 : 1], η = 3)` on `penC`. -/
def penState1 : PencilState penC penD :=
  ⟨⟨⟨0, -3, 1⟩, by decide +kernel⟩, 3, by unfold SmoothConic.contains; decide +kernel, by decide +kernel⟩

/-- Exact elliptic sum `P₁ + P₂ + (-P₃) = 𝒪` on `E_pencil(penC, penD)`. -/
theorem pen_step_sum_zero : pencilStepSum [op1, op2, op3.neg] = .zero := by
  have h12 : Point.add op1.toPoint op2.toPoint = op3.toPoint := by decide +kernel
  change Point.add op1.toPoint (Point.add op2.toPoint (Point.add op3.neg.toPoint .zero)) = .zero
  rw [Point.add_zero, ← Point.add_assoc twoNeQ, h12]
  exact Point.add_neg_cancel op3.toPoint

/-- **Poncelet Commutativity & General Pencil Closure Regression**:
1. `T_{op₂}(T_{op₁}(s₀)) ≃ T_{op₁}(T_{op₂}(s₀))` (both via `pencilStep_comm` and kernel `decide`);
2. Mixed 3-gon `[op1, op2, op3.neg]` closes from BOTH `penState0` and `penState1`, and remains
   closed under reversal (`pencilWalk_reverse`) and cyclic rotation (`pencilWalk_rotate_closure_iff`). -/
theorem regression_general_pencil_and_commutativity :
    (pencilStep twoNeQ op2 (pencilStep twoNeQ op1 penState0)).Eq
      (pencilStep twoNeQ op1 (pencilStep twoNeQ op2 penState0)) ∧
    (pencilStep twoNeQ op2 (pencilStep twoNeQ op1 penState0)).beq
      (pencilStep twoNeQ op1 (pencilStep twoNeQ op2 penState0)) = true ∧
    (pencilWalk twoNeQ [op1, op2, op3.neg] penState0).Eq penState0 ∧
    (pencilWalk twoNeQ [op1, op2, op3.neg] penState1).Eq penState1 ∧
    (pencilWalk twoNeQ [op1, op2, op3.neg] penState0).beq penState0 = true ∧
    (pencilWalk twoNeQ [op1, op2, op3.neg].reverse penState0).Eq penState0 ∧
    (pencilWalk twoNeQ ([op3.neg] ++ [op1, op2]) penState0).Eq penState0 := by
  have hClose0 : (pencilWalk twoNeQ [op1, op2, op3.neg] penState0).Eq penState0 :=
    (poncelet_general_pencil_closure twoNeQ [op1, op2, op3.neg] penState0).mpr pen_step_sum_zero
  refine ⟨pencilStep_comm twoNeQ op1 op2 penState0, by decide +kernel,
    hClose0,
    (poncelet_general_pencil_porism twoNeQ [op1, op2, op3.neg] penState0 penState1).mp hClose0,
    by decide +kernel,
    (pencilWalk_reverse twoNeQ [op1, op2, op3.neg] penState0).trans hClose0,
    (pencilWalk_rotate_closure_iff twoNeQ [op1, op2] [op3.neg] penState0).mp hClose0⟩

end TestPurelib.Geometry.Poncelet.PorismAndCayley
