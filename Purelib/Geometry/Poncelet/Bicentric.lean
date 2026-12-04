module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
import Purelib.Curves.Elliptic.DivisionPoly
public import Purelib.Geometry.Projective.Plane.Conic
public import Purelib.Geometry.Poncelet.Flags
public import Purelib.Geometry.Poncelet.PencilCubic
public import Purelib.Geometry.Poncelet.ClosureCriterion
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Quadrance-only bicentric polygons: Euler (`n = 3`) and Fuss (`n = 4, 5, 6`) theorems

Specializes Constructive Poncelet Polygon Closure to pairs of circles
`C : x² + y² = Q_R` and `D : (x - d)² + y² = Q_r` over an arbitrary explicit field `K` (`2 ≠ 0`).
Proves that the pencil cubic depends solely on the three rational quadrances `(Q_R, Q_r, Q_d = d²)`,
characterizes smoothness (`d ≠ 0` and non-tangency), and derives exact `iff` closure criteria for
Euler's triangle theorem (`n = 3`) and Fuss's theorems (`n = 4, 5, 6`).
-/

namespace Purelib.Geometry.Poncelet

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Elliptic
  (WeierstrassCurve cubicDisc divPoly divPolyReduced divPolyReduced_one divPolyReduced_two
   divPolyReduced_three_expanded divPolyReduced_four divPolyReduced_odd_even divPolyReduced_even)
open Purelib.Geometry.Projective.Plane

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Bicentric circle pair and quadrance-only pencil cubic -/

/-- Outer circle `x² + y² = Q_R z²` centered at the origin with squared radius (quadrance) `Q_R ≠ 0`. -/
@[expose] def outerCircle (Q_R : K) (hQR : Q_R ≠ 0) : SmoothConic K :=
  SmoothConic.ofCircleQuadrance 0 0 Q_R hQR

/-- Inner circle `(x - d z)² + y² = Q_r z²` centered at `(d, 0)` with quadrance `Q_r ≠ 0`. -/
@[expose] def innerCircle (Q_r : K) (hQr : Q_r ≠ 0) (d : K) : SmoothConic K :=
  SmoothConic.ofCircleQuadrance d 0 Q_r hQr

/-- Exact factored characteristic cubic of a bicentric circle pair:
`det(t A + B) = (t + 1) * (-Q_R t² + (d² - Q_R - Q_r) t - Q_r)`,
depending solely on the three quadrances `(Q_R, Q_r, d²)`. -/
theorem bicentric_pencil_det_eq (Q_R Q_r d t : K) (hQR : Q_R ≠ 0) (hQr : Q_r ≠ 0) :
    (Sym3.pencil t (outerCircle Q_R hQR).mat (innerCircle Q_r hQr d).mat).det =
      (t + 1) * (-Q_R * t ^ 2 + (d ^ 2 - Q_R - Q_r) * t - Q_r) := by
  unfold outerCircle innerCircle SmoothConic.ofCircleQuadrance Sym3.pencil Sym3.det
  dsimp only; ring1

/-- Normalized pencil coefficient `a₁ = (Q_R - d²) / Q_r + 2` for bicentric circles. -/
theorem bicentric_pencilA1 (Q_R Q_r d : K) (hQR : Q_R ≠ 0) (hQr : Q_r ≠ 0) :
    pencilA1 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) =
      (Q_R - d ^ 2) / Q_r + 2 := by
  unfold pencilA1
  have hNum : pencilDelta1 (outerCircle Q_R hQR).mat (innerCircle Q_r hQr d).mat =
      d ^ 2 - Q_R - 2 * Q_r := by
    unfold pencilDelta1 outerCircle innerCircle SmoothConic.ofCircleQuadrance symTrace Sym3.adj
    dsimp only; ring1
  have hDen : (innerCircle Q_r hQr d).mat.det = -Q_r := by
    unfold innerCircle SmoothConic.ofCircleQuadrance Sym3.det; dsimp only; ring1
  rw [hNum, hDen]
  have hNegQr : -Q_r ≠ 0 := ExplicitField.neg_ne_zero_of_ne_zero hQr
  apply ExplicitField.eq_of_mul_eq_mul_right hQr
  calc (d ^ 2 - Q_R - 2 * Q_r) / (-Q_r) * Q_r
      = -((d ^ 2 - Q_R - 2 * Q_r) / (-Q_r) * (-Q_r)) := by ring1
    _ = -(d ^ 2 - Q_R - 2 * Q_r) := by rw [ExplicitField.div_mul_cancel _ hNegQr]
    _ = (Q_R - d ^ 2) + 2 * Q_r := by ring1
    _ = (Q_R - d ^ 2) / Q_r * Q_r + 2 * Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
    _ = ((Q_R - d ^ 2) / Q_r + 2) * Q_r := by ring1

/-- Normalized pencil coefficient `a₂ = (2 Q_R - d²) / Q_r + 1` for bicentric circles. -/
theorem bicentric_pencilA2 (Q_R Q_r d : K) (hQR : Q_R ≠ 0) (hQr : Q_r ≠ 0) :
    pencilA2 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) =
      (2 * Q_R - d ^ 2) / Q_r + 1 := by
  unfold pencilA2
  have hNum : pencilDelta2 (outerCircle Q_R hQR).mat (innerCircle Q_r hQr d).mat =
      d ^ 2 - 2 * Q_R - Q_r := by
    unfold pencilDelta2 outerCircle innerCircle SmoothConic.ofCircleQuadrance symTrace Sym3.adj
    dsimp only; ring1
  have hDen : (innerCircle Q_r hQr d).mat.det = -Q_r := by
    unfold innerCircle SmoothConic.ofCircleQuadrance Sym3.det; dsimp only; ring1
  rw [hNum, hDen]
  have hNegQr : -Q_r ≠ 0 := ExplicitField.neg_ne_zero_of_ne_zero hQr
  apply ExplicitField.eq_of_mul_eq_mul_right hQr
  calc (d ^ 2 - 2 * Q_R - Q_r) / (-Q_r) * Q_r
      = -((d ^ 2 - 2 * Q_R - Q_r) / (-Q_r) * (-Q_r)) := by ring1
    _ = -(d ^ 2 - 2 * Q_R - Q_r) := by rw [ExplicitField.div_mul_cancel _ hNegQr]
    _ = (2 * Q_R - d ^ 2) + Q_r := by ring1
    _ = (2 * Q_R - d ^ 2) / Q_r * Q_r + Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
    _ = ((2 * Q_R - d ^ 2) / Q_r + 1) * Q_r := by ring1

/-- Normalized pencil coefficient `a₃ = Q_R / Q_r` for bicentric circles. -/
theorem bicentric_pencilA3 (Q_R Q_r d : K) (hQR : Q_R ≠ 0) (hQr : Q_r ≠ 0) :
    pencilA3 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = Q_R / Q_r := by
  unfold pencilA3
  have hNum : pencilDelta3 (outerCircle Q_R hQR).mat (innerCircle Q_r hQr d).mat = -Q_R := by
    unfold pencilDelta3 outerCircle SmoothConic.ofCircleQuadrance Sym3.det; dsimp only; ring1
  have hDen : (innerCircle Q_r hQr d).mat.det = -Q_r := by
    unfold innerCircle SmoothConic.ofCircleQuadrance Sym3.det; dsimp only; ring1
  rw [hNum, hDen]
  have hNegQr : -Q_r ≠ 0 := ExplicitField.neg_ne_zero_of_ne_zero hQr
  apply ExplicitField.eq_of_mul_eq_mul_right hQr
  calc (-Q_R) / (-Q_r) * Q_r = -((-Q_R) / (-Q_r) * (-Q_r)) := by ring1
    _ = -(-Q_R) := by rw [ExplicitField.div_mul_cancel _ hNegQr]
    _ = Q_R := by ring1
    _ = Q_R / Q_r * Q_r := (ExplicitField.div_mul_cancel _ hQr).symm

/-- Exact discriminant formula for a bicentric pencil:
`Q_r⁶ * cubicDisc = Q_R² * d⁴ * ((d² - Q_R - Q_r)² - 4 Q_R Q_r)`. -/
theorem bicentric_cubicDisc_mul (Q_R Q_r d : K) (hQR : Q_R ≠ 0) (hQr : Q_r ≠ 0) :
    Q_r ^ 6 * cubicDisc
        (pencilA2 (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
        (pencilA1 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) *
          pencilA3 (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
        (pencilA3 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) ^ 2) =
      Q_R ^ 2 * d ^ 4 * ((d ^ 2 - Q_R - Q_r) ^ 2 - 4 * Q_R * Q_r) := by
  rw [bicentric_pencilA1, bicentric_pencilA2, bicentric_pencilA3]
  set x := Q_R / Q_r
  set y := d ^ 2 / Q_r
  have hx : x * Q_r = Q_R := ExplicitField.div_mul_cancel _ hQr
  have hy : y * Q_r = d ^ 2 := ExplicitField.div_mul_cancel _ hQr
  have h1 : (Q_R - d ^ 2) / Q_r + 2 = x - y + 2 := by
    apply ExplicitField.eq_of_mul_eq_mul_right hQr
    calc ((Q_R - d ^ 2) / Q_r + 2) * Q_r = (Q_R - d ^ 2) / Q_r * Q_r + 2 * Q_r := by ring1
      _ = Q_R - d ^ 2 + 2 * Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
      _ = x * Q_r - y * Q_r + 2 * Q_r := by rw [hx, hy]
      _ = (x - y + 2) * Q_r := by ring1
  have h2 : (2 * Q_R - d ^ 2) / Q_r + 1 = 2 * x - y + 1 := by
    apply ExplicitField.eq_of_mul_eq_mul_right hQr
    calc ((2 * Q_R - d ^ 2) / Q_r + 1) * Q_r = (2 * Q_R - d ^ 2) / Q_r * Q_r + Q_r := by ring1
      _ = 2 * Q_R - d ^ 2 + Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
      _ = 2 * (x * Q_r) - y * Q_r + Q_r := by rw [hx, hy]
      _ = (2 * x - y + 1) * Q_r := by ring1
  rw [h1, h2]
  have hDiscXY : cubicDisc (2 * x - y + 1) ((x - y + 2) * x) (x ^ 2) =
      x ^ 2 * y ^ 2 * ((y - x - 1) ^ 2 - 4 * x) := by
    unfold cubicDisc; ring1
  rw [hDiscXY]
  calc Q_r ^ 6 * (x ^ 2 * y ^ 2 * ((y - x - 1) ^ 2 - 4 * x))
      = (x * Q_r) ^ 2 * (y * Q_r) ^ 2 * ((y * Q_r - x * Q_r - Q_r) ^ 2 - 4 * (x * Q_r) * Q_r) := by
          ring1
    _ = Q_R ^ 2 * (d ^ 2) ^ 2 * ((d ^ 2 - Q_R - Q_r) ^ 2 - 4 * Q_R * Q_r) := by rw [hx, hy]
    _ = Q_R ^ 2 * d ^ 4 * ((d ^ 2 - Q_R - Q_r) ^ 2 - 4 * Q_R * Q_r) := by ring1

/-- Exact smoothness characterization for bicentric circles: the pencil is smooth iff the circles
are non-concentric (`d ≠ 0`) and non-tangent (`(d² - Q_R - Q_r)² ≠ 4 Q_R Q_r`). -/
theorem bicentric_pencilSmooth_iff (Q_R Q_r d : K) (hQR : Q_R ≠ 0) (hQr : Q_r ≠ 0) :
    PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d) ↔
      d ≠ 0 ∧ (d ^ 2 - Q_R - Q_r) ^ 2 ≠ 4 * Q_R * Q_r := by
  have hMul := bicentric_cubicDisc_mul Q_R Q_r d hQR hQr
  have hQr6 : Q_r ^ 6 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hQr 6
  have hQR2 : Q_R ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hQR
  unfold PencilSmooth
  constructor
  · intro hSm
    have hRHS : Q_R ^ 2 * d ^ 4 * ((d ^ 2 - Q_R - Q_r) ^ 2 - 4 * Q_R * Q_r) ≠ 0 := by
      rw [← hMul]; exact ExplicitField.mul_ne_zero hQr6 hSm
    refine ⟨fun hd0 => hRHS (by rw [hd0]; ring1), fun hTan => hRHS (by rw [hTan]; ring1)⟩
  · rintro ⟨hdNe, hTanNe⟩ hDisc0
    rw [hDisc0, mul_zero] at hMul
    have hd4 : d ^ 4 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hdNe 4
    have hSubNe : (d ^ 2 - Q_R - Q_r) ^ 2 - 4 * Q_R * Q_r ≠ 0 :=
      ExplicitField.sub_ne_zero_of_ne hTanNe
    exact ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero hQR2 hd4) hSubNe hMul.symm

/-! ## Euler's Theorem (`n = 3`) and Fuss's Theorems (`n = 4, 5, 6`) -/

/-- **Euler's Triangle Criterion (`n = 3`)**: for any smooth bicentric circle pair,
`ponceletDivPoly ... 3 = 0 ↔ (Q_R - d²)² = 4 Q_R Q_r`. -/
theorem euler_bicentric_divPoly_iff {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 3 = 0 ↔
      (Q_R - d ^ 2) ^ 2 = 4 * Q_R * Q_r := by
  refine Iff.trans (ponceletDivPoly_three_eq_zero_iff (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm) ?_
  rw [bicentric_pencilA1, bicentric_pencilA2]
  have hQr2 : Q_r ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hQr
  have hDiff : (((2 * Q_R - d ^ 2) / Q_r + 1) * 4 - ((Q_R - d ^ 2) / Q_r + 2) ^ 2) * Q_r ^ 2 =
      4 * Q_R * Q_r - (Q_R - d ^ 2) ^ 2 := by
    calc (((2 * Q_R - d ^ 2) / Q_r + 1) * 4 - ((Q_R - d ^ 2) / Q_r + 2) ^ 2) * Q_r ^ 2
        = 4 * ((2 * Q_R - d ^ 2) / Q_r * Q_r) * Q_r + 4 * Q_r ^ 2 -
          ((Q_R - d ^ 2) / Q_r * Q_r + 2 * Q_r) ^ 2 := by ring1
      _ = 4 * (2 * Q_R - d ^ 2) * Q_r + 4 * Q_r ^ 2 - (Q_R - d ^ 2 + 2 * Q_r) ^ 2 := by
            rw [ExplicitField.div_mul_cancel _ hQr, ExplicitField.div_mul_cancel _ hQr]
      _ = 4 * Q_R * Q_r - (Q_R - d ^ 2) ^ 2 := by ring1
  constructor
  · intro hEq
    have h0 : 4 * Q_R * Q_r - (Q_R - d ^ 2) ^ 2 = 0 := by
      rw [← hDiff]
      have hSub : ((2 * Q_R - d ^ 2) / Q_r + 1) * 4 - ((Q_R - d ^ 2) / Q_r + 2) ^ 2 = 0 := by
        calc _ = 4 * ((2 * Q_R - d ^ 2) / Q_r + 1) - ((Q_R - d ^ 2) / Q_r + 2) ^ 2 := by ring1
          _ = 0 := by rw [hEq]; ring1
      rw [hSub]; ring1
    calc (Q_R - d ^ 2) ^ 2 = 4 * Q_R * Q_r - (4 * Q_R * Q_r - (Q_R - d ^ 2) ^ 2) := by ring1
      _ = 4 * Q_R * Q_r - 0 := by rw [h0]
      _ = 4 * Q_R * Q_r := by ring1
  · intro hEq
    have h0 : (((2 * Q_R - d ^ 2) / Q_r + 1) * 4 - ((Q_R - d ^ 2) / Q_r + 2) ^ 2) * Q_r ^ 2 = 0 := by
      rw [hDiff, hEq]; ring1
    have hSub := ExplicitField.eq_zero_of_mul_eq_zero_right hQr2 h0
    calc 4 * ((2 * Q_R - d ^ 2) / Q_r + 1)
        = (((2 * Q_R - d ^ 2) / Q_r + 1) * 4 - ((Q_R - d ^ 2) / Q_r + 2) ^ 2) +
            ((Q_R - d ^ 2) / Q_r + 2) ^ 2 := by ring1
      _ = 0 + ((Q_R - d ^ 2) / Q_r + 2) ^ 2 := by rw [hSub]
      _ = ((Q_R - d ^ 2) / Q_r + 2) ^ 2 := by ring1

/-- **Euler–Chapple–Poncelet Bicentric Triangle Porism (`n = 3`)**:
any starting flag `q` on a smooth bicentric circle pair closes into a bicentric triangle in 3 steps
iff `(Q_R - d²)² = 4 Q_R Q_r`. -/
theorem euler_bicentric_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
    (q : PonceletFlag (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    (q.iterateStep hTwo 3).Eq q ↔ (Q_R - d ^ 2) ^ 2 = 4 * Q_R * Q_r :=
  Iff.trans (poncelet_closure_iff_divPoly hTwo hSm q 3)
    (euler_bicentric_divPoly_iff hSm)

/-- **Fuss's Quadrilateral Criterion (`n = 4`, full factored form)**:
`ponceletDivPoly ... 4 = 0 ↔ (Q_R - d²) * ((Q_R - d²)² - 2 Q_r (Q_R + d²)) = 0`. -/
theorem fuss4_bicentric_divPoly_iff (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 4 = 0 ↔
      (Q_R - d ^ 2) * ((Q_R - d ^ 2) ^ 2 - 2 * Q_r * (Q_R + d ^ 2)) = 0 := by
  refine Iff.trans (ponceletDivPoly_four_eq_zero_iff hTwo (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm) ?_
  rw [bicentric_pencilA1, bicentric_pencilA2, bicentric_pencilA3]
  have hQr3 : Q_r ^ 3 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hQr 3
  set a1 := (Q_R - d ^ 2) / Q_r + 2
  set a2 := (2 * Q_R - d ^ 2) / Q_r + 1
  set a3 := Q_R / Q_r
  have ha1 : a1 * Q_r = Q_R - d ^ 2 + 2 * Q_r := by
    dsimp only [a1]; calc ((Q_R - d ^ 2) / Q_r + 2) * Q_r = (Q_R - d ^ 2) / Q_r * Q_r + 2 * Q_r := by ring1
      _ = Q_R - d ^ 2 + 2 * Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
  have ha2 : a2 * Q_r = 2 * Q_R - d ^ 2 + Q_r := by
    dsimp only [a2]; calc ((2 * Q_R - d ^ 2) / Q_r + 1) * Q_r = (2 * Q_R - d ^ 2) / Q_r * Q_r + Q_r := by ring1
      _ = 2 * Q_R - d ^ 2 + Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
  have ha3 : a3 * Q_r = Q_R := ExplicitField.div_mul_cancel _ hQr
  have hMul : (8 * a3 - 4 * a1 * a2 + a1 ^ 3) * Q_r ^ 3 =
      (Q_R - d ^ 2) * ((Q_R - d ^ 2) ^ 2 - 2 * Q_r * (Q_R + d ^ 2)) := by
    calc (8 * a3 - 4 * a1 * a2 + a1 ^ 3) * Q_r ^ 3
        = 8 * (a3 * Q_r) * Q_r ^ 2 - 4 * (a1 * Q_r) * (a2 * Q_r) * Q_r + (a1 * Q_r) ^ 3 := by ring1
      _ = 8 * Q_R * Q_r ^ 2 - 4 * (Q_R - d ^ 2 + 2 * Q_r) * (2 * Q_R - d ^ 2 + Q_r) * Q_r +
            (Q_R - d ^ 2 + 2 * Q_r) ^ 3 := by rw [ha1, ha2, ha3]
      _ = (Q_R - d ^ 2) * ((Q_R - d ^ 2) ^ 2 - 2 * Q_r * (Q_R + d ^ 2)) := by ring1
  constructor
  · intro h0; rw [← hMul, h0, zero_mul]
  · intro h0; exact ExplicitField.eq_zero_of_mul_eq_zero_right hQr3 (hMul.trans h0)

/-- **Unconditional Fuss 1794 Bicentric Quadrilateral Porism (`n = 4`, no `Q_R ≠ d²` hypothesis)**:
for ANY smooth bicentric circle pair and ANY flag `q`,
`(q.iterateStep hTwo 4).Eq q ↔ Q_R = d² ∨ (Q_R - d²)² = 2 Q_r (Q_R + d²)`. -/
theorem fuss4_bicentric_porism_unconditional [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
    (q : PonceletFlag (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    (q.iterateStep hTwo 4).Eq q ↔
      Q_R = d ^ 2 ∨ (Q_R - d ^ 2) ^ 2 = 2 * Q_r * (Q_R + d ^ 2) := by
  refine Iff.trans (poncelet_closure_iff_divPoly hTwo hSm q 4) ?_
  refine Iff.trans (fuss4_bicentric_divPoly_iff hTwo hSm) ?_
  constructor
  · intro h0
    by_cases hEq : Q_R = d ^ 2
    · exact Or.inl hEq
    · right
      have hFac := ExplicitField.eq_zero_of_mul_eq_zero_left
        (ExplicitField.sub_ne_zero_of_ne hEq) h0
      calc (Q_R - d ^ 2) ^ 2 = ((Q_R - d ^ 2) ^ 2 - 2 * Q_r * (Q_R + d ^ 2)) +
              2 * Q_r * (Q_R + d ^ 2) := by ring1
        _ = 0 + 2 * Q_r * (Q_R + d ^ 2) := by rw [hFac]
        _ = 2 * Q_r * (Q_R + d ^ 2) := by ring1
  · rintro (hEq | hEq)
    · rw [hEq]; ring1
    · rw [hEq]; ring1

/-- **Fuss's 1794 Bicentric Quadrilateral Porism (`n = 4`)**:
when the inner center does not lie on the outer circle (`Q_R ≠ d²`, e.g. nested circles),
any flag `q` closes in 4 steps iff `(Q_R - d²)² = 2 Q_r (Q_R + d²)`. -/
theorem fuss4_bicentric_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
    (hNe : Q_R ≠ d ^ 2)
    (q : PonceletFlag (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    (q.iterateStep hTwo 4).Eq q ↔ (Q_R - d ^ 2) ^ 2 = 2 * Q_r * (Q_R + d ^ 2) := by
  refine Iff.trans (fuss4_bicentric_porism_unconditional hTwo hSm q) ?_
  exact ⟨fun h => h.elim (fun hEq => False.elim (hNe hEq)) id, Or.inr⟩

/-- Exact homogeneous degree-6 Fuss pentagon polynomial (`n = 5`) in `(S = Q_R - Q_d, Q_r, Q_d)`. -/
@[expose] def fuss5Poly (Q_R Q_r Q_d : K) : K :=
  let S := Q_R - Q_d
  S ^ 6 - 12 * Q_r * S ^ 5 + 16 * Q_r ^ 2 * S ^ 4 - 12 * Q_r * Q_d * S ^ 4 +
    64 * Q_r ^ 2 * Q_d * S ^ 3 + 48 * Q_r ^ 2 * Q_d ^ 2 * S ^ 2 -
    64 * Q_r ^ 3 * Q_d ^ 2 * S - 64 * Q_r ^ 3 * Q_d ^ 3

/-- Exact Fuss hexagon factor (`n = 6`, convex bicentric 6-gon branch) in `(S = Q_R - Q_d, Q_r, Q_d)`. -/
@[expose] def fuss6Factor (Q_R Q_r Q_d : K) : K :=
  let S := Q_R - Q_d
  3 * S ^ 4 - 4 * Q_r * S ^ 3 - 8 * Q_r * Q_d * S ^ 2 -
    16 * Q_r ^ 2 * Q_d * S - 16 * Q_r ^ 2 * Q_d ^ 2

/-- Denominator-cleared polynomial identity for `ψ̃₅` on a bicentric circle pair. -/
private theorem bicentric_psi5_identity (x y : K) :
    let b2 := 2 * x - y + 1
    let b4 := (x - y + 2) * x
    let b6 := x ^ 2
    let p3 := 4 * b6 * b2 - b4 ^ 2
    let p4 := 2 * b4 * p3 - 16 * b6 ^ 2
    (4 * b6) ^ 2 * p4 - p3 ^ 3 =
      x ^ 6 * ((x - y) ^ 6 - 12 * (x - y) ^ 5 + 16 * (x - y) ^ 4 - 12 * y * (x - y) ^ 4 +
        64 * y * (x - y) ^ 3 + 48 * y ^ 2 * (x - y) ^ 2 - 64 * y ^ 2 * (x - y) - 64 * y ^ 3) := by
  dsimp only; ring1

/-- Denominator-cleared polynomial identity for `ψ̃₅ - ψ̃₄²` (the `n = 6` cofactor) on a bicentric
circle pair. -/
private theorem bicentric_psi6_cofactor_identity (x y : K) :
    let b2 := 2 * x - y + 1
    let b4 := (x - y + 2) * x
    let b6 := x ^ 2
    let p3 := 4 * b6 * b2 - b4 ^ 2
    let p4 := 2 * b4 * p3 - 16 * b6 ^ 2
    let p5 := (4 * b6) ^ 2 * p4 - p3 ^ 3
    p5 - p4 ^ 2 =
      -(x ^ 6) * ((x - y) ^ 2 - 4 * y) *
        (3 * (x - y) ^ 4 - 4 * (x - y) ^ 3 - 8 * y * (x - y) ^ 2 - 16 * y * (x - y) - 16 * y ^ 2) := by
  dsimp only; ring1

/-- Helper: exact evaluation of `divPolyReduced E 0 5` on any Weierstrass curve `E`. -/
private theorem divPolyReduced_five_at_zero (E : WeierstrassCurve K) :
    divPolyReduced E 0 5 =
      (4 * E.b6) ^ 2 * (2 * E.b4 * (4 * E.b6 * E.b2 - E.b4 ^ 2) - 16 * E.b6 ^ 2) -
        (4 * E.b6 * E.b2 - E.b4 ^ 2) ^ 3 := by
  have h5 := divPolyReduced_odd_even E 0 (m := 2) (by omega0) rfl
  change divPolyReduced E 0 5 = _ at h5
  rw [h5, divPolyReduced_two, divPolyReduced_one, divPolyReduced_four, divPolyReduced_three_expanded]
  unfold WeierstrassCurve.evalCubic WeierstrassCurve.evalDeriv
  ring1

/-- Helper: exact evaluation of `divPolyReduced E 0 6` on any Weierstrass curve `E`. -/
private theorem divPolyReduced_six_at_zero (E : WeierstrassCurve K) :
    divPolyReduced E 0 6 =
      divPolyReduced E 0 3 * (divPolyReduced E 0 5 - (divPolyReduced E 0 4) ^ 2) := by
  have h6 := divPolyReduced_even E 0 (m := 3) (by omega0)
  change divPolyReduced E 0 6 = _ at h6
  rw [h6, divPolyReduced_two, divPolyReduced_one]
  ring1

/-- **Fuss's Pentagon Criterion (`n = 5`)**: for any smooth bicentric circle pair,
`ponceletDivPoly ... 5 = 0 ↔ fuss5Poly Q_R Q_r (d²) = 0`. -/
theorem fuss5_bicentric_divPoly_iff {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 5 = 0 ↔
      fuss5Poly Q_R Q_r (d ^ 2) = 0 := by
  set x := Q_R / Q_r
  set y := d ^ 2 / Q_r
  have hx : x * Q_r = Q_R := ExplicitField.div_mul_cancel _ hQr
  have hy : y * Q_r = d ^ 2 := ExplicitField.div_mul_cancel _ hQr
  have ha1 : pencilA1 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = x - y + 2 := by
    rw [bicentric_pencilA1]; apply ExplicitField.eq_of_mul_eq_mul_right hQr
    calc ((Q_R - d ^ 2) / Q_r + 2) * Q_r = (Q_R - d ^ 2) / Q_r * Q_r + 2 * Q_r := by ring1
      _ = Q_R - d ^ 2 + 2 * Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
      _ = x * Q_r - y * Q_r + 2 * Q_r := by rw [hx, hy]
      _ = (x - y + 2) * Q_r := by ring1
  have ha2 : pencilA2 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = 2 * x - y + 1 := by
    rw [bicentric_pencilA2]; apply ExplicitField.eq_of_mul_eq_mul_right hQr
    calc ((2 * Q_R - d ^ 2) / Q_r + 1) * Q_r = (2 * Q_R - d ^ 2) / Q_r * Q_r + Q_r := by ring1
      _ = 2 * Q_R - d ^ 2 + Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
      _ = 2 * (x * Q_r) - y * Q_r + Q_r := by rw [hx, hy]
      _ = (2 * x - y + 1) * Q_r := by ring1
  have ha3 : pencilA3 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = x :=
    bicentric_pencilA3 Q_R Q_r d hQR hQr
  have hPsi5 : ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 5 =
      x ^ 6 * ((x - y) ^ 6 - 12 * (x - y) ^ 5 + 16 * (x - y) ^ 4 - 12 * y * (x - y) ^ 4 +
        64 * y * (x - y) ^ 3 + 48 * y ^ 2 * (x - y) ^ 2 - 64 * y ^ 2 * (x - y) - 64 * y ^ 3) := by
    unfold ponceletDivPoly pencilPoint divPoly
    dsimp only
    rw [divPolyReduced_five_at_zero]
    unfold pencilCurve; dsimp only
    rw [ha1, ha2, ha3]
    exact bicentric_psi5_identity x y
  have hHomog : Q_r ^ 6 * ((x - y) ^ 6 - 12 * (x - y) ^ 5 + 16 * (x - y) ^ 4 - 12 * y * (x - y) ^ 4 +
        64 * y * (x - y) ^ 3 + 48 * y ^ 2 * (x - y) ^ 2 - 64 * y ^ 2 * (x - y) - 64 * y ^ 3) =
      fuss5Poly Q_R Q_r (d ^ 2) := by
    unfold fuss5Poly
    calc Q_r ^ 6 * ((x - y) ^ 6 - 12 * (x - y) ^ 5 + 16 * (x - y) ^ 4 - 12 * y * (x - y) ^ 4 +
            64 * y * (x - y) ^ 3 + 48 * y ^ 2 * (x - y) ^ 2 - 64 * y ^ 2 * (x - y) - 64 * y ^ 3)
        = (x * Q_r - y * Q_r) ^ 6 - 12 * Q_r * (x * Q_r - y * Q_r) ^ 5 +
          16 * Q_r ^ 2 * (x * Q_r - y * Q_r) ^ 4 - 12 * Q_r * (y * Q_r) * (x * Q_r - y * Q_r) ^ 4 +
          64 * Q_r ^ 2 * (y * Q_r) * (x * Q_r - y * Q_r) ^ 3 +
          48 * Q_r ^ 2 * (y * Q_r) ^ 2 * (x * Q_r - y * Q_r) ^ 2 -
          64 * Q_r ^ 3 * (y * Q_r) ^ 2 * (x * Q_r - y * Q_r) - 64 * Q_r ^ 3 * (y * Q_r) ^ 3 := by ring1
      _ = _ := by rw [hx, hy]
  have hx6 : x ^ 6 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.div_ne_zero hQR hQr) 6
  have hQr6 : Q_r ^ 6 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hQr 6
  rw [hPsi5]
  constructor
  · intro h0
    have hMid := ExplicitField.eq_zero_of_mul_eq_zero_left hx6 h0
    rw [← hHomog, hMid, mul_zero]
  · intro h0
    rw [← hHomog] at h0
    have hMid := ExplicitField.eq_zero_of_mul_eq_zero_left hQr6 h0
    rw [hMid, mul_zero]

/-- **Fuss's Bicentric Pentagon Porism (`n = 5`)**. -/
theorem fuss5_bicentric_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
    (q : PonceletFlag (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    (q.iterateStep hTwo 5).Eq q ↔ fuss5Poly Q_R Q_r (d ^ 2) = 0 :=
  Iff.trans (poncelet_closure_iff_divPoly hTwo hSm q 5)
    (fuss5_bicentric_divPoly_iff hSm)

/-- **Fuss's Hexagon Criterion (`n = 6`, completely factored)**:
a smooth bicentric circle pair closes at step 6 iff it already closes at step 3 (Euler triangle),
or satisfies `(Q_R - d²)² = 4 Q_r d²`, or satisfies Fuss's convex hexagon law
`fuss6Factor Q_R Q_r (d²) = 0`. -/
theorem fuss6_bicentric_divPoly_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 6 = 0 ↔
      (Q_R - d ^ 2) ^ 2 = 4 * Q_R * Q_r ∨
        (Q_R - d ^ 2) ^ 2 = 4 * Q_r * d ^ 2 ∨
        fuss6Factor Q_R Q_r (d ^ 2) = 0 := by
  set x := Q_R / Q_r
  set y := d ^ 2 / Q_r
  have hx : x * Q_r = Q_R := ExplicitField.div_mul_cancel _ hQr
  have hy : y * Q_r = d ^ 2 := ExplicitField.div_mul_cancel _ hQr
  have ha1 : pencilA1 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = x - y + 2 := by
    rw [bicentric_pencilA1]; apply ExplicitField.eq_of_mul_eq_mul_right hQr
    calc ((Q_R - d ^ 2) / Q_r + 2) * Q_r = (Q_R - d ^ 2) / Q_r * Q_r + 2 * Q_r := by ring1
      _ = Q_R - d ^ 2 + 2 * Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
      _ = x * Q_r - y * Q_r + 2 * Q_r := by rw [hx, hy]
      _ = (x - y + 2) * Q_r := by ring1
  have ha2 : pencilA2 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = 2 * x - y + 1 := by
    rw [bicentric_pencilA2]; apply ExplicitField.eq_of_mul_eq_mul_right hQr
    calc ((2 * Q_R - d ^ 2) / Q_r + 1) * Q_r = (2 * Q_R - d ^ 2) / Q_r * Q_r + Q_r := by ring1
      _ = 2 * Q_R - d ^ 2 + Q_r := by rw [ExplicitField.div_mul_cancel _ hQr]
      _ = 2 * (x * Q_r) - y * Q_r + Q_r := by rw [hx, hy]
      _ = (2 * x - y + 1) * Q_r := by ring1
  have ha3 : pencilA3 (outerCircle Q_R hQR) (innerCircle Q_r hQr d) = x :=
    bicentric_pencilA3 Q_R Q_r d hQR hQr
  have hPsi6 : ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 6 =
      (2 * x) * ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 3 *
        (-(x ^ 6) * ((x - y) ^ 2 - 4 * y) *
          (3 * (x - y) ^ 4 - 4 * (x - y) ^ 3 - 8 * y * (x - y) ^ 2 -
            16 * y * (x - y) - 16 * y ^ 2)) := by
    unfold ponceletDivPoly pencilPoint divPoly
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right (by decide : ¬ 3 % 2 = 0),
      divPolyReduced_six_at_zero, divPolyReduced_five_at_zero,
      divPolyReduced_four, divPolyReduced_three_expanded]
    unfold pencilCurve WeierstrassCurve.evalCubic WeierstrassCurve.evalDeriv
    dsimp only
    rw [ha1, ha2, ha3]
    have hId := bicentric_psi6_cofactor_identity x y
    dsimp only at hId
    rw [← hId]
    ring1
  have h2x : 2 * x ≠ 0 := ExplicitField.mul_ne_zero hTwo (ExplicitField.div_ne_zero hQR hQr)
  have hNegX6 : -(x ^ 6) ≠ 0 :=
    ExplicitField.neg_ne_zero_of_ne_zero
      (ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.div_ne_zero hQR hQr) 6)
  have hFacA : Q_r ^ 2 * ((x - y) ^ 2 - 4 * y) = (Q_R - d ^ 2) ^ 2 - 4 * Q_r * d ^ 2 := by
    calc Q_r ^ 2 * ((x - y) ^ 2 - 4 * y) = (x * Q_r - y * Q_r) ^ 2 - 4 * Q_r * (y * Q_r) := by ring1
      _ = (Q_R - d ^ 2) ^ 2 - 4 * Q_r * d ^ 2 := by rw [hx, hy]
  have hFacB : Q_r ^ 4 * (3 * (x - y) ^ 4 - 4 * (x - y) ^ 3 - 8 * y * (x - y) ^ 2 -
        16 * y * (x - y) - 16 * y ^ 2) = fuss6Factor Q_R Q_r (d ^ 2) := by
    unfold fuss6Factor
    calc Q_r ^ 4 * (3 * (x - y) ^ 4 - 4 * (x - y) ^ 3 - 8 * y * (x - y) ^ 2 -
            16 * y * (x - y) - 16 * y ^ 2)
        = 3 * (x * Q_r - y * Q_r) ^ 4 - 4 * Q_r * (x * Q_r - y * Q_r) ^ 3 -
          8 * Q_r * (y * Q_r) * (x * Q_r - y * Q_r) ^ 2 -
          16 * Q_r ^ 2 * (y * Q_r) * (x * Q_r - y * Q_r) -
          16 * Q_r ^ 2 * (y * Q_r) ^ 2 := by ring1
      _ = _ := by rw [hx, hy]
  have hQr2 : Q_r ^ 2 ≠ 0 := ExplicitField.square_nonzero_of_nonzero hQr
  have hQr4 : Q_r ^ 4 ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero hQr 4
  rw [hPsi6]
  constructor
  · intro h0
    by_cases h3 : ponceletDivPoly (outerCircle Q_R hQR) (innerCircle Q_r hQr d) hSm 3 = 0
    · exact Or.inl ((euler_bicentric_divPoly_iff hSm).mp h3)
    · have hRest := ExplicitField.eq_zero_of_mul_eq_zero_left (ExplicitField.mul_ne_zero h2x h3) h0
      have hRest2 : ((x - y) ^ 2 - 4 * y) *
          (3 * (x - y) ^ 4 - 4 * (x - y) ^ 3 - 8 * y * (x - y) ^ 2 -
            16 * y * (x - y) - 16 * y ^ 2) = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hNegX6
        calc -(x ^ 6) * (((x - y) ^ 2 - 4 * y) * _)
            = -(x ^ 6) * ((x - y) ^ 2 - 4 * y) * _ := by ring1
          _ = 0 := hRest
      by_cases hA : (x - y) ^ 2 - 4 * y = 0
      · right; left
        have hA0 : (Q_R - d ^ 2) ^ 2 - 4 * Q_r * d ^ 2 = 0 := by rw [← hFacA, hA, mul_zero]
        calc (Q_R - d ^ 2) ^ 2 = ((Q_R - d ^ 2) ^ 2 - 4 * Q_r * d ^ 2) + 4 * Q_r * d ^ 2 := by ring1
          _ = 0 + 4 * Q_r * d ^ 2 := by rw [hA0]
          _ = 4 * Q_r * d ^ 2 := by ring1
      · right; right
        have hB := ExplicitField.eq_zero_of_mul_eq_zero_left hA hRest2
        rw [← hFacB, hB, mul_zero]
  · rintro (hE | hA | hB)
    · rw [(euler_bicentric_divPoly_iff hSm).mpr hE]; ring1
    · have hA0 : (x - y) ^ 2 - 4 * y = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hQr2
        rw [hFacA, hA]; ring1
      rw [hA0]; ring1
    · have hB0 : 3 * (x - y) ^ 4 - 4 * (x - y) ^ 3 - 8 * y * (x - y) ^ 2 -
          16 * y * (x - y) - 16 * y ^ 2 = 0 := by
        apply ExplicitField.eq_zero_of_mul_eq_zero_left hQr4
        rw [hFacB, hB]
      rw [hB0]; ring1

/-- **Fuss's Bicentric Hexagon Porism (`n = 6`)**. -/
theorem fuss6_bicentric_porism [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {Q_R Q_r d : K} {hQR : Q_R ≠ 0} {hQr : Q_r ≠ 0}
    (hSm : PencilSmooth (outerCircle Q_R hQR) (innerCircle Q_r hQr d))
    (q : PonceletFlag (outerCircle Q_R hQR) (innerCircle Q_r hQr d)) :
    (q.iterateStep hTwo 6).Eq q ↔
      (Q_R - d ^ 2) ^ 2 = 4 * Q_R * Q_r ∨
        (Q_R - d ^ 2) ^ 2 = 4 * Q_r * d ^ 2 ∨
        fuss6Factor Q_R Q_r (d ^ 2) = 0 :=
  Iff.trans (poncelet_closure_iff_divPoly hTwo hSm q 6)
    (fuss6_bicentric_divPoly_iff hTwo hSm)

end

end Purelib.Geometry.Poncelet
