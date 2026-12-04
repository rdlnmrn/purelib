# Constructive Poncelet polygon closure

The [Poncelet facade](../Purelib/Geometry/Poncelet.lean) and the companion
[elliptic-curve facade](../Purelib/Curves/Elliptic.lean) provide a purely
algebraic, executable, zero-axiom formalization of Poncelet's Closure Theorem
over an arbitrary explicit field `K` with `(2 : K) ≠ 0` (including `ℚ`,
quadratic extensions such as `ℚ(√2)`, and odd prime finite fields `𝔽_p`).
Every construction avoids `propext`, `Classical.choice`, `Quot.sound`,
`Quot`/`Quotient`, `noncomputable`, infinite power series, and completed real
or complex numbers.

## Projective plane, branch-free conics, and flags

- **Quotient-free `ℙ²(K)` and duality**:
  [Basic](../Purelib/Geometry/Projective/Plane/Basic.lean) represents points
  `P2Point K` and lines `P2Line K` by displayed nonzero homogeneous triples in
  `K³`, with projective equivalence `ProjEq`, computable boolean equality
  `beq`, cross-product `join` and `meet`, exact duality `incident_dual_iff`,
  and the projective group `PGL3 K`.
- **Smooth conics and dual conics**:
  [Conic](../Purelib/Geometry/Projective/Plane/Conic.lean) represents smooth
  conics `SmoothConic K` by symmetric `3 × 3` matrices `Sym3 K` with nonzero
  determinant (`A.det ≠ 0`), defining point containment `Pᵀ A P = 0`, line
  tangency `ℓᵀ adj(A) ℓ = 0`, the dual conic `C.dual` (`adj(A)`), `PGL₃(K)`
  congruence actions, and field-embedding pushforwards `C.map φ`.
- **Branch-free second intersection and conic parametrization**:
  [Parametrization](../Purelib/Geometry/Projective/Plane/Parametrization.lean)
  defines `otherPoint` via the single branch-free rational formula
  `P' = (Qᵀ A Q) P - 2 (Pᵀ A Q) Q` (involutivity `otherPoint_involutive`,
  uniqueness `otherPoint_unique`, tangency fixed-point characterization
  `otherPoint_fixed_iff`, `PGL₃(K)` and `Embedding` equivariance), together
  with the canonical projective parametrization `ConicParam.ofPoint` sending
  `ℙ¹(K) ≃ C(K)`.
- **Poncelet flags and involutions**:
  [Flags](../Purelib/Geometry/Poncelet/Flags.lean) defines `PonceletFlag C D`
  (`P ∈ C`, `ℓ` tangent to `D`, `P ∈ ℓ`), the vertex-swap involution
  `sigma1`, the tangent-swap involution `sigma2`, the Poncelet step
  `step = sigma2 ∘ sigma1`, `iterateStep`, `PGL₃(K)` and `Embedding`
  equivariance, and constructive flag initialization `ofPointAndSqrt` from any
  `P ∈ C` and square root of the tangent discriminant `δ(P) = -det(B) · B(P)`.

## 3-parameter Weierstrass elliptic curves and division polynomials

- **3-parameter Weierstrass model**:
  [Weierstrass](../Purelib/Curves/Elliptic/Weierstrass.lean),
  [GroupLaw](../Purelib/Curves/Elliptic/GroupLaw.lean), and
  [Associativity](../Purelib/Curves/Elliptic/Associativity.lean) formalize
  smooth elliptic curves `y² = x³ + b₂ x² + b₄ x + b₆` (`cubicDisc ≠ 0`) over
  any explicit field with `(2 : K) ≠ 0` (including characteristic 3), with
  chord-and-tangent addition, negation, `nsmul`, a direct algebraic proof
  of `Point.add_assoc`, and minimal-order torsion divisibility
  `Point.nsmul_eq_zero_iff_dvd_of_minimal`.
- **Isomorphisms and embeddings**:
  [Isomorphism](../Purelib/Curves/Elliptic/Isomorphism.lean) proves group
  homomorphism laws for curve scalings `Point.scale` and arbitrary field
  embeddings `Point.map φ`.
- **Exact division polynomials**:
  [DivisionPoly](../Purelib/Curves/Elliptic/DivisionPoly.lean) computes
  `divPoly E P n` by the finite bilinear Weierstrass recurrence (zero power
  series, zero matrices) and proves the unconditional torsion characterization
  `nsmul_eq_zero_iff_divPoly_eq_zero : n • P = .zero ↔ divPoly E P n = 0` for
  all `n : Nat`, together with negation parity `divPoly_neg` and divisibility
  closure `divPoly_eq_zero_of_dvd`.
- **Finite `mod t^{2n}` Cayley–Hankel equivalence**:
  [CayleyHankel](../Purelib/Curves/Elliptic/CayleyHankel.lean) computes the
  truncated Hensel square-root polynomial `henselSqrtPoly a₁ a₂ a₃ N`
  satisfying `t^N ∣ (s_N(t)² - (1 + a₁ t + a₂ t² + a₃ t³))` in `K[t]`, defines
  Cayley's Hankel determinant `cayleyDet a₁ a₂ a₃ n` via
  `Determinant.Laplace.scalarDeterminant` (without requiring `DecidableEq K`),
  proves field-embedding invariance `cayleyDet_map`, and proves
  `nsmul_eq_zero_iff_cayleyDet_eq_zero` for every `n ≥ 3` without infinite
  series.

## Biquadratic isomorphism, Poncelet's porism, and closure criteria

- **Pencil cubic and `E_pencil`**:
  [PencilCubic](../Purelib/Geometry/Poncelet/PencilCubic.lean) extracts the
  normalized pencil cubic `det(t A + B) / det(B) = 1 + a₁ t + a₂ t² + a₃ t³`,
  defines `PencilSmooth C D`, `pencilCurve C D hSm`, and `pencilPoint C D hSm`
  (`(0, a₃)`), and proves `PGL₃(K)` and `Embedding` invariance.
- **Biquadratic reduction and porism**:
  [Biquadratic](../Purelib/Geometry/Poncelet/Biquadratic.lean) and
  [Porism](../Purelib/Geometry/Poncelet/Porism.lean) align any flag-anchored
  `(2, 2)` biquadratic into a 6-parameter chart `BiqChart K`, construct the
  exact birational bijection `toElliptic` onto the scaled Weierstrass curve in
  both the generic (`a₀ ≠ 0`) and inflection (`a₀ = 0`) branches, prove the
  translation law `toElliptic (step f) = toElliptic f + Q₁`, and deduce:
  - `poncelet_closure_iff_pencil_torsion`:
    `(q.iterateStep hTwo n).Eq q ↔ Point.nsmul n (pencilPoint C D hSm) = .zero`;
  - `poncelet_porism`, `poncelet_minimal_period_porism`, and
    `poncelet_closure_iff_dvd_of_minimal`: closure and minimal period `d` are
    independent of the starting flag, and every closing period satisfies
    `(q.iterateStep hTwo n).Eq q ↔ d ∣ n`;
  - `poncelet_porism_extension`, `poncelet_minimal_period_porism_extension`,
    and `poncelet_porism_from_point_and_sqrt`: invariance across arbitrary
    field embeddings `φ : Embedding K L`.
- **Primary division-polynomial criterion, Cayley corollary, and decider**:
  [ClosureCriterion](../Purelib/Geometry/Poncelet/ClosureCriterion.lean) proves
  the primary criterion `poncelet_closure_iff_divPoly` (`ponceletDivPoly = 0`
  for all `n : Nat`, with closed forms for `n = 3, 4` and minimal-period form
  `poncelet_minimal_period_iff_divPoly`), Cayley's 1853 Hankel determinant
  corollary `poncelet_closure_iff_cayleyDet`, `ponceletCayleyDet_map`, and
  `poncelet_minimal_period_iff_cayleyDet` (`n ≥ 3`), and exposes the typed
  decision certificate `ClosureCertificate` (`closed`, `degenerate`,
  `noClosureUpTo`) with executable decider `decideClosure`.

## Classical specializations

- **Quadrance-only bicentric polygons (Euler and Fuss)**:
  [Bicentric](../Purelib/Geometry/Poncelet/Bicentric.lean) parametrizes outer
  and inner circles purely by quadrances `(Q_R, Q_r, d)` without square roots,
  proving `euler_bicentric_porism` (`n = 3`: `(Q_R - d²)² = 4 Q_R Q_r`),
  `fuss4_bicentric_porism_unconditional` and `fuss4_bicentric_porism` (`n = 4`:
  `(Q_R - d²)² = 2 Q_r (Q_R + d²)`), `fuss5_bicentric_porism` (`n = 5`), and
  `fuss6_bicentric_porism` (`n = 6`).
- **Confocal elliptic billiards and Wildberger equal-spread reflection**:
  [Billiards](../Purelib/Geometry/Poncelet/Billiards.lean) parametrizes
  confocal ellipses `x²/a + y²/b = 1` and `x²/(a - λ) + y²/(b - λ) = 1` by
  squared semi-axes, proving Wildberger's rational equal-spread reflection law
  (`confocal_reflection_spread_eq_cross`, `confocal_reflection_spread_eq`
  without requiring normal non-isotropy), the periodic billiard porism
  `billiard_porism`, and the period-3 and period-4 porisms
  (`confocal_billiard_three_porism`, `confocal_billiard_four_porism`,
  `confocal_billiard_four_elliptic_caustic`).
- **Poncelet's General Pencil Theorem and commutativity**:
  [Pencil](../Purelib/Geometry/Poncelet/Pencil.lean) formalizes oriented
  states `PencilState C D`, oriented pencil conics `OrientedPencilConic`, the
  exact elliptic cocycle `pencilDiff`, **Poncelet commutativity**
  `pencilStep_comm` (`T_{P₂} ∘ T_{P₁} ≃ T_{P₁} ∘ T_{P₂}`), generalized
  adjacent-swap, reversal, and cyclic-rotation invariance (`pencilWalk_swap`,
  `pencilWalk_reverse`, `pencilWalk_rotate_closure_iff`), single-conic
  unification (`poncelet_general_pencil_replicate_base`), and **Poncelet's
  General Pencil Closure Theorem** `poncelet_general_pencil_closure` and
  `poncelet_general_pencil_porism` for variable mixed-conic polygons tangent
  to arbitrary lists of conics in a smooth pencil.

## Worked examples and regressions

- [WorkedExamples](../Purelib/Examples/Geometry/Poncelet/WorkedExamples.lean)
  provides kernel-checked rational Euler triangles, rational and `ℚ(√2)` Fuss
  quadrilaterals (for irrational inradius `r = 12/√13`), Fuss `n = 5, 6`
  certificates, rational (`n = 4`) and `ℚ(√2)` (`n = 3, 6`) confocal elliptic
  billiard trajectories with equal-spread reflection, and finite-field
  Cayley-determinant period certificates over `𝔽₅, 𝔽₇, 𝔽₁₁, 𝔽₁₃`.
- Regressions under `TestPurelib/Geometry/Poncelet/` cover projective conics
  and `PGL₃` invariance (`ProjectiveConics`), Weierstrass group laws,
  division polynomials, and Cayley–Hankel determinants (`EllipticGroupLaw`),
  asymmetric conic pairs, both `BiqChart` branches, all `ClosureCertificate`
  outcomes, and general-pencil commutativity (`PorismAndCayley`), bicentric
  polygons, confocal billiards, and `ℚ(√2)` flags (`BicentricAndBilliards`),
  and exhaustive enumeration of all flags in `ℰ(C, D)(𝔽_p)` across
  `𝔽₅, 𝔽₇, 𝔽₁₁, 𝔽₁₃` (`FiniteFieldPoncelet`).
