module

public import Purelib.Calculus.Analytic.Meromorphic
import Purelib.Calculus.Analytic.ComplexVal.CCL
public import Purelib.Approximation.Gaussian.Projective.Chart
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Data.Gaussian.Power
public import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Homogeneous evaluation on an entire meromorphic disk, including its centre. -/

public section
namespace Purelib.Calculus.Analytic.MeromorphicElement

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Rational.Geometric.Search
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Projective
open Purelib.Geometry.Projective.Line (Proj)

/-- Evaluate a meromorphic element as two homogeneous CCL channels throughout its regular disk.

The pole factor remains a coordinate. Only the regular part needs evaluation at the argument. -/
@[expose] def projectiveEval (M : MeromorphicElement) (z : ComplexVal) (ρ : Rational)
    (nonneg : 0 ≤ ρ) (within : ρ < M.radius) (bound : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρ) :
    Purelib.Approximation.Gaussian.Projective.Basic.Pair :=
  ⟨Expression.leaf (M.regular.eval z ρ nonneg within bound).toChannel,
    Expression.leaf (ComplexVal.pow (ComplexVal.sub z (ofGaussian M.center)) M.poleOrder).toChannel⟩

/-- At an ordinary affine point, clearing the pole factor gives exactly the homogeneous numerator channel. -/
def projectiveEval_cleared (M : MeromorphicElement) (z : ComplexVal) (δ : Rational) (positive : 0 < δ)
    (lower : NormGe (ComplexVal.sub z (ofGaussian M.center)) δ) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < M.radius) (bound : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρ) :
    Equivalence.NamedEquivalent
      (ComplexVal.mul (ComplexVal.pow (ComplexVal.sub z (ofGaussian M.center)) M.poleOrder)
        (M.eval z δ positive lower ρ nonneg within bound)).toChannel.name
      (M.projectiveEval z ρ nonneg within bound).numerator.output.name :=
  toChannel_congr (M.mul_pow_eval z δ positive lower ρ nonneg within bound)

/-- On the affine chart, native division returns the original analytic evaluation for every valid denominator guard. -/
def projectiveEval_affine_agrees (M : MeromorphicElement) (z : ComplexVal) (δ : Rational) (positive : 0 < δ)
    (lower : NormGe (ComplexVal.sub z (ofGaussian M.center)) δ) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < M.radius) (bound : NormLe (ComplexVal.sub z (ofGaussian M.center)) ρ)
    (apart : Named.Apart (M.projectiveEval z ρ nonneg within bound).denominator.output.name) :
    Equivalence.NamedEquivalent ((M.projectiveEval z ρ nonneg within bound).affine apart).output.name
      (M.eval z δ positive lower ρ nonneg within bound).toChannel.name := by
  let pole := ComplexVal.pow (ComplexVal.sub z (ofGaussian M.center)) M.poleOrder
  let value := M.eval z δ positive lower ρ nonneg within bound
  exact (Division.Cancellation.coherentDiv_of_mul value.toChannel pole.toChannel _ apart
    ((toChannel_mul value pole).symm.trans ((toChannel_congr (mul_comm value pole)).trans
      (M.projectiveEval_cleared z δ positive lower ρ nonneg within bound)))).symm

/-- At a rational point retain the exact pole factor, reading only the constant coefficient at the centre. -/
@[expose] def projectiveEvalG (M : MeromorphicElement) (z : Basic.Canonical) (ρ : Rational)
    (nonneg : 0 ≤ ρ) (within : ρ < M.radius) (bound : Norm.Basic.normSq (z - M.center) ≤ ρ ^ 2) :
    Purelib.Approximation.Gaussian.Projective.Basic.Pair :=
  let numerator := if z = M.center then M.regular.coeff 0 else M.regular.evalG z ρ nonneg within bound
  ⟨Expression.leaf numerator.toChannel, Expression.exact ((z - M.center) ^ M.poleOrder)⟩

/-- The constant coefficient is the analytic centre value for every admissible upper radius. -/
private theorem center_equivalent (E : AnalyticElement) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < E.radius) :
    Eqv (E.coeff 0) (E.evalG E.center ρ nonneg within
      (by rw [Basic.sub_self, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct ρ)) := by
  let z := ofGaussian E.center
  have atZero : NormLe (ComplexVal.sub z (ofGaussian E.center)) 0 :=
    normLe_of_eqv (ofGaussian_sub _ _) ((normLe_ofGaussian_iff _ (by decide)).mpr (by
      rw [Basic.sub_self, Norm.Basic.normSq_zero]; decide))
  have atRadius := normLe_of_eqv (ofGaussian_sub E.center E.center)
    ((normLe_ofGaussian_iff _ nonneg).mpr (by
      rw [Basic.sub_self, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct ρ))
  have agree := E.eval_congr_point (z1 := z) (z2 := z) (ρ1 := 0) (ρ2 := ρ)
    (by decide) E.radius_pos atZero nonneg within atRadius (eqv_refl z)
  rw [E.evalG_eq_eval]
  exact eqv_trans (eqv_symm E.eval_center) agree

/-- The rational numerator agrees with evaluation of the original regular part at every point, including the centre. -/
def projectiveEvalG_numerator (M : MeromorphicElement) (z : Basic.Canonical) (ρ : Rational)
    (nonneg : 0 ≤ ρ) (within : ρ < M.radius) (bound : Norm.Basic.normSq (z - M.center) ≤ ρ ^ 2) :
    Equivalence.NamedEquivalent (M.projectiveEvalG z ρ nonneg within bound).numerator.output.name
      (M.regular.evalG z ρ nonneg within bound).toChannel.name := by
  let regular := M.regular.evalG z ρ nonneg within bound
  apply toChannel_congr (x := if z = M.center then M.regular.coeff 0 else regular) (y := regular)
  by_cases equal : z = M.center
  · subst z
    rw [ite_eq_left rfl]
    exact center_equivalent M.regular ρ nonneg within
  · rw [ite_eq_right equal]
    exact eqv_refl _

/-- The exact rational pole factor and the analytic pole factor denote the same denominator channel. -/
def projectiveEvalG_denominator (M : MeromorphicElement) (z : Basic.Canonical) (ρ : Rational)
    (nonneg : 0 ≤ ρ) (within : ρ < M.radius) (bound : Norm.Basic.normSq (z - M.center) ≤ ρ ^ 2) :
    Equivalence.NamedEquivalent (M.projectiveEvalG z ρ nonneg within bound).denominator.output.name
      (ComplexVal.pow (ComplexVal.sub (ofGaussian z) (ofGaussian M.center)) M.poleOrder).toChannel.name :=
  let exactPower := (z - M.center) ^ M.poleOrder
  (toChannel_ofGaussian exactPower).symm.trans
    (toChannel_congr (eqv_trans (ofGaussian_pow (z - M.center) M.poleOrder)
      (pow_congr (ofGaussian_sub z M.center) M.poleOrder)))

/-- Away from the centre or at order zero the exact pole factor supplies its own finite denominator guard. -/
def projectiveEvalG_apart (M : MeromorphicElement) (z : Basic.Canonical) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < M.radius) (bound : Norm.Basic.normSq (z - M.center) ≤ ρ ^ 2)
    (finite : z ≠ M.center ∨ M.poleOrder = 0) :
    Named.Apart (M.projectiveEvalG z ρ nonneg within bound).denominator.output.name := by
  apply Name.Apart.Exact.exactApart ((z - M.center) ^ M.poleOrder)
  rcases finite with away | regular
  · exact Power.pow_ne_zero_direct _ (fun zero => away (Basic.gaussian_eq_of_sub_eq_zero zero)) _
  · rw [regular, pow_zero]
    exact one_ne_zero

/-- Enter the finite chart at a rational point away from the centre or at any point of an order-zero element.

The exact pole factor supplies its whole-ball floor for division without an auxiliary distance estimate. -/
@[expose] def projectiveEvalG_affine (M : MeromorphicElement) (z : Basic.Canonical) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < M.radius) (bound : Norm.Basic.normSq (z - M.center) ≤ ρ ^ 2)
    (finite : z ≠ M.center ∨ M.poleOrder = 0) : Expression :=
  (M.projectiveEvalG z ρ nonneg within bound).affine (M.projectiveEvalG_apart z ρ nonneg within bound finite)

/-- Native division by the exact rational pole factor agrees with analytic evaluation at every original affine input. -/
def projectiveEvalG_affine_agrees (M : MeromorphicElement) (z : Basic.Canonical) (δ : Rational) (positive : 0 < δ)
    (lower : δ ^ 2 ≤ Norm.Basic.normSq (z - M.center)) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < M.radius) (bound : Norm.Basic.normSq (z - M.center) ≤ ρ ^ 2) :
    have finite : z ≠ M.center ∨ M.poleOrder = 0 := Or.inl fun eq =>
      ((Arithmetic.pow_pos_direct positive 2).trans_le lower).ne'
        (by rw [eq, Basic.sub_self, Norm.Basic.normSq_zero])
    Equivalence.NamedEquivalent (M.projectiveEvalG_affine z ρ nonneg within bound finite).output.name
      (M.evalG z δ positive lower ρ nonneg within bound).toChannel.name := by
  intro finite
  let pair := M.projectiveEvalG z ρ nonneg within bound
  let value := M.evalG z δ positive lower ρ nonneg within bound
  let pole := ComplexVal.pow (ComplexVal.sub (ofGaussian z) (ofGaussian M.center)) M.poleOrder
  have denom := M.projectiveEvalG_denominator z ρ nonneg within bound
  have changeDenom := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    value.toChannel value.toChannel pair.denominator.output pole.toChannel (Equivalence.NamedEquivalent.refl _) denom
  have cleared : Eqv (ComplexVal.mul pole value) (M.regular.evalG z ρ nonneg within bound) := by
    dsimp only [value, pole]
    rw [M.evalG_eq_eval, M.regular.evalG_eq_eval z ρ nonneg within bound]
    apply M.mul_pow_eval
  exact (Division.Cancellation.coherentDiv_of_mul value.toChannel pair.denominator.output pair.numerator.output
    (M.projectiveEvalG_apart z ρ nonneg within bound finite)
    (changeDenom.trans ((toChannel_mul value pole).symm.trans
      ((toChannel_congr (eqv_trans (mul_comm value pole) cleared)).trans
        (M.projectiveEvalG_numerator z ρ nonneg within bound).symm)))).symm

/-- The homogeneous centre value directly retains the original constant coefficient and exact pole factor. -/
@[expose] def projectiveCenter (M : MeromorphicElement) : Purelib.Approximation.Gaussian.Projective.Basic.Pair :=
  ⟨Expression.leaf (M.regular.coeff 0).toChannel, Expression.exact ((0 : Basic.Canonical) ^ M.poleOrder)⟩

/-- Evaluating at the centre returns the same two channels for every admitted disk radius. -/
theorem projectiveEvalG_at_center (M : MeromorphicElement) (ρ : Rational) (nonneg : 0 ≤ ρ)
    (within : ρ < M.radius) :
    M.projectiveEvalG M.center ρ nonneg within
      (by rw [Basic.sub_self, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct ρ) = M.projectiveCenter := by
  unfold projectiveEvalG
  rw [ite_eq_left rfl, Basic.sub_self]
  rfl

/-- Read the original coefficient ball and exact pole factor at any supplied source state. -/
theorem projectiveCenter_readAt (M : MeromorphicElement) (s : (M.regular.coeff 0).toChannel.name.process.State) :
    M.projectiveCenter.readAt s () =
      ⟨((M.regular.coeff 0).toChannel.name.process.ball s).center, (0 : Basic.Canonical) ^ M.poleOrder⟩ := rfl

/-- Read the homogeneous centre at a sharp tolerance, retaining the coefficient's native state type. -/
@[expose] def centerReading (M : MeromorphicElement) (radius : Rational) (positive : 0 < radius) :
    Line.GaussianLine :=
  let state := cursorState (M.regular.coeff 0).toChannel (radius / 4) (Field.div_pos_direct positive (by decide))
  M.projectiveCenter.readAt state.val ()

/-- A coefficient lower bound identifies the centre with infinity at every positive tolerance up to that bound. -/
theorem projectiveCenter_omega (M : MeromorphicElement) (pole : M.poleOrder ≠ 0)
    {radius tolerance : Rational} (lower : NormGe (M.regular.coeff 0) radius)
    (positive : 0 < tolerance) (fine : tolerance ≤ radius) :
    let point := M.centerReading tolerance positive
    Line.Gaussian.Proj.HasNonzeroCoordinate point ∧ point.Equivalent Proj.omega := by
  dsimp only [centerReading]
  rw [projectiveCenter_readAt, zero_pow pole]
  refine ⟨Or.inl ((M.regular.coeff 0).apartBall positive (normGe_mono positive.le fine lower)).center_nonzero, ?_⟩
  change _ * 0 = (1 : Basic.Canonical) * 0
  rw [Basic.mul_zero, Basic.mul_zero]

/-- Compute a finite index after which every centre reading of a certified pole represents infinity. -/
def projectivePoleFloor (M : MeromorphicElement) (pole : M.poleOrder ≠ 0) {radius : Rational}
    (positive : 0 < radius) (lower : NormGe (M.regular.coeff 0) radius) (start : Nat) :
    {floor : Nat // start ≤ floor ∧ ∀ i, floor ≤ i →
      let point := M.centerReading (sampleTolerance i) (sampleTolerance_pos i)
      Line.Gaussian.Proj.HasNonzeroCoordinate point ∧ point.Equivalent Proj.omega} := by
  let k := firstQuarterBelow 1 start (radius ^ 2)
  refine ⟨k, firstQuarterBelow_ge .., fun i after =>
    M.projectiveCenter_omega pole lower (sampleTolerance_pos i) ?_⟩
  have paid := (quarterRadius_antitone (by decide) after).trans_lt
    (firstQuarterBelow_accurate 1 (by decide) start _ (Arithmetic.pow_pos_direct positive 2))
  exact Arithmetic.nonnegative_le_of_sq_le_sq positive.le ((sampleTolerance_sq i).trans_le paid.le)

end Purelib.Calculus.Analytic.MeromorphicElement
