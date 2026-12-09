module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-!
# Variation of the original parameter directions

The same finite Taylor coefficients and derivative margins control the
quotient of the actual source and power derivatives. Both point-program
banks and their independently retained sample stages remain unchanged.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPoint

/-- A common denominator margin controls the two terms of an exact derivative-quotient difference. -/
private theorem quotient_direction_variation
    (first last firstDenominator lastDenominator direction : Canonical)
    {margin : Fraction.Rational} (positive : 0 < margin)
    (firstLower : margin ≤ Gaussian.Norm.Basic.normSq firstDenominator)
    (lastLower : margin ≤ Gaussian.Norm.Basic.normSq lastDenominator) :
    Gaussian.Norm.Basic.normSq
        (first * direction / firstDenominator - last * direction / lastDenominator) ≤
      2 * (Gaussian.Norm.Basic.normSq (first - last) * Gaussian.Norm.Basic.normSq direction +
        Gaussian.Norm.Basic.normSq (last * direction / lastDenominator) *
          Gaussian.Norm.Basic.normSq (lastDenominator - firstDenominator)) / margin := by
  have firstPositive := positive.trans_le firstLower
  have lastPositive := positive.trans_le lastLower
  have firstNonzero : firstDenominator ≠ 0 := by
    intro zero
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at firstPositive
    exact firstPositive.not_ge (Basic.le_refl 0)
  have lastNonzero : lastDenominator ≠ 0 := by
    intro zero
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at lastPositive
    exact lastPositive.not_ge (Basic.le_refl 0)
  let retained := last * direction / lastDenominator
  have cancellation : retained * lastDenominator = last * direction :=
    ExplicitField.div_mul_cancel _ lastNonzero
  have identity : first * direction / firstDenominator - retained =
      ((first - last) * direction + retained * (lastDenominator - firstDenominator)) /
        firstDenominator := by
    apply Gaussian.Field.mul_right_cancel_of_ne firstNonzero
    rewrite [ExplicitField.div_mul_cancel _ firstNonzero]
    calc
      (first * direction / firstDenominator - retained) * firstDenominator =
          (first * direction / firstDenominator) * firstDenominator - retained * firstDenominator := by
        ring1
      _ = first * direction - retained * firstDenominator := by
        rewrite [ExplicitField.div_mul_cancel _ firstNonzero]
        rfl
      _ = (first - last) * direction + retained * (lastDenominator - firstDenominator) := by
        calc
          _ = (first - last) * direction + retained * (lastDenominator - firstDenominator) -
              (retained * lastDenominator - last * direction) := by ring1
          _ = _ := by rewrite [cancellation]; ring1
  have numerator := Gaussian.Norm.Bounds.normSq_add_le_two
    ((first - last) * direction) (retained * (lastDenominator - firstDenominator))
  rewrite [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul] at numerator
  have numeratorNonnegative := (Gaussian.Norm.Basic.normSq_nonneg
    ((first - last) * direction + retained * (lastDenominator - firstDenominator))).trans numerator
  rewrite [identity, Gaussian.Field.normSq_div _ _ firstNonzero]
  change Gaussian.Norm.Basic.normSq
      ((first - last) * direction + retained * (lastDenominator - firstDenominator)) /
        Gaussian.Norm.Basic.normSq firstDenominator ≤ _
  exact (Field.divide_mono numerator firstPositive).trans
    (Field.div_le_div_of_nonneg_left_direct numeratorNonnegative positive firstLower)

public section

/-- Two original point readings bound variation of the same displayed linearized direction.

The source Taylor coefficient and the cap's power Taylor coefficient are
the original cached values. The common power-derivative margin controls
division at both independent sample stages, including distinct packet rows.
-/
theorem linear_direction_variation_bound (sampling : ParameterSampling overlaps requested)
    {firstStage secondStage : Nat} (first : ParameterPoint overlaps firstStage)
    (second : ParameterPoint overlaps secondStage) (firstIndex secondIndex : Fin cycle.edges.length)
    (direction : Canonical) :
    let firstDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (first.affine firstIndex) *
      direction / (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (first.get firstIndex)
    let secondDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex) *
      direction / (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)
    Gaussian.Norm.Basic.normSq (firstDirection - secondDirection) ≤
      (8 / overlaps.parameters.derivativeMargin) *
        (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
            Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) *
              Gaussian.Norm.Basic.normSq direction +
          overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex) *
            Gaussian.Norm.Basic.normSq secondDirection) := by
  dsimp only
  have source := Taylor.normSq_derivative_sub_le_four_mul_taylor curve.polynomial
    (first.affine_source_inside firstIndex) (second.affine_source_inside secondIndex)
  rewrite [← overlaps.cap.neighborhoods.sourceTaylor_eq higher (faces.holes[hole.val]'hole.isLt).index] at source
  have target := Taylor.normSq_derivative_sub_le_four_mul_taylor sampling.powerPolynomial
    (second.power_inside secondIndex) (first.power_inside firstIndex)
  have coefficient : Taylor.denseTaylorRemainderBound sampling.powerPolynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) = overlaps.cap.coefficient :=
    (congrArg (fun polynomial => Taylor.denseTaylorRemainderBound polynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index))
      sampling.powerPolynomial_eq).trans overlaps.cap.coefficient_eq.symm
  rewrite [coefficient, Gaussian.Norm.Bounds.normSq_sub_symm (second.get secondIndex) (first.get firstIndex)]
    at target
  have bound := quotient_direction_variation
    ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (first.affine firstIndex))
    ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex))
    ((Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (first.get firstIndex))
    ((Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)) direction
    overlaps.parameters.derivativeMargin_positive (first.power_derivative_lower sampling firstIndex)
    (second.power_derivative_lower sampling secondIndex)
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_right_direct source
    (Gaussian.Norm.Basic.normSq_nonneg direction)
  have secondBound := Arithmetic.mul_le_mul_of_nonneg_left_direct target
    (Gaussian.Norm.Basic.normSq_nonneg
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex) * direction /
        (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)))
  exact bound.trans ((Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstBound secondBound) (by decide : (0 : Fraction.Rational) ≤ 2))
        overlaps.parameters.derivativeMargin_positive).trans_eq (by
          simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
          ring1))

/-- Original derivative margins convert direction variation into a relative squared-error bound.

The second original linearization is the retained reference. Its source
derivative lower bound and the same cached power multiplier absorb the
displayed direction's quadrance without another coefficient computation.
-/
theorem linear_direction_variation_relative (sampling : ParameterSampling overlaps requested)
    {firstStage secondStage : Nat} (first : ParameterPoint overlaps firstStage)
    (second : ParameterPoint overlaps secondStage) (firstIndex secondIndex : Fin cycle.edges.length)
    (direction : Canonical) :
    let firstDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (first.affine firstIndex) *
      direction / (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (first.get firstIndex)
    let secondDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex) *
      direction / (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)
    Gaussian.Norm.Basic.normSq (firstDirection - secondDirection) ≤
      (8 / overlaps.parameters.derivativeMargin) *
        (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
            (sampling.lipschitz / (overlaps.cap.neighborhoods.separation higher).margin) *
              Gaussian.Norm.Basic.normSq (first.affine firstIndex - second.affine secondIndex) +
          overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex)) *
            Gaussian.Norm.Basic.normSq secondDirection := by
  let source := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine secondIndex)
  let target := (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get secondIndex)
  let reference := source * direction / target
  have targetPositive : 0 < Gaussian.Norm.Basic.normSq target :=
    overlaps.parameters.derivativeMargin_positive.trans_le (second.power_derivative_lower sampling secondIndex)
  have targetNonzero : target ≠ 0 := by
    intro zero
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at targetPositive
    exact targetPositive.not_ge (Basic.le_refl 0)
  have sourceLower := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (second.affine_derivative_lower secondIndex) (Gaussian.Norm.Basic.normSq_nonneg direction)
  have lower : (overlaps.cap.neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq direction / sampling.lipschitz ≤ Gaussian.Norm.Basic.normSq reference := by
    calc
      _ ≤ Gaussian.Norm.Basic.normSq source * Gaussian.Norm.Basic.normSq direction / sampling.lipschitz :=
        Field.divide_mono sourceLower sampling.lipschitz_positive
      _ ≤ Gaussian.Norm.Basic.normSq source * Gaussian.Norm.Basic.normSq direction /
          Gaussian.Norm.Basic.normSq target :=
        Field.div_le_div_of_nonneg_left_direct
          (Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg source)
            (Gaussian.Norm.Basic.normSq_nonneg direction)) targetPositive
          (second.power_derivative_upper sampling secondIndex)
      _ = _ := by
        rewrite [Gaussian.Field.normSq_div _ _ targetNonzero, Gaussian.Norm.Basic.normSq_mul]
        exact Fraction.Field.div_eq_mul_inv_direct _ _
  have directionBound : Gaussian.Norm.Basic.normSq direction ≤
      (sampling.lipschitz / (overlaps.cap.neighborhoods.separation higher).margin) *
        Gaussian.Norm.Basic.normSq reference := by
    have scaled := (Field.div_le_iff_pos sampling.lipschitz_positive).mp lower
    have marginPositive := (overlaps.cap.neighborhoods.separation higher).margin_pos
    have bound : Gaussian.Norm.Basic.normSq direction ≤
        Gaussian.Norm.Basic.normSq reference * sampling.lipschitz /
          (overlaps.cap.neighborhoods.separation higher).margin :=
      (Field.le_div_iff_pos marginPositive).mpr
        ((show Gaussian.Norm.Basic.normSq direction * (overlaps.cap.neighborhoods.separation higher).margin =
          (overlaps.cap.neighborhoods.separation higher).margin * Gaussian.Norm.Basic.normSq direction by
            ring1).trans_le scaled)
    exact bound.trans_eq (by
      simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
      ring1)
  have sourcePositive := overlaps.cap.neighborhoods.sourceTaylor_positive higher
    (faces.holes[hole.val]'hole.isLt).index
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct directionBound
    (Arithmetic.mul_nonneg_direct sourcePositive.le
      (Gaussian.Norm.Basic.normSq_nonneg (first.affine firstIndex - second.affine secondIndex)))
  have budgetPositive : 0 < (8 : Fraction.Rational) / overlaps.parameters.derivativeMargin :=
    Field.div_pos_direct (by decide) overlaps.parameters.derivativeMargin_positive
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct firstBound (Basic.le_refl
      (overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (first.get firstIndex - second.get secondIndex) *
        Gaussian.Norm.Basic.normSq reference))) budgetPositive.le
  exact (linear_direction_variation_bound sampling first second firstIndex secondIndex direction).trans
    (bound.trans_eq (by dsimp only [reference, source, target]; ring1))

/-- A same-row interval and its two actual residuals bound the relative direction variation.

The affine displacement reads the original signed edge, and the movement
term uses that edge's retained inverse scale and margin. Paying these
finite quantities gives a cone bound around the second actual reading.
-/
theorem linear_direction_variation_of_interval (sampling : ParameterSampling overlaps requested)
    {firstStage secondStage : Nat} (first : ParameterPoint overlaps firstStage)
    (second : ParameterPoint overlaps secondStage) (index : Fin cycle.edges.length) (direction : Canonical)
    {width residual : Fraction.Rational}
    (small : (first.endpoint.parameter - second.endpoint.parameter) ^ 2 ≤ width)
    (paid : quarterRadius 1 firstStage + quarterRadius 1 secondStage ≤ residual) :
    let occurrence := boundary.occurrence (cycle.source index).position
    let firstDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (first.affine index) * direction /
      (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (first.get index)
    let secondDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine index) * direction /
      (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get index)
    Gaussian.Norm.Basic.normSq (firstDirection - secondDirection) ≤
      (8 / overlaps.parameters.derivativeMargin) *
        (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
            (sampling.lipschitz / (overlaps.cap.neighborhoods.separation higher).margin) *
              (Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1) * width) +
          overlaps.cap.coefficient *
            (16 * (occurrence.movementScale * width + residual) / occurrence.derivativeMargin)) *
              Gaussian.Norm.Basic.normSq secondDirection := by
  let occurrence := boundary.occurrence (cycle.source index).position
  have affine : Gaussian.Norm.Basic.normSq (first.affine index - second.affine index) ≤
      Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1) * width := by
    rewrite [first.affine_eq index, second.affine_eq index, Occurrence.point_eq, Occurrence.point_eq,
      Affine.normSq_line_sub]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct small (Gaussian.Norm.Basic.normSq_nonneg _)
  have movement := Arithmetic.mul_le_mul_of_nonneg_left_direct small occurrence.movementScale_nonneg
  have numerator := Arithmetic.add_le_add_direct movement paid
  have inputIdentity : occurrence.movementScale * (first.endpoint.parameter - second.endpoint.parameter) ^ 2 +
      (quarterRadius 1 firstStage + quarterRadius 1 secondStage) =
      occurrence.movementScale * (first.endpoint.parameter - second.endpoint.parameter) ^ 2 +
        quarterRadius 1 firstStage + quarterRadius 1 secondStage := by ring1
  rewrite [inputIdentity] at numerator
  have parameter := (first.movement_bound second index).trans
    (Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct numerator (by decide : (0 : Fraction.Rational) ≤ 16))
        occurrence.derivativeMargin_positive)
  have sourcePositive := overlaps.cap.neighborhoods.sourceTaylor_positive higher
    (faces.holes[hole.val]'hole.isLt).index
  have ratioPositive := Field.div_pos_direct sampling.lipschitz_positive
    (overlaps.cap.neighborhoods.separation higher).margin_pos
  have targetPositive : 0 < overlaps.cap.coefficient := by
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  have budgetPositive : 0 < (8 : Fraction.Rational) / overlaps.parameters.derivativeMargin :=
    Field.div_pos_direct (by decide) overlaps.parameters.derivativeMargin_positive
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct affine
    (Arithmetic.mul_nonneg_direct sourcePositive.le ratioPositive.le)
  have secondBound := Arithmetic.mul_le_mul_of_nonneg_left_direct parameter targetPositive.le
  have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstBound secondBound) budgetPositive.le)
    (Gaussian.Norm.Basic.normSq_nonneg
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (second.affine index) * direction /
        (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (second.get index)))
  exact (linear_direction_variation_relative sampling first second index index direction).trans bound

end

end ParameterPoint

public section

namespace At

/-- Two original whole-edge program banks bound relative variation of their actual sampled directions.

The supplied banks retain their arbitrary unit times and packet indices.
Both original signed affine points and independent parameter samples stay
explicit; no path, chord or additional program bank is constructed.
-/
theorem linear_direction_variation_relative (sampling : ParameterSampling overlaps requested)
    {firstTime secondTime : Fraction.Rational}
    {firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1} {secondInside : 0 ≤ secondTime ∧ secondTime ≤ 1}
    (first : overlaps.At firstTime firstInside) (second : overlaps.At secondTime secondInside)
    (firstIndex secondIndex : Fin cycle.edges.length) (direction : Canonical) (firstStage secondStage : Nat) :
    let firstBase := (boundary.occurrence (cycle.source firstIndex).position).point firstTime
    let secondBase := (boundary.occurrence (cycle.source secondIndex).position).point secondTime
    let firstSample := (first.overlap firstIndex).input.sample firstStage
    let secondSample := (second.overlap secondIndex).input.sample secondStage
    let firstDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval firstBase * direction /
      (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval firstSample
    let secondDirection := (Dense.Gaussian.GCD.derivative curve.polynomial).eval secondBase * direction /
      (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval secondSample
    Gaussian.Norm.Basic.normSq (firstDirection - secondDirection) ≤
      (8 / overlaps.parameters.derivativeMargin) *
        (overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index *
            (sampling.lipschitz / (overlaps.cap.neighborhoods.separation higher).margin) *
              Gaussian.Norm.Basic.normSq (firstBase - secondBase) +
          overlaps.cap.coefficient * Gaussian.Norm.Basic.normSq (firstSample - secondSample)) *
            Gaussian.Norm.Basic.normSq secondDirection := by
  let firstPoint := ParameterPoint.ofReadings overlaps firstStage ⟨firstTime, firstInside⟩ first
  let secondPoint := ParameterPoint.ofReadings overlaps secondStage ⟨secondTime, secondInside⟩ second
  have firstParameter : firstPoint.val.endpoint.parameter = firstTime :=
    congrArg Subdivision.Endpoint.parameter firstPoint.property.1
  have secondParameter : secondPoint.val.endpoint.parameter = secondTime :=
    congrArg Subdivision.Endpoint.parameter secondPoint.property.1
  have firstAffine : firstPoint.val.affine firstIndex =
      (boundary.occurrence (cycle.source firstIndex).position).point firstTime :=
    (firstPoint.val.affine_eq firstIndex).trans
      (congrArg (boundary.occurrence (cycle.source firstIndex).position).point firstParameter)
  have secondAffine : secondPoint.val.affine secondIndex =
      (boundary.occurrence (cycle.source secondIndex).position).point secondTime :=
    (secondPoint.val.affine_eq secondIndex).trans
      (congrArg (boundary.occurrence (cycle.source secondIndex).position).point secondParameter)
  have firstValue : firstPoint.val.get firstIndex = (first.overlap firstIndex).input.sample firstStage :=
    ParameterPoint.ofReadings_get overlaps firstStage ⟨firstTime, firstInside⟩ first firstIndex
  have secondValue : secondPoint.val.get secondIndex = (second.overlap secondIndex).input.sample secondStage :=
    ParameterPoint.ofReadings_get overlaps secondStage ⟨secondTime, secondInside⟩ second secondIndex
  have bound := ParameterPoint.linear_direction_variation_relative sampling firstPoint.val secondPoint.val
    firstIndex secondIndex direction
  dsimp only at bound
  rewrite [firstAffine, secondAffine, firstValue, secondValue] at bound
  exact bound

end At

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
