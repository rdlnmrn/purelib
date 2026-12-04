module

public import Purelib.Curves.Hyperelliptic.Preparation.Nodal.PairRegion
public import Purelib.Polynomial.Dense.Bivariate.Specialization.Movement.Clearance
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
-- Read the scalar bound of the original movement step to discharge the parameter box admission.
import Purelib.Polynomial.Dense.Bivariate.Specialization.Movement
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Stable collision regions on nearby specializations of the original family -/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Nodal.Node

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Square.Centered
  (centeredBox_contains_of_normSq_sub_le centeredSquare_contains_center)
open Purelib.Polynomial
open Clearance.Box.Region (ClearRegion)
open Clearance.Box.Region.Point (ambient)
open Dense.Bivariate.Basic (GaussianBivariate)
open Dense.Bivariate.Specialization (atInner atInner_leading_of_head_ne_zero Movement prepareMovement)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Box (denseEvalNormMajorant denseEvalNormMajorant_pos normSq_eval_le_denseEvalNormMajorant)
open Winding.Box.Basic (quadrupledBoxWinding)

variable {family : GaussianBivariate} {genus : Nat} {nodeParameter point : Canonical}
  {node : Node (atInner nodeParameter family) genus point}

set_option genInjectivity false in
/-- A single paid specialization step out of the original colliding fibre.

The spatial region and its source floor come from the original node.
Both the movement and the original evaluation majorant use that same
region for all subsequent parameter queries.
-/
structure PairMotion (node : Node (atInner nodeParameter family) genus point) where
  /-- The original node's spatial region with its exact boundary and winding. -/
  source : node.PairRegion
  /-- The retained coefficient variation bound on the original spatial region. -/
  movement : Movement family (ambient nodeParameter) source.val.box
  /-- The cached evaluation majorant for the same original singular fibre. -/
  majorant : {value : Rational // value = denseEvalNormMajorant (atInner nodeParameter family) source.val.box}

constructive_injectivity PairMotion

/-- Compute the collision region and movement from the original family's saved specialization.

The source majorant consumes the retained coefficient table from the
nodal inspection. Its exact readback certifies the original family index
without reevaluating the parameter coefficients.
-/
def preparePairMotion (node : Node (atInner nodeParameter family) genus point)
    (specialized : {value : CoefficientPolynomial // value = atInner nodeParameter family}) :
    node.PairMotion :=
  let source := node.preparePairRegion
  let motion := prepareMovement family (ambient nodeParameter) source.val.box
  let majorant := denseEvalNormMajorant specialized.val source.val.box
  ⟨source, motion, ⟨majorant,
    congrArg (fun polynomial => denseEvalNormMajorant polynomial source.val.box) specialized.property⟩⟩

namespace PairMotion

/-- The admissible squared displacement is paid by the original collision boundary floor. -/
abbrev stepSq (paid : node.PairMotion) : Rational :=
  paid.movement.stepSq paid.source.val.clearance.bound

/-- The original finite computation permits a strictly positive local parameter step. -/
theorem stepSq_positive (paid : node.PairMotion) : 0 < paid.stepSq :=
  paid.movement.stepSq_positive paid.source.val.clearance.positive

/-- Read the same two-root region on an original nearby specialization.

A paid displacement already lies in the original unit parameter square.
A surviving head coefficient gives the exact normalized target table.
The existing specialization movement then pays a boundary lower bound
and preserves the original spatial winding on the identical box.
-/
def atTarget (paid : node.PairMotion) {target : Canonical}
    (head : (family.coeffs.headD 0).eval target ≠ 0)
    (small : normSq (target - nodeParameter) ≤ paid.stepSq) :
    {region : ClearRegion (atInner target family) (ambient point) //
      region.box = paid.source.val.box ∧ quadrupledBoxWinding (atInner target family) region.box = 8} := by
  let original := paid.source.val
  have sourceInside := centeredSquare_contains_center nodeParameter (1 : Rational) (by decide +kernel)
  have unit : paid.stepSq ≤ (1 : Rational) := by
    unfold PairMotion.stepSq Movement.stepSq
    exact Purelib.Data.Rat.Fraction.Order.Basic.min_le_left _ _
  have targetInside : (ambient nodeParameter).Contains target :=
    centeredBox_contains_of_normSq_sub_le (by decide +kernel : (0 : Rational) ≤ 1)
      (small.trans (unit.trans_eq (by decide +kernel : (1 : Rational) = 1 ^ 2)))
  have normalized := (atInner_leading_of_head_ne_zero family target head).normalized
  have positive : 0 < paid.majorant.val :=
    (denseEvalNormMajorant_pos _ _).trans_eq paid.majorant.property.symm
  have values (z : Canonical) (onBox : original.box.Contains z) :
      normSq ((atInner nodeParameter family).eval z) ≤ paid.majorant.val :=
    (normSq_eval_le_denseEvalNormMajorant _ onBox).trans_eq paid.majorant.property.symm
  let clearance := paid.movement.boundaryClearance sourceInside targetInside original.box.refines_refl
    original.clearance original.clearance.positive le_rfl positive values normalized small
  refine ⟨⟨original.box, original.refinesAmbient, original.proper, clearance⟩, rfl, ?_⟩
  exact (paid.movement.winding_eq sourceInside targetInside original.box.refines_refl original.proper
    original.clearance normalized small).trans paid.source.property.2

end PairMotion

end Purelib.Curves.Hyperelliptic.Preparation.Nodal.Node

end
