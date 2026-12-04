module

public import Purelib.Polynomial.Dense.Bivariate.Specialization.Movement
public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
public import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Winding.Box.Rouche
import Purelib.Polynomial.Clearance.Box.Dominance.Majorant
import Purelib.Polynomial.Clearance.Box.Dominance.Uniform
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Uniform clearance on a fixed box for a paid specialization step -/

namespace Purelib.Polynomial.Dense.Bivariate.Specialization.Movement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Clearance.Box.Dominance
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)

variable {family : Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}

/-- The fixed-box boundary floor for the full retained specialization request.

Subtracting the maximum paid perturbation from the source floor leaves
one margin. Squaring that margin and dividing by four times the cached
source evaluation majorant bounds every permitted target.
-/
public def targetBoundaryFloor (movement : Movement family parameterBox fibreBox)
    (sourceFloor majorant : Rational) : Rational :=
  (sourceFloor - movement.cost * movement.stepSq sourceFloor) ^ 2 / (4 * majorant)

/-- A positive source floor and majorant pay the uniform target boundary floor. -/
public theorem targetBoundaryFloor_pos (movement : Movement family parameterBox fibreBox)
    {sourceFloor majorant : Rational} (positive : 0 < sourceFloor) (majorantPositive : 0 < majorant) :
    0 < movement.targetBoundaryFloor sourceFloor majorant :=
  Field.div_pos_direct (Arithmetic.pow_pos_direct
    (Arithmetic.sub_pos_direct (movement.stepSq_paid positive (distance := movement.stepSq sourceFloor) le_rfl)) 2)
    (Arithmetic.mul_pos_direct (by decide +kernel) majorantPositive)

/-- The exact original difference polynomial is controlled by the stored movement estimate. -/
private theorem perturbation_bound (movement : Movement family parameterBox fibreBox)
    {source target point : Canonical}
    (sourceInside : parameterBox.Contains source) (targetInside : parameterBox.Contains target)
    (pointInside : fibreBox.Contains point) {distance : Rational} (small : normSq (target - source) ≤ distance) :
    Canonical.normSq ((atInner target family - atInner source family).eval point) ≤ movement.cost * distance := by
  rw [← normSq_eq_canonical, Dense.Basic.DensePolynomial.eval_sub]
  exact (movement.upper sourceInside targetInside pointInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct small movement.nonnegative)

/-- Read the actual target specialization's boundary clearance on the same original box.

The supplied source floor is paid by the original contour certificate.
One source majorant over the retained fibre box supplies the same target
floor for all smaller boxes and all parameters within the paid step.
-/
public def boundaryClearance (movement : Movement family parameterBox fibreBox) {source target : Canonical}
    (sourceInside : parameterBox.Contains source) (targetInside : parameterBox.Contains target)
    {box : Box} (fits : box.Refines fibreBox)
    (sourceClearance : BoundaryClearance (atInner source family) box)
    {sourceFloor majorant : Rational} (positive : 0 < sourceFloor) (paid : sourceFloor ≤ sourceClearance.bound)
    (majorantPositive : 0 < majorant)
    (baseUpper : ∀ point : Canonical, fibreBox.Contains point → normSq ((atInner source family).eval point) ≤ majorant)
    (normalized : (atInner target family).normalize = atInner target family)
    (small : normSq (target - source) ≤ movement.stepSq sourceFloor) :
    BoundaryClearance (atInner target family) box where
  bound := movement.targetBoundaryFloor sourceFloor majorant
  positive := movement.targetBoundaryFloor_pos positive majorantPositive
  lower := by
    intro point boundary
    let base := atInner source family
    let next := atInner target family
    let difference := next - base
    let allowance := movement.cost * movement.stepSq sourceFloor
    let initial : BoundaryClearance base box :=
      ⟨sourceFloor, positive, fun point within => paid.trans (sourceClearance.lower point within)⟩
    have strict : allowance < initial.bound := movement.stepSq_paid positive le_rfl
    have uniform (z : Canonical) (within : Box.Boundary.OnBoxBoundary box z) :
        Canonical.normSq (difference.eval z) ≤ allowance :=
      movement.perturbation_bound sourceInside targetInside (fits.contains within.1) small
    let dominance := Uniform.boundaryNormDominanceOfUniformBound base difference box initial allowance strict uniform
    have upper (z : Canonical) (within : Box.Boundary.OnBoxBoundary box z) :
        Canonical.normSq (base.eval z) ≤ majorant := by
      rw [← normSq_eq_canonical]
      exact baseUpper z (fits.contains within.1)
    have retained := (Majorant.boundaryClearance_add_of_dominance_with_majorant base difference box dominance
      majorant majorantPositive upper).lower point boundary
    have same : base + difference = next := Dense.Gaussian.Extensionality.add_sub_left_eq_of_normalized
      base next normalized
    change movement.targetBoundaryFloor sourceFloor majorant ≤ Canonical.normSq ((base + difference).eval point)
      at retained
    rw [same] at retained
    exact retained

/-- The actual clearance readback is the same original source-dependent floor at every paid target. -/
public theorem boundaryClearance_bound (movement : Movement family parameterBox fibreBox) {source target : Canonical}
    (sourceInside : parameterBox.Contains source) (targetInside : parameterBox.Contains target)
    {box : Box} (fits : box.Refines fibreBox)
    (sourceClearance : BoundaryClearance (atInner source family) box)
    {sourceFloor majorant : Rational} (positive : 0 < sourceFloor) (paid : sourceFloor ≤ sourceClearance.bound)
    (majorantPositive : 0 < majorant)
    (baseUpper : ∀ point : Canonical, fibreBox.Contains point → normSq ((atInner source family).eval point) ≤ majorant)
    (normalized : (atInner target family).normalize = atInner target family)
    (small : normSq (target - source) ≤ movement.stepSq sourceFloor) :
    (movement.boundaryClearance sourceInside targetInside fits sourceClearance positive paid majorantPositive
      baseUpper normalized small).bound = movement.targetBoundaryFloor sourceFloor majorant := (rfl)

/-- A paid specialization step preserves winding on the exact original clear box.

The boundary certificate may be for a fixed intersection of original
owners. Its exact positive floor pays the target movement on that very
box, without requiring its original winding to be known in advance.
-/
public theorem winding_eq (movement : Movement family parameterBox fibreBox) {source target : Canonical}
    (sourceInside : parameterBox.Contains source) (targetInside : parameterBox.Contains target)
    {box : Box} (fits : box.Refines fibreBox) (proper : box.Proper)
    (clearance : BoundaryClearance (atInner source family) box)
    (normalized : (atInner target family).normalize = atInner target family)
    (small : normSq (target - source) ≤ movement.stepSq clearance.bound) :
    quadrupledBoxWinding (atInner target family) box = quadrupledBoxWinding (atInner source family) box := by
  let base := atInner source family
  let next := atInner target family
  let difference := next - base
  let allowance := movement.cost * movement.stepSq clearance.bound
  have strict : allowance < clearance.bound := movement.stepSq_paid clearance.positive le_rfl
  have uniform (point : Canonical) (inside : Box.Boundary.OnBoxBoundary box point) :
      Canonical.normSq (difference.eval point) ≤ allowance :=
    movement.perturbation_bound sourceInside targetInside (fits.contains inside.1) small
  have same : base + difference = next :=
    Dense.Gaussian.Extensionality.add_sub_left_eq_of_normalized base next normalized
  have transfer := Winding.Box.Rouche.quadrupledBoxWinding_add_eq_of_uniformBound base difference box proper
    clearance allowance strict uniform
  exact (congrArg (fun polynomial => quadrupledBoxWinding polynomial box) same).symm.trans transfer

end Purelib.Polynomial.Dense.Bivariate.Specialization.Movement
