module

public import Purelib.Curves.Hyperelliptic.Preparation.Nodal
public import Purelib.Polynomial.Clearance.Box.Region.Basic
public import Purelib.Polynomial.Clearance.Box.Region.Point
public import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Operations
-- Read the exact Gaussian constant boundary floor used in the Rouché comparison.
import Purelib.Polynomial.Clearance.Box.Boundary.Constant
import Purelib.Polynomial.Clearance.Box.Boundary.Translated
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Winding.Box.Rouche
import Purelib.Tactic.Ring

/-! # The colliding pair's spatial region in the original nodal fibre -/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Nodal.Node

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Square.Centered (centeredSquare_proper)
open Purelib.Polynomial
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Clearance.Box.Region (ClearRegion)
open Clearance.Box.Region.Point
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.LinearFactor (linearFactor)
open Dense.Gaussian.Factorization.Identity (ProductIdentity factorizationOfCandidateEvals)
open Winding.Box.Basic (quadrupledBoxWinding quadrupledBoxWinding_normalize)

variable {polynomial : CoefficientPolynomial} {genus : Nat} {point : Canonical}

/-- The spatial square about the original node, sized by its saved nonzero cofactor. -/
abbrev pairBox (node : Node polynomial genus point) : Box :=
  box node.power.quotient point node.power.quotient_nonzero

/-- The original cofactor varies within its positive constant comparison. -/
private theorem cofactor_winding (node : Node polynomial genus point) :
    quadrupledBoxWinding node.power.quotient node.pairBox = 0 := by
  let cofactor := node.power.quotient
  let value := cofactor.eval point
  let constant := Dense.Gaussian.Constants.gaussianConstant value
  let clear := Clearance.Box.Boundary.Constant.gaussianConstant_boundaryClearance
    node.power.quotient_nonzero node.pairBox
  have positive : 0 < normSq value := normSq_pos node.power.quotient_nonzero
  have proper := centeredSquare_proper point (radius_positive cofactor point node.power.quotient_nonzero)
  have strict : normSq value / 8 < clear.bound := by
    change normSq value / 8 < Canonical.normSq value
    rw [← normSq_eq_canonical]
    calc
      _ = (8 : Rational)⁻¹ * normSq value := by
        rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ < 1 * normSq value :=
        mul_lt_mul_of_pos_right_direct (by decide +kernel) positive
      _ = _ := by ring1
  have bound (z : Canonical) (onBoundary : Box.Boundary.OnBoxBoundary node.pairBox z) :
      Canonical.normSq ((cofactor.normalize - constant).eval z) ≤ normSq value / 8 := by
    rw [← normSq_eq_canonical, DensePolynomial.eval_sub, DensePolynomial.eval_normalize]
    change normSq (cofactor.eval z - (Dense.Gaussian.Constants.gaussianConstant value).eval z) ≤ _
    rw [Dense.Gaussian.Constants.gaussianConstant_eval]
    exact (variation_lt cofactor point node.power.quotient_nonzero onBoundary.1).le
  have transfer := Winding.Box.Rouche.quadrupledBoxWinding_add_eq_of_uniformBound
    constant (cofactor.normalize - constant) node.pairBox proper clear _ strict bound
  have combined : constant + (cofactor.normalize - constant) = cofactor.normalize :=
    Dense.Gaussian.Extensionality.add_sub_left_eq_of_normalized constant cofactor.normalize
      (DensePolynomial.normalize_normalize cofactor)
  rw [combined] at transfer
  exact (quadrupledBoxWinding_normalize cofactor node.pairBox).symm.trans
    (transfer.trans (Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant node.power.quotient_nonzero _))

/-- Read the retained double factor as the product of its two identical original linear factors. -/
private theorem factorProduct (node : Node polynomial genus point) :
    ProductIdentity node.power.factor (linearFactor point) (linearFactor point) :=
  factorizationOfCandidateEvals _ _ _ (fun sample _ => by
    rw [node.power.factor_eq, node.order_eq, Dense.Power.eval_power]
    ring1)

/-- A collision region on the original fibre carries the saved square and multiplicity two. -/
abbrev PairRegion (node : Node polynomial genus point) :=
  {region : ClearRegion polynomial (ambient point) //
    region.box = node.pairBox ∧ quadrupledBoxWinding polynomial region.box = 8}

/-- Prepare the spatial collision region from the original node and cofactor.

The two identical linear factors each wind positively once on the same
cofactor-clear square. The original cofactor winds zero by its retained
point-variation bound. The resulting boundary floor is the product of
the actual factor floors for the original polynomial.
-/
def preparePairRegion (node : Node polynomial genus point) : node.PairRegion := by
  let radiusPositive := radius_positive node.power.quotient point node.power.quotient_nonzero
  let proper := centeredSquare_proper point radiusPositive
  let linear : BoundaryClearance (linearFactor point) node.pairBox :=
    Clearance.Box.Boundary.Translated.translatedCoordinate_boundaryClearance point radiusPositive
  let cofactor := (clearance node.power.quotient point node.power.quotient_nonzero).toBoundaryClearance
  let factor := BoundaryClearance.ofProductIdentity node.factorProduct linear linear
  let original := BoundaryClearance.ofProductIdentity node.power.identity factor cofactor
  refine ⟨⟨node.pairBox, box_refines _ _ _, proper, original⟩, rfl, ?_⟩
  change quadrupledBoxWinding polynomial node.pairBox = 8
  have counted := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity node.pairBox proper
    node.power.identity factor cofactor
  have double := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity node.pairBox proper
    node.factorProduct linear linear
  have once : quadrupledBoxWinding (linearFactor point) node.pairBox = 4 :=
    Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate_centeredSquare point radiusPositive
  rw [double, once, node.cofactor_winding] at counted
  exact counted

end Purelib.Curves.Hyperelliptic.Preparation.Nodal.Node

end
