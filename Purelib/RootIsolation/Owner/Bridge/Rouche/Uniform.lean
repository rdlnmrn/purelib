module

public import Purelib.RootIsolation.Owner.Bridge.Rouche
import Purelib.Polynomial.Clearance.Box.Dominance.Uniform
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Arithmetic

/-! # Forward owner bridges from a uniform boundary error -/

namespace Purelib.RootIsolation.Owner.Bridge.Basic.OwnerBridge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Supply an original endpoint bound as a forward winding bridge on the retained source box.

The normalized target is the source plus their exact difference. Its uniform
boundary error is paid strictly below the original owner clearance.
-/
public def ofBound {left right : CoefficientPolynomial} (owner : Local.Basic.LocalOwner left)
    (normalized : right.normalize = right) (bound : Rational) (paid : bound < owner.clearance.bound)
    (uniform : ∀ point : Canonical, Box.Boundary.OnBoxBoundary owner.box point →
      normSq (right.eval point - left.eval point) ≤ bound) : OwnerBridge left right := by
  let perturbation := right - left
  have identity : right = left + perturbation :=
    (Dense.Gaussian.Extensionality.add_sub_left_eq_of_normalized left right normalized).symm
  have estimate (point : Canonical) (inside : Box.Boundary.OnBoxBoundary owner.box point) :
      Canonical.normSq (perturbation.eval point) ≤ bound := by
    change Canonical.normSq ((right - left).eval point) ≤ bound
    rw [← Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical, Dense.Basic.DensePolynomial.eval_sub]
    exact uniform point inside
  let dominance := Clearance.Box.Dominance.Uniform.boundaryNormDominanceOfUniformBound
    left perturbation owner.box owner.clearance bound paid estimate
  let certificate : Winding.Box.Rouche.Connection.OrientedRouche left right owner.box :=
    ⟨perturbation, identity, dominance⟩
  exact ofForward owner certificate

/-- The uniform-bound bridge preserves the original box. -/
public theorem ofBound_box {left right : CoefficientPolynomial} (owner : Local.Basic.LocalOwner left)
    (normalized : right.normalize = right) (bound : Rational) (paid : bound < owner.clearance.bound)
    (uniform : ∀ point : Canonical, Box.Boundary.OnBoxBoundary owner.box point →
      normSq (right.eval point - left.eval point) ≤ bound) :
    (ofBound owner normalized bound paid uniform).box = owner.box := (rfl)

end Purelib.RootIsolation.Owner.Bridge.Basic.OwnerBridge
