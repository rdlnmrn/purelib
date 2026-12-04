module

public import Purelib.RootIsolation.Owner.Bridge.Rouche
public import Purelib.Polynomial.Dense.Bivariate.Specialization.Movement
import Purelib.RootIsolation.Owner.Bridge.Rouche.Uniform

/-! # Finite winding bridges between original specialized fibres

The shared movement multiplier and a positive boundary floor pay a parameter
request. The original owner box and the exact difference of the two original
specializations supply the corresponding winding bridge.
-/

namespace Purelib.RootIsolation.Owner.Bridge.Basic.OwnerBridge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Bivariate.Specialization (Movement atInner)

variable {family : Dense.Bivariate.Basic.DenseBivariate Canonical} {parameterBox fibreBox : Box}
  {source target : Canonical}

/-- Move an original winding owner between two literal specializations on the same retained box.

The target's actual coefficient table is normalized. The paid movement
bound applies to the exact difference polynomial over the owner boundary.
The existing forward Rouché constructor retains that owner and target winding.
-/
public def ofSpecialization (movement : Movement family parameterBox fibreBox)
    (owner : Local.Basic.LocalOwner (atInner source family)) (ownerInside : owner.box.Refines fibreBox)
    (sourceInside : parameterBox.Contains source) (targetInside : parameterBox.Contains target)
    (targetNormalized : (atInner target family).normalize = atInner target family)
    (paid : movement.cost * normSq (target - source) < owner.clearance.bound) :
    OwnerBridge (atInner source family) (atInner target family) :=
  ofBound (left := atInner source family) (right := atInner target family) owner targetNormalized
    (movement.cost * normSq (target - source)) paid
    (fun _ boundary => movement.upper sourceInside targetInside (ownerInside.contains boundary.1))

/-- The specialization bridge uses the exact original owner box. -/
public theorem ofSpecialization_box (movement : Movement family parameterBox fibreBox)
    (owner : Local.Basic.LocalOwner (atInner source family)) (ownerInside : owner.box.Refines fibreBox)
    (sourceInside : parameterBox.Contains source) (targetInside : parameterBox.Contains target)
    (targetNormalized : (atInner target family).normalize = atInner target family)
    (paid : movement.cost * normSq (target - source) < owner.clearance.bound) :
    (ofSpecialization movement owner ownerInside sourceInside targetInside targetNormalized paid).box =
      owner.box :=
  ofBound_box owner targetNormalized (movement.cost * normSq (target - source)) paid
    (fun _ boundary => movement.upper sourceInside targetInside (ownerInside.contains boundary.1))

end Purelib.RootIsolation.Owner.Bridge.Basic.OwnerBridge
