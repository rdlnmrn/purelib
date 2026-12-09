module

public import Purelib.Data.Sign.CauchyIndex.Event
public import Purelib.Data.Sign.CauchyIndex.Product
import Purelib.Data.Sign.Basic
import Purelib.Data.Sign.ComplexProduct
import Purelib.Data.Sign.Stability
import Purelib.Tactic.Ring
import Purelib.Algebra.Ring.Int

/-!
# Formal two-sided Cauchy product identities

The two one-sided identities retain the same center signs. Their integer
readings combine into the two endpoint corrections of the retained event.
-/

namespace Purelib.Data.Sign

/-- The two-sided Cauchy product event identity with endpoint corrections.

The product event equals the sum of the two factor events, minus the correction at
the lower endpoint and plus the correction at the upper endpoint. -/
@[expose] public def LocalEventProductIdentity
    (Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ
      Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ
      Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ : Sign) : Prop :=
  Sign.eventIndex2 Eₑ Hₑ Eₗ Hₗ Eᵣ Hᵣ =
    Sign.eventIndex2 Aₑ Bₑ Aₗ Bₗ Aᵣ Bᵣ +
      Sign.eventIndex2 Cₑ Dₑ Cₗ Dₗ Cᵣ Dᵣ -
      (productCorrection2 Hₗ Bₗ Dₗ : Int) +
      productCorrection2 Hᵣ Bᵣ Dᵣ

/-- Applying the one-sided table to both orientations around the same formal event
cancels the unrepresented center correction. -/
public theorem localProductEventTable
    (Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ
      Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ
      Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ : Sign)
    (left : Sign.LocalProductAdmissible
      Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ)
    (right : Sign.LocalProductAdmissible
      Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ) :
    Sign.LocalEventProductIdentity
      Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ
      Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ
      Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ := by
  have leftIdentity := Sign.localProductTable
    Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ left
  have rightIdentity := Sign.localProductTable
    Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ right
  unfold Sign.LocalProductIdentity at leftIdentity rightIdentity
  unfold Sign.LocalEventProductIdentity Sign.eventIndex2
  rw [leftIdentity, rightIdentity]
  ring1

set_option genInjectivity false in
/-- One-sided endpoint admissibility for a complex sign product with nonzero factor pairs. -/
public structure EndpointProductAdmissible
    (Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aₜ Bₜ Cₜ Dₜ Eₜ Hₜ : Sign) : Prop where
  /-- First factor sign pair is not both zero at the endpoint. -/
  firstNonzero : Aₜ ≠ zero ∨ Bₜ ≠ zero
  /-- Second factor sign pair is not both zero at the endpoint. -/
  secondNonzero : Cₜ ≠ zero ∨ Dₜ ≠ zero
  /-- First factor real part stays stable from center to endpoint. -/
  stableA : Sign.Stable Aₑ Aₜ
  /-- First factor imaginary part stays stable from center to endpoint. -/
  stableB : Sign.Stable Bₑ Bₜ
  /-- Second factor real part stays stable from center to endpoint. -/
  stableC : Sign.Stable Cₑ Cₜ
  /-- Second factor imaginary part stays stable from center to endpoint. -/
  stableD : Sign.Stable Dₑ Dₜ
  /-- Product real part stays stable from center to endpoint. -/
  stableE : Sign.Stable Eₑ Eₜ
  /-- Product imaginary part stays stable from center to endpoint. -/
  stableH : Sign.Stable Hₑ Hₜ
  /-- Endpoint signs are compatible with complex multiplication. -/
  compatible : Sign.ComplexProductCompatible Aₜ Bₜ Cₜ Dₜ Eₜ Hₜ

/-- Two applications of the generalized one-sided table give the complete event identity
even when one or more endpoint denominator signs are zero. -/
public theorem localProductEventTable_of_endpoint_pairs_nonzero
    (Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ
      Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ
      Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ : Sign)
    (centerLeft : Aₑ ≠ zero ∨ Bₑ ≠ zero)
    (centerRight : Cₑ ≠ zero ∨ Dₑ ≠ zero)
    (productCenter : Sign.ComplexProductCompatible Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ)
    (lower : EndpointProductAdmissible Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ)
    (upper : EndpointProductAdmissible Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ) :
    Sign.LocalEventProductIdentity
      Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ
      Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ
      Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ := by
  have lowerId := Sign.localProductTable_of_target_pairs_nonzero
    Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aₗ Bₗ Cₗ Dₗ Eₗ Hₗ
    centerLeft centerRight lower.firstNonzero lower.secondNonzero
    lower.stableA lower.stableB lower.stableC lower.stableD
    lower.stableE lower.stableH productCenter lower.compatible
  have upperId := Sign.localProductTable_of_target_pairs_nonzero
    Aₑ Bₑ Cₑ Dₑ Eₑ Hₑ Aᵣ Bᵣ Cᵣ Dᵣ Eᵣ Hᵣ
    centerLeft centerRight upper.firstNonzero upper.secondNonzero
    upper.stableA upper.stableB upper.stableC upper.stableD
    upper.stableE upper.stableH productCenter upper.compatible
  unfold Sign.LocalProductIdentity at lowerId upperId
  unfold Sign.LocalEventProductIdentity Sign.eventIndex2
  rw [lowerId, upperId]
  ring1

end Purelib.Data.Sign
