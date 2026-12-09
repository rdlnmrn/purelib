module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Waist.Coordinates
public import Purelib.Curves.Legendre.Degeneration.Conic

/-! Lift the four exact waist charts to the original signed cubic channels. -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Waist

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Construct actual signed original cubic channels at a waist point from the intrinsic parameter-distance bound. -/
def lift (site : Fin 2) (parameter : Canonical) (direction : UnitVertex)
    (regular : parameter ≠ criticalValue site)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 16 : Fraction.Rational)) :
    Lift (point site parameter direction regular bound)
      (UnitRoot.owner site (point site parameter direction regular bound).base (point_inside _ _ _ regular bound)) :=
  Lift.build (point site parameter direction regular bound) (point_inside _ _ _ regular bound)

/-- The actual signed cubic channels of the four waist pieces join and close as the same retained programs. -/
theorem values_join (site : Fin 2) (parameter : Canonical) (regular : parameter ≠ criticalValue site)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 16 : Fraction.Rational)) :
    (lift site parameter (direction .first 1) regular bound).value =
        (lift site parameter (direction .second 0) regular bound).value ∧
      (lift site parameter (direction .second 1) regular bound).value =
        (lift site parameter (direction .third 0) regular bound).value ∧
      (lift site parameter (direction .third 1) regular bound).value =
        (lift site parameter (direction .fourth 0) regular bound).value ∧
      (lift site parameter (direction .fourth 1) regular bound).value =
        (lift site parameter (direction .first 0) regular bound).value :=
  ⟨congrArg (fun input => (lift site parameter input regular bound).value) directions_join.1,
    congrArg (fun input => (lift site parameter input regular bound).value) directions_join.2.1,
    congrArg (fun input => (lift site parameter input regular bound).value) directions_join.2.2.1,
    congrArg (fun input => (lift site parameter input regular bound).value) directions_join.2.2.2⟩

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Waist

end
