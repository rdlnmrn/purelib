module
public import Purelib.Geometry.Rational.Affine.ParameterSubdivision

public import Purelib.Roots.Power.PowerTraversal

/-! # The original initial point of a retained anchored point path -/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior.AnchoredPointPath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Roots.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The supplied initial point with its exact retained program identity. -/
@[expose] public def InitialPoint {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside)
    (initialProgram : InteriorStep.Cached.Program initial)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) : Type _ :=
  {value : EndpointPoint bridge inputs denominator apart anchor ⟨0, InteriorStep.zero_inside⟩ //
    value = AnchoredPoint.ofProgram initial initialProgram denominator apart anchor}

/-- Read the original initial point and program identity without consulting any other clock. -/
@[expose] public def initialPoint {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside)
    (initialProgram : InteriorStep.Cached.Program initial)
    (terminal : InteriorStep.Cached bridge inputs 1 InteriorStep.one_inside)
    (terminalProgram : InteriorStep.Cached.Program terminal)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Subdivision.Endpoint)
    (path : AnchoredPointPath bridge inputs initial initialProgram terminal terminalProgram denominator apart anchor
      requested targetStart sourceStart targets) :
    InitialPoint bridge inputs initial initialProgram denominator apart anchor :=
  path.startPoint

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior.AnchoredPointPath
