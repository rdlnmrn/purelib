module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse
import Purelib.RootIsolation.Owner.Local.Track
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian

/-!
# Small inverse neighborhoods from original winding tracks

An original track refines its own initial occurrence to the computed Taylor
budget. Its retained state supplies the same branch owner, local derivative
margin and constant-fibre neighborhood. The original ambient Taylor bound is
cached outside entry-producing functions and reused through exact identities.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}

set_option genInjectivity false in
/-- A small original branch occurrence with its constant-fibre inverse neighborhood and uniform inverse bound.

The original track and ambient separation certificate remain indices. The
refined winding state belongs to that same original occurrence. Its squared
diagonal pays the original polynomial Taylor budget, while its fibre
neighborhood retains the restricted original derivative margin.
-/
structure Neighborhood (track : Basic.WindingOneTrack polynomial ambient)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient) where
  /-- The cached original ambient Taylor-remainder coefficient. -/
  remainder : Fraction.Rational
  /-- The cached coefficient is the original coefficient-fold bound. -/
  remainder_eq : remainder = Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient
  /-- The actual refined winding state of the same original branch occurrence. -/
  state : State.WindingOne.Basic.WindingOneState polynomial ambient
  /-- The retained refined state stays inside the original track's initial occurrence. -/
  refinesInitial : state.box.Refines track.initial.box
  /-- The retained source squared diagonal pays the inverse Taylor budget. -/
  diagonal : state.box.diagonalSq ≤ separation.margin / (4 * remainder)
  /-- The target neighborhood of the same refined source owner and restricted original separation. -/
  fibre : Owner.Local.Fibre.Neighborhood state.localOwner (separation.restrict state.refinesAmbient)

constructive_injectivity Neighborhood

namespace Neighborhood

/-- Construct a small inverse neighborhood using the retained original ambient Taylor coefficient.

The original track performs one refinement of its own initial state. The
computed positive radius pays the squared-diagonal budget without square
roots, and the same refined state supplies the target-fibre construction.
-/
@[expose] def ofBound (track : Basic.WindingOneTrack polynomial ambient)
    (nonzero : polynomial.isZero = false) (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient)
    (remainder : Fraction.Rational)
    (remainder_eq : remainder = Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient) :
    Neighborhood track separation :=
  have remainderPositive : 0 < remainder := by
    rw [remainder_eq]
    exact Bounds.Box.Taylor.denseTaylorRemainderBound_pos polynomial ambient
  let radius := min 1 (separation.margin / (4 * remainder))
  have radiusPositive : 0 < radius := Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct separation.margin_pos
      (Fraction.Order.Arithmetic.mul_pos_direct (by decide) remainderPositive))
  let state := track.refine track.initial radius radiusPositive
  { remainder := remainder
    remainder_eq := remainder_eq
    state := state
    refinesInitial := track.nested track.initial radius radiusPositive
    diagonal := by
      have squareSmall : radius ^ 2 ≤ radius := by
        rw [pow_two]
        exact (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Fraction.Order.Basic.min_le_left _ _) radiusPositive.le).trans_eq (Fraction.Field.one_mul _)
      exact (track.accurate track.initial radius radiusPositive).trans
        (squareSmall.trans (Fraction.Order.Basic.min_le_right _ _))
    fibre := Owner.Local.Fibre.Neighborhood.ofOwner state.localOwner nonzero degreeAtLeastTwo
      (separation.restrict state.refinesAmbient) }

/-- Construct a small inverse neighborhood with the coefficient-computed original ambient Taylor bound. -/
@[expose] def ofTrack (track : Basic.WindingOneTrack polynomial ambient)
    (nonzero : polynomial.isZero = false) (degreeAtLeastTwo : 2 ≤ polynomial.natDegree)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient) :
    Neighborhood track separation :=
  ofBound track nonzero degreeAtLeastTwo separation
    (Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient) rfl

variable {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}

/-- The paid source box gives a uniform inverse-displacement bound under the original residual threshold. -/
theorem inverse_bound (neighborhood : Neighborhood track separation)
    {first second : Gaussian.Basic.Canonical} (firstInside : neighborhood.state.box.Contains first)
    (secondInside : neighborhood.state.box.Contains second)
    (residual : Gaussian.Norm.Basic.normSq (polynomial.eval second) ≤ separation.threshold) :
    Gaussian.Norm.Basic.normSq (first - second) ≤
      4 * Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval second) / separation.margin := by
  apply Bounds.Box.Inverse.normSq_sub_le polynomial neighborhood.state.refinesAmbient
    separation.margin_pos
  · rw [← neighborhood.remainder_eq]
    exact neighborhood.diagonal
  · exact firstInside
  · exact secondInside
  · exact separation.lower (neighborhood.state.refinesAmbient.contains secondInside) residual

/-- Build the uniform inverse first jet from the same retained source box and derivative margin. -/
@[expose] def jet (neighborhood : Neighborhood track separation)
    {first second : Gaussian.Basic.Canonical} (firstInside : neighborhood.state.box.Contains first)
    (secondInside : neighborhood.state.box.Contains second)
    (residual : Gaussian.Norm.Basic.normSq (polynomial.eval second) ≤ separation.threshold) :
    Calculus.Jet.Quadratic.Basic.Certificate (polynomial.eval first - polynomial.eval second) :=
  Bounds.Box.Inverse.inverseJet polynomial neighborhood.state.refinesAmbient separation.margin_pos
    neighborhood.remainder neighborhood.remainder_eq neighborhood.diagonal firstInside secondInside
    (separation.lower (neighborhood.state.refinesAmbient.contains secondInside) residual)

/-- Every retained inverse first jet has the same point-independent coefficient and original derivative margin. -/
theorem jet_factor (neighborhood : Neighborhood track separation)
    {first second : Gaussian.Basic.Canonical} (firstInside : neighborhood.state.box.Contains first)
    (secondInside : neighborhood.state.box.Contains second)
    (residual : Gaussian.Norm.Basic.normSq (polynomial.eval second) ≤ separation.threshold) :
    (neighborhood.jet firstInside secondInside residual).factor =
      16 * neighborhood.remainder / separation.margin ^ 3 := rfl

end Neighborhood

end Purelib.RootIsolation.Track.Inverse
