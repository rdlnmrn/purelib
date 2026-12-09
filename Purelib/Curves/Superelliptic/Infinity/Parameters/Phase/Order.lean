module

import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Products
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Products.Banks

import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Orbit order of the actual infinity phase

The same saved m-circuit supplies its factor to the ramification-divisor
power. The resulting unit factor acts by actual product selection in the
supplied parameter-root frame. Original products, selected indices and
both numerical inverse vectors remain retained; no cyclic index order or
directed perimeter action is assumed.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Unit.Chain.Basic
open Purelib.RootIsolation.Progressive.Power.Frame.Preparation (Prepared)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentCoordinates.ReciprocalPreparation.OuterRadius

section Parameters

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {extra : Option (List Fraction.Rational)}
  {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

namespace ParameterRoots

namespace PhaseProducts

variable {phase : ParameterPhase prepared} {roots : payment.ParameterRoots point outside requested}

/-- An actual phase-ordered view of the same saved permutation and original root indices.

The supplied base determines one retained first-return orbit. The existing
root indices are read from that same saved label list; an original finite
bijection and its two saved vectors retain this numerical correspondence.
This is an orbit coordinate view, not a replacement native label action.
-/
abbrev Order (saved : PhaseProducts phase roots) (base : Fin roots.degree.val.value) :=
  (orbit : {value : saved.matching.Orbit base // value.labels.length = roots.degree.val.value}) ×
    (original : Bijection roots.degree.val.value roots.degree.val.value) ×
      {_values : Bijection.Values original // ∀ position, original.forward position =
        orbit.val.get (Fin.cast orbit.property.symm position)}

/-- Retain one actual phase orbit and both index directions from that same stored orbit list.

The original permutation is traversed once to materialize its orbit. A
bounded completion inverts the actual list lookup, then the original Values
construction saves both maps. Future order lookups use those same vectors;
no root selection, parameter preparation or future observation is computed.
-/
def prepareOrder (saved : PhaseProducts phase roots) (base : Fin roots.degree.val.value) : Order saved base := by
  let orbit := Bijection.Orbit.ofPermutation saved.matching base
  have full : orbit.labels.length = roots.degree.val.value :=
    (saved.orbit_length base orbit).trans roots.degree.property.symm
  let map := fun position : Fin roots.degree.val.value => orbit.get (Fin.cast full.symm position)
  have mapRead (position : Fin roots.degree.val.value) :
      map position = Bijection.iterateForward saved.matching position.val base := orbit.get_eq _
  have injective : Function.Injective map := by
    intro first last same
    exact Bijection.Cycle.orbit_injective saved.singleCycle base
      ((mapRead first).symm.trans (same.trans (mapRead last)))
  let original := Bijection.ofInjectiveEndomap map injective
  exact ⟨⟨orbit, full⟩, original, ⟨Bijection.prepareValues original,
    Bijection.ofInjectiveEndomap_forward map injective⟩⟩

namespace Order

variable {saved : PhaseProducts phase roots} {base : Fin roots.degree.val.value}

/-- Read the same stored actual phase orbit and its complete original-count identity. -/
@[expose] def orbit (order : Order saved base) :
    {value : saved.matching.Orbit base // value.labels.length = roots.degree.val.value} := order.1

/-- Read the original completed correspondence from orbit positions to original root indices. -/
@[expose] def original (order : Order saved base) : Bijection roots.degree.val.value roots.degree.val.value :=
  order.2.1

/-- Read the same retained forward and inverse numerical order vectors. -/
@[expose] def values (order : Order saved base) : Bijection.Values order.original := order.2.2.val

/-- Recover the actual order correspondence from its same two saved numerical vectors. -/
@[expose] def matching (order : Order saved base) : Bijection roots.degree.val.value roots.degree.val.value :=
  order.values.toBijection order.original

/-- Each saved order position reads the original root index at the same stored orbit occurrence. -/
theorem forward (order : Order saved base) (position : Fin roots.degree.val.value) :
    order.matching.forward position = order.orbit.val.get (Fin.cast order.orbit.property.symm position) :=
  (Bijection.Values.toBijection_forward order.original order.values position).trans
    ((order.values.forward_eq position).trans (order.2.2.property position))

/-- The saved order correspondence follows actual original phase iterations from its retained base. -/
theorem forward_iterate (order : Order saved base) (position : Fin roots.degree.val.value) :
    order.matching.forward position = Bijection.iterateForward saved.matching position.val base :=
  (order.forward position).trans (order.orbit.val.get_eq _)

/-- Transporting an actual orbit position reads its same original stored root index. -/
theorem at_orbit (order : Order saved base) (position : Fin order.orbit.val.labels.length) :
    order.matching.forward (Fin.cast order.orbit.property position) = order.orbit.val.get position :=
  (order.forward (Fin.cast order.orbit.property position)).trans
    (congrArg order.orbit.val.get (Fin.ext rfl))

/-- Cyclic successor in the new orbit view agrees with the actual selected phase action on original root indices.

Only this retained orbit coordinate is advanced. The original nativeIndex,
component positions and their physical owner interpretation remain unchanged.
-/
theorem successor (order : Order saved base) (position : Fin order.orbit.val.labels.length) :
    saved.matching.forward (order.matching.forward (Fin.cast order.orbit.property position)) =
      order.matching.forward (Fin.cast order.orbit.property
        (Successor.cyclicSuccessor order.orbit.val.labels_positive position)) :=
  (congrArg saved.matching.forward (order.at_orbit position)).trans
    ((order.orbit.val.successor position).trans (order.at_orbit _).symm)

/-- The actual parameter at a saved order position is its retained base multiplied by the original m-phase power.

The exponent is d times that actual orbit position. Both original parameter
programs and the same saved m-circuit phase remain values in the comparison;
there is no equal-clock assertion or directed geometric loop attachment.
-/
def parameter_equivalent (order : Order saved base) (position : Fin roots.degree.val.value) :
    NamedEquivalent
      (CoherentNamed.ofApproximation (roots.parameter (order.matching.forward position)).toApproximation).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation (roots.parameter base).toApproximation)
        (Coherent.Power.namedPower phase.original.val.programs.values.value.val
          (curve.ramificationDivisor * position.val))).name := by
  let source := CoherentNamed.ofApproximation (roots.parameter base).toApproximation
  let originalPhase := phase.original.val.programs.values.value.val
  let divisorPower := Coherent.Power.namedPower phase.value.val position.val
  let originalPower := Coherent.Power.namedPower originalPhase (curve.ramificationDivisor * position.val)
  have selected := (saved.parameter_iterate position.val base).transport
    (congrArg (fun index : Fin roots.degree.val.value =>
      (CoherentNamed.ofApproximation (roots.parameter index).toApproximation).name)
        (order.forward_iterate position).symm) rfl
  have powers : NamedEquivalent divisorPower.name originalPower.name :=
    ((NamedEquivalent.refl divisorPower.name).transport rfl
      (congrArg (fun value : CoherentNamed => (Coherent.Power.namedPower value position.val).name)
        phase.value.property)).trans
          (Coherent.Power.namedPower_compose originalPhase curve.ramificationDivisor position.val)
  exact selected.trans (Congruence.coherentMul_respects source source divisorPower originalPower
    (NamedEquivalent.refl _) powers)

end Order

end PhaseProducts

end ParameterRoots

end Parameters

end ComponentCoordinates.ReciprocalPreparation.OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
