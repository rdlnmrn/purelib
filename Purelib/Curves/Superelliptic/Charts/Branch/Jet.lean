module

public import Purelib.Curves.Superelliptic.Charts.Branch
public import Purelib.RootIsolation.Track.Inverse.Power
public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Jet
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
public import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
public import Purelib.Approximation.Gaussian.Division.Cancellation
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.RootIsolation.Track

/-!
# Progressive jets of the complete original branch-coordinate family

The original branch coordinates remain indices of each jet. Higher-degree
jets consume their original inverse sample caches; the exact affine terminal
uses its original center and leading coefficient. Every positive sheet count
uses the same displayed power jet and finite request trace interface.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Calculus.Jet.Progressive.Quadratic

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {firstPoint secondPoint : Gaussian.Basic.Canonical}
  {firstInside : (neighborhoods.box index).Contains firstPoint}
  {secondInside : (neighborhoods.box index).Contains secondPoint}

namespace Coordinate

/-- The actual branch-coordinate derivative is the original monomial derivative times its prepared inverse derivative.
-/
@[expose] def slope {point : Gaussian.Basic.Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : Coordinate neighborhoods index point inside) : CoherentNamed :=
  CoherentNamed.mul (CoherentNamed.Coherence.exact ((sheets : Gaussian.Basic.Canonical) * point ^ (sheets - 1)))
    coordinate.inverseDerivative

end Coordinate

/-- The original branch coordinate box has one point-independent quadratic factor.

The affine terminal uses the original reciprocal leading coefficient and
power Taylor bound. Higher-degree occurrences use their original source
derivative margin, inverse factor and positive-power box bounds.
-/
@[expose] def quadraticFactor (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree) :
    Fraction.Rational := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          exact Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
            (Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩) linearBox *
              Gaussian.Basic.Canonical.normSq realization.down.leading⁻¹
      | higher _ _ => exact (realization.get index).powerFactor ⟨sheets, positive⟩

/-- The inverse-jet data belonging to two original branch-coordinate programs.

The original affine terminal needs no residual sampling floor. Higher-degree
occurrences retain their exact target-increment inverse jet on the same two
original coordinate caches and the same original small source neighborhood.
-/
@[expose] def JetData (first : Coordinate neighborhoods index firstPoint firstInside)
    (second : Coordinate neighborhoods index secondPoint secondInside) : Type := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact PUnit
      | higher _ _ =>
          exact Inverse.Neighborhood.TargetJet
            (neighborhood := realization.get index)
            (firstInside := (realization.get index).fibre.power_inside ⟨sheets, positive⟩ firstPoint firstInside)
            (secondInside := (realization.get index).fibre.power_inside ⟨sheets, positive⟩ secondPoint secondInside)
            first.original second.original

set_option genInjectivity false in
/-- A retained progressive branch jet at two original branch-coordinate programs.

The original family, occurrence and both coordinate programs remain indices.
The cached power coefficient and original inverse-jet data are consumed by
every certificate and by comparisons to the same original coordinate names.
-/
structure Jet (first : Coordinate neighborhoods index firstPoint firstInside)
    (second : Coordinate neighborhoods index secondPoint secondInside) where
  /-- The cached Taylor coefficient of the original sheet power on its original coordinate box. -/
  coefficient : Fraction.Rational
  /-- The coefficient belongs to the original sheet power and branch coordinate box. -/
  coefficient_eq : coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩) (neighborhoods.box index)
  /-- The inverse-jet data consume the same two original coordinate caches. -/
  original : JetData first second

constructive_injectivity Jet

namespace Jet

/-- Prepare a branch jet using the supplied original power coefficient and both retained coordinate programs.

The displayed coefficient identity retains the original sheet power and
coordinate box. The same two original inverse caches supply every target
jet; no coefficient fold is repeated when a prepared family supplies it.
-/
@[expose] def ofCoefficient (first : Coordinate neighborhoods index firstPoint firstInside)
    (second : Coordinate neighborhoods index secondPoint secondInside) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩) (neighborhoods.box index)) :
    Jet first second where
  coefficient := coefficient
  coefficient_eq := coefficient_eq
  original := by
    cases neighborhoods with
    | mk positive roots preparation realization =>
        cases roots with
        | terminal _ _ => exact .unit
        | higher _ _ =>
            exact Inverse.Neighborhood.TargetJet.ofCoordinates
              (neighborhood := realization.get index)
              (firstInside := (realization.get index).fibre.power_inside ⟨sheets, positive⟩ firstPoint firstInside)
              (secondInside := (realization.get index).fibre.power_inside ⟨sheets, positive⟩ secondPoint secondInside)
              first.original second.original

/-- Prepare a branch jet from the same two retained coordinate programs, including the exact affine terminal. -/
@[expose] def ofCoordinates (first : Coordinate neighborhoods index firstPoint firstInside)
    (second : Coordinate neighborhoods index secondPoint secondInside) : Jet first second :=
  ofCoefficient first second (Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 ⟨sheets, neighborhoods.sheetsPositive⟩) (neighborhoods.box index)) rfl

variable {first : Coordinate neighborhoods index firstPoint firstInside}
  {second : Coordinate neighborhoods index secondPoint secondInside}

/-- Compute the branch-jet uniform factor from its same retained power and inverse coefficients. -/
@[expose] def uniformFactor (jet : Jet first second) : Fraction.Rational := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact jet.coefficient * Gaussian.Basic.Canonical.normSq realization.down.leading⁻¹
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.uniformFactor

/-- The cached branch-jet factor equals the original box's point-independent factor. -/
theorem uniformFactor_eq (jet : Jet first second) : jet.uniformFactor = neighborhoods.quadraticFactor index := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          change jet.coefficient * Gaussian.Basic.Canonical.normSq realization.down.leading⁻¹ = _
          rw [jet.coefficient_eq]
          rfl
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.uniformFactor_eq

/-- Construct all five progressive channels at the exact displayed branch-coordinate increment.

Both the affine terminal and persistent higher-degree inverses consume the
same original positive-power Taylor certificate. The higher-degree case
composes the original target jet without recomputing either coordinate cache.
-/
@[expose] def trace (jet : Jet first second) : Trace (fun _ => firstPoint - secondPoint) := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          let inner := Power.Gaussian.quadraticJet ⟨sheets, positive⟩ linearBox jet.coefficient jet.coefficient_eq
            firstPoint secondPoint firstInside secondInside
          exact Trace.exact (realization.down.inverseJet terminal.point inner)
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.uniformTrace

/-- Every original branch-trace sample consumes the same cached uniform factor. -/
theorem trace_factor (jet : Jet first second) (stage : Nat) :
    (jet.trace.certificate stage).factor = jet.uniformFactor := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ => rfl
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.uniformTrace_factor stage

/-- The branch-jet output agrees with its same original retained first coordinate. -/
@[expose] def trace_output_equivalent (jet : Jet first second) :
    NamedEquivalent jet.trace.outputApproximation.toNamed first.value.name := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          let output := realization.down.inverseAt terminal.point (firstPoint ^ sheets)
          exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
            (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.outputApproximation
              (Sequence.Constant.constantApproximation output) (by intro stage; rfl))).trans
            (Sequence.Name.Exact.exact_toConstantNamed output).symm
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.trace_output_equivalent

/-- The branch-jet base agrees with its same original retained second coordinate. -/
@[expose] def trace_base_equivalent (jet : Jet first second) :
    NamedEquivalent jet.trace.baseApproximation.toNamed second.value.name := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          let base := realization.down.inverseAt terminal.point (secondPoint ^ sheets)
          exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
            (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.baseApproximation
              (Sequence.Constant.constantApproximation base) (by intro stage; rfl))).trans
            (Sequence.Name.Exact.exact_toConstantNamed base).symm
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.trace_base_equivalent

/-- The branch-jet slope agrees with the actual derivative of its same original base coordinate.

The original sheet power supplies its exact monomial derivative. The
original retained polynomial derivative supplies its prepared reciprocal;
finite sample comparisons establish their product for both the affine
terminal and the persistent higher-degree inverse programs.
-/
@[expose] def trace_slope_equivalent (jet : Jet first second) :
    NamedEquivalent jet.trace.slopeApproximation.toNamed second.slope.name := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ _ =>
          let scalar := (sheets : Gaussian.Basic.Canonical) * secondPoint ^ (sheets - 1)
          let inverse := CoherentNamed.Coherence.exact realization.down.leading⁻¹
          have cancels : NamedEquivalent (CoherentNamed.mul second.derivative inverse).name
              (Name.Basic.Named.exact 1) := by
            have product := Name.Coherent.Exact.Arithmetic.exact_mul realization.down.leading realization.down.leading⁻¹
            rw [Gaussian.Basic.Canonical.mul_inv_cancel _ realization.down.leadingNonzero] at product
            exact product
          have preparedCancels :=
            (Name.Coherent.Arithmetic.Product.Laws.coherentMul_comm second.derivative second.inverseDerivative).trans
              (Division.Cancellation.reciprocal_mul_cancel second.derivative second.apart)
          have inverseComparison := Division.Cancellation.coherentMul_cancel_left second.derivative inverse
            second.inverseDerivative second.apart (cancels.trans preparedCancels.symm)
          let reading := scalar * realization.down.leading⁻¹
          have actual : NamedEquivalent jet.trace.slopeApproximation.toNamed (Name.Basic.Named.exact reading) :=
            (Sequence.Name.Equivalence.approximationEquivalent_toNamed
              (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.slopeApproximation
                (Sequence.Constant.constantApproximation reading) (by
                  intro stage
                  change (Dense.Gaussian.GCD.derivative
                      (Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩)).eval secondPoint *
                    realization.down.leading⁻¹ =
                    reading
                  rw [Power.Gaussian.derivative_eval]))).trans
              (Sequence.Name.Exact.exact_toConstantNamed reading).symm
          exact actual.trans ((Name.Coherent.Exact.Arithmetic.exact_mul scalar realization.down.leading⁻¹).symm.trans
            (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
              (CoherentNamed.Coherence.exact scalar) (CoherentNamed.Coherence.exact scalar)
              inverse second.inverseDerivative (NamedEquivalent.refl _) inverseComparison))
      | higher _ _ =>
          let retained : Inverse.Neighborhood.PowerJet (neighborhood := realization.get index)
              (degree := ⟨sheets, positive⟩) (firstInside := firstInside) (secondInside := secondInside)
              first.original second.original :=
            { coefficient := jet.coefficient
              coefficient_eq := jet.coefficient_eq
              outer := jet.original }
          exact retained.trace_slope_equivalent

end Jet

end Purelib.Curves.Superelliptic.Branches.Neighborhoods
