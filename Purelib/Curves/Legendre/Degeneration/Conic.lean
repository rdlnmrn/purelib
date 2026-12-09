module

public import Purelib.Curves.Legendre.Degeneration.Conic.Point
public import Purelib.Curves.Legendre.Degeneration.Coordinates
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Negation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.Transport
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Norm.Basic

import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original cubic channels constructed from Gaussian conic points

An exact point on the computed conic determines the original displayed cubic
coordinate and one coherent ordinate. Its original signed cofactor owner is
acquired internally and cached once. The forward coordinate programs reuse
that same certificate and recover both original conic coordinates operationally.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Algebra.Field

open Purelib.Data.Rat.Fraction

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence (ownerRootName)
open Purelib.Polynomial.Quadratic
open Purelib.Data.Rat
open Purelib.Geometry.Rational

namespace Lift

/-- The signed cofactor parameter at the same original conic point. -/
@[expose] def cofactor {site : Fin 2} {parameter : Canonical} (point : Point site parameter) : Canonical :=
  (unitPolynomial site).eval point.base

/-- The original signed cofactor owner at the retained conic point. -/
@[expose] def CofactorOwner {site : Fin 2} {parameter : Canonical} (point : Point site parameter) : Type :=
  Owner (cofactor point)

/-- The original complete root certificate at the retained cofactor parameter. -/
@[expose] def CofactorRoot {site : Fin 2} {parameter : Canonical} (point : Point site parameter) : Type 1 :=
  CertifiedSquareRoot.Certificate (cofactor point)

/-- The full cached root is the certificate of the same original cofactor owner. -/
@[expose] def RootEquation {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (unit : CofactorOwner point) (root : CofactorRoot point) : Prop :=
  root = unit.certificate unit.parameterNonzero

/-- The retained ordinate is the product of the same cofactor root and exact conic ordinate. -/
@[expose] def ValueEquation {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (root : CofactorRoot point) (value : CoherentNamed) : Prop :=
  value = root.value.mul (Coherence.exact point.ordinate)

/-- The original cubic equation for the retained ordinate at the same conic point. -/
@[expose] def SquareComparison {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (value : CoherentNamed) : Type :=
  NamedEquivalent (value.mul value).name (Named.exact ((Paths.polynomial parameter).eval point.base))

/-- The forward coordinate programs retain the same original cubic ordinate and cofactor owner. -/
@[expose] def Coordinates {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (value : CoherentNamed) (unit : CofactorOwner point) : Type 1 :=
  CoordinateChannels site parameter point.base value unit

/-- The forward coordinate construction consumes the same complete cached root certificate. -/
@[expose] def CoordinateRootEquation {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (value : CoherentNamed) (unit : CofactorOwner point) (coordinates : Coordinates point value unit)
    (root : CofactorRoot point) : Prop := coordinates.unitRoot = root

/-- The first forward coordinate recovers the same original conic input. -/
@[expose] def PlusComparison {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (value : CoherentNamed) (unit : CofactorOwner point) (coordinates : Coordinates point value unit) : Type :=
  NamedEquivalent coordinates.plus.name (Named.exact point.plus)

/-- The second forward coordinate recovers the same original conic input. -/
@[expose] def MinusComparison {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (value : CoherentNamed) (unit : CofactorOwner point) (coordinates : Coordinates point value unit) : Type :=
  NamedEquivalent coordinates.minus.name (Named.exact point.minus)

end Lift

section

attribute [local irreducible] Lift.cofactor Lift.CofactorOwner Lift.CofactorRoot Lift.Coordinates
  Lift.RootEquation Lift.ValueEquation Lift.SquareComparison
  Lift.CoordinateRootEquation Lift.PlusComparison Lift.MinusComparison

set_option genInjectivity false in
/-- Owner-identity, cofactor-root, value-product and coordinate-root laws for `Lift`. -/
structure LiftLaws {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (unit : Lift.CofactorOwner point) (unitOwner : Lift.CofactorOwner point)
    (unitRoot : Lift.CofactorRoot point) (value : CoherentNamed)
    (coordinates : Lift.Coordinates point value unitOwner) : Prop where
  /-- The cache is the complete original supplied owner at that same coordinate. -/
  unitOwner_eq : unitOwner = unit
  /-- The cache belongs to the exact retained owner. -/
  unitRoot_eq : Lift.RootEquation point unitOwner unitRoot
  /-- The program multiplies the same cofactor channel by the recovered exact conic ordinate. -/
  value_eq : Lift.ValueEquation point unitRoot value
  /-- The forward construction consumes the identical retained cofactor certificate. -/
  coordinates_unitRoot : Lift.CoordinateRootEquation point value unitOwner coordinates unitRoot

set_option genInjectivity false in
/-- Actual original cubic channels and forward coordinates retaining one exact Gaussian conic point.

The original conic inputs remain indices. The signed cofactor owner, its full
certificate and actual cubic ordinate are cached once; both the curve-square
comparison and the forward conic comparisons consume those same data.
-/
structure Lift {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (unit : Lift.CofactorOwner point) where
  /-- The actual original signed cofactor owner at the recovered cubic coordinate. -/
  unitOwner : Lift.CofactorOwner point
  /-- The full original cofactor certificate cached on that owner. -/
  unitRoot : Lift.CofactorRoot point
  /-- The actual original cubic ordinate program. -/
  value : CoherentNamed
  /-- The original cubic equation holds for the retained actual ordinate. -/
  square : Lift.SquareComparison point value
  /-- The actual forward coordinate programs of this same original cubic point. -/
  coordinates : Lift.Coordinates point value unitOwner
  /-- The first forward program recovers the original first conic input operationally. -/
  plus_agrees : Lift.PlusComparison point value unitOwner coordinates
  /-- The second forward program recovers the original second conic input operationally. -/
  minus_agrees : Lift.MinusComparison point value unitOwner coordinates
  /-- Owner-identity, cofactor-root, value-product and coordinate-root laws for this lift. -/
  laws : LiftLaws point unit unitOwner unitRoot value coordinates

constructive_injectivity Lift

end

namespace Lift

/-- The cache is the complete original supplied owner at that same coordinate. -/
theorem unitOwner_eq {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : CofactorOwner point} (lift : Lift point unit) :
    lift.unitOwner = unit :=
  lift.laws.unitOwner_eq

/-- The cache belongs to the exact retained owner. -/
theorem unitRoot_eq {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : CofactorOwner point} (lift : Lift point unit) :
    RootEquation point lift.unitOwner lift.unitRoot :=
  lift.laws.unitRoot_eq

/-- The program multiplies the same cofactor channel by the recovered exact conic ordinate. -/
theorem value_eq {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : CofactorOwner point} (lift : Lift point unit) :
    ValueEquation point lift.unitRoot lift.value :=
  lift.laws.value_eq

/-- The forward construction consumes the identical retained cofactor certificate. -/
theorem coordinates_unitRoot {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : CofactorOwner point} (lift : Lift point unit) :
    CoordinateRootEquation point lift.value lift.unitOwner lift.coordinates lift.unitRoot :=
  lift.laws.coordinates_unitRoot

/-- Construct actual cubic channels from an original conic point and exact cached cofactor certificate.

The full supplied owner may be an actual transported occurrence. Its cached
certificate is passed unchanged to the forward constructor; exact conic
algebra and the original cubic factorization derive the curve equation and
both forward comparisons without another root isolation or supplied sample bounds.
-/
def ofRoot {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (unit : Owner ((unitPolynomial site).eval point.base))
    (unitRoot : CertifiedSquareRoot.Certificate ((unitPolynomial site).eval point.base))
    (unitRoot_eq : unitRoot = unit.certificate unit.parameterNonzero) : Lift point unit := by
  let unitOwner := unit
  let exactOrdinate := Coherence.exact point.ordinate
  let value := unitRoot.value.mul exactOrdinate
  have ordinateSquare : NamedEquivalent (exactOrdinate.mul exactOrdinate).name
      (Named.exact (point.ordinate ^ 2)) := by
    rewrite [pow_two]
    exact Name.Coherent.Exact.Arithmetic.exact_mul _ _
  have originalProduct := point.cubic
  have square : NamedEquivalent (value.mul value).name
      (Named.exact ((Paths.polynomial parameter).eval point.base)) :=
    (Product.Laws.coherentMul_squares_interchange unitRoot.value exactOrdinate).symm.trans
      ((Product.Congruence.coherentMul_respects (unitRoot.value.mul unitRoot.value)
        (Coherence.exact ((unitPolynomial site).eval point.base)) (exactOrdinate.mul exactOrdinate)
        (Coherence.exact (point.ordinate ^ 2)) unitRoot.square ordinateSquare).trans
        (NamedEquivalent.transport rfl (congrArg Named.exact originalProduct)
          (Name.Coherent.Exact.Arithmetic.exact_mul _ _)))
  let coordinates := CoordinateChannels.ofRoot site parameter point.base value square unitOwner unitRoot unitRoot_eq
  have rootEq : coordinates.unitRoot = unitRoot := CoordinateChannels.ofRoot_unitRoot _ _ _ _ _ _ _ _
  have normalized : NamedEquivalent coordinates.ordinate.name exactOrdinate.name := by
    have recovered := coordinates.recovers
    rewrite [rootEq] at recovered
    have returnValue := (Product.Laws.coherentMul_comm
      unitRoot.value coordinates.ordinate).trans recovered
    exact Division.Cancellation.coherentMul_cancel_left unitRoot.value coordinates.ordinate exactOrdinate
      unitRoot.apart returnValue
  have first : NamedEquivalent coordinates.plus.name (Named.exact point.plus) := by
    rewrite [coordinates.plus_eq, point.coordinate_base]
    exact (Sum.Congruence.coherentAdd_respects (Coherence.exact point.abscissa)
      (Coherence.exact point.abscissa) coordinates.ordinate exactOrdinate (NamedEquivalent.refl _) normalized).trans
      (NamedEquivalent.transport rfl (congrArg Named.exact point.plus_eq)
        (Name.Coherent.Exact.Arithmetic.exact_add _ _))
  have second : NamedEquivalent coordinates.minus.name (Named.exact point.minus) := by
    rewrite [coordinates.minus_eq, point.coordinate_base]
    have negative := Coherent.Additive.coherentNeg_respects coordinates.ordinate exactOrdinate normalized
    have replace := Sum.Congruence.coherentAdd_respects (Coherence.exact point.abscissa)
      (Coherence.exact point.abscissa) coordinates.ordinate.neg exactOrdinate.neg (NamedEquivalent.refl _) negative
    have exactNegative := Arithmetic.Neg.exactNeg point.ordinate
    have exactSum := Sum.Congruence.coherentAdd_respects (Coherence.exact point.abscissa)
      (Coherence.exact point.abscissa) exactOrdinate.neg (Coherence.exact (-point.ordinate))
      (NamedEquivalent.refl _) exactNegative
    have scalar : point.abscissa + -point.ordinate = point.minus := by
      calc
        _ = point.abscissa - point.ordinate := by ring1
        _ = point.minus := point.minus_eq
    exact replace.trans (exactSum.trans (NamedEquivalent.transport rfl (congrArg Named.exact scalar)
      (Name.Coherent.Exact.Arithmetic.exact_add _ _)))
  exact
    { unitOwner := unitOwner
      unitRoot := unitRoot
      value := value
      square := square
      coordinates := coordinates
      plus_agrees := first
      minus_agrees := second
      laws :=
        { unitOwner_eq := rfl
          unitRoot_eq := unitRoot_eq
          value_eq := rfl
          coordinates_unitRoot := rootEq } }

/-- The general cubic lift retains the exact full supplied cofactor certificate. -/
theorem ofRoot_unitRoot {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (unit : Owner ((unitPolynomial site).eval point.base))
    (unitRoot : CertifiedSquareRoot.Certificate ((unitPolynomial site).eval point.base))
    (unitRoot_eq : unitRoot = unit.certificate unit.parameterNonzero) :
    (ofRoot point unit unitRoot unitRoot_eq).unitRoot = unitRoot := by
  unfold ofRoot
  rfl

/-- Construct actual cubic channels while acquiring the supplied full cofactor owner's certificate once. -/
def ofUnit {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (unit : Owner ((unitPolynomial site).eval point.base)) : Lift point unit :=
  ofRoot point unit (unit.certificate unit.parameterNonzero) rfl

/-- Construct an actual cubic lift by acquiring the original signed cofactor owner internally on its spatial patch. -/
def build {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (inside : (spatialBox site).Contains point.base) : Lift point (UnitRoot.owner site point.base inside) :=
  ofUnit point (UnitRoot.owner site point.base inside)

/-- Read the retained cofactor certificate on its complete original owner index. -/
theorem unitRoot_name {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : Owner ((unitPolynomial site).eval point.base)} (lift : Lift point unit) :
    lift.unitRoot.value.name = ownerRootName unit.parameterNonzero unit := by
  rewrite [lift.unitRoot_eq, lift.unitOwner_eq]
  rfl

/-- Read the actual paired product state beneath the original complete cubic channel. -/
@[expose] def productState {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : Owner ((unitPolynomial site).eval point.base)} (lift : Lift point unit)
    (state : lift.value.name.process.State) :
    (lift.unitRoot.value.mul (Coherence.exact point.ordinate)).name.process.State :=
  CoherentNamed.castState lift.value_eq state

/-- Every actual cubic candidate retains its original cofactor candidate and the same exact conic ordinate. -/
theorem candidate_factors {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : Owner ((unitPolynomial site).eval point.base)} (lift : Lift point unit)
    {state : lift.value.name.process.State} {candidate : Canonical}
    (possible : lift.value.name.process.Possible state candidate) :
    ∃ cofactor : Canonical,
      lift.unitRoot.value.name.process.Possible (lift.productState state).1 cofactor ∧
        candidate = cofactor * point.ordinate := by
  have original := CoherentNamed.possible_castState lift.value_eq state possible
  rcases original with ⟨cofactor, ordinate, cofactorPossible, ordinatePossible, equal⟩
  change ordinate = point.ordinate at ordinatePossible
  exact ⟨cofactor, cofactorPossible, equal.trans (congrArg (fun value => cofactor * value) ordinatePossible)⟩

/-- A possible original cofactor reading gives a possible reading of the same complete cubic product channel. -/
theorem product_possible {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : Owner ((unitPolynomial site).eval point.base)} (lift : Lift point unit)
    {state : lift.unitRoot.value.name.process.State} {candidate : Canonical}
    (possible : lift.unitRoot.value.name.process.Possible state candidate) :
    lift.value.name.process.Possible
      (CoherentNamed.castState lift.value_eq.symm ⟨state, (Coherence.exact point.ordinate).name.state⟩)
      (candidate * point.ordinate) :=
  CoherentNamed.possible_castState lift.value_eq.symm _
    ⟨candidate, point.ordinate, possible, rfl, rfl⟩

/-- The exact conic factor scales the actual retained cofactor-state radius in the same original cubic product.

Only the original complete value equation transports the supplied state.
The exact ordinate has zero radius, so the original multiplication ball
reduces to its actual single moving-factor term; no root is sampled again.
-/
theorem product_radius {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : Owner ((unitPolynomial site).eval point.base)} (lift : Lift point unit)
    (state : lift.unitRoot.value.name.process.State) :
    (lift.value.name.process.ball (CoherentNamed.castState lift.value_eq.symm
      ⟨state, (Coherence.exact point.ordinate).name.state⟩)).radiusSq =
        4 * (lift.unitRoot.value.name.process.ball state).radiusSq * Norm.Basic.normSq point.ordinate := by
  have transported := congrArg (fun ball : Enclosure.Ball => ball.radiusSq)
    (CoherentNamed.castState_ball lift.value_eq.symm ⟨state, (Coherence.exact point.ordinate).name.state⟩)
  exact transported.trans (by
    change 4 * ((lift.unitRoot.value.name.process.ball state).radiusSq * Norm.Basic.normSq point.ordinate +
      Norm.Basic.normSq (lift.unitRoot.value.name.process.ball state).center * 0) +
      2 * ((lift.unitRoot.value.name.process.ball state).radiusSq * 0) = _
    ring1)

/-- A comparison of the two retained cofactor channels compares the two original cubic lift channels. -/
def value_agrees {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {firstUnit secondUnit : Owner ((unitPolynomial site).eval point.base)}
    (first : Lift point firstUnit) (second : Lift point secondUnit)
    (unit : NamedEquivalent first.unitRoot.value.name second.unitRoot.value.name) :
    NamedEquivalent first.value.name second.value.name := by
  rewrite [first.value_eq, second.value_eq]
  exact Product.Congruence.coherentMul_respects _ _ _ _ unit (NamedEquivalent.refl _)

/-- Construct original cubic channels from bounded conic inputs with internally derived patch clearance. -/
def onPatch {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (parameterInside : (parameterBox site).Contains parameter)
    (plusInside : coordinateBox.Contains point.plus) (minusInside : coordinateBox.Contains point.minus) :
    Lift point (UnitRoot.owner site point.base (point.base_inside parameterInside plusInside minusInside)) :=
  build point (point.base_inside parameterInside plusInside minusInside)

/-- Coordinate exchange preserves the actual cached cofactor channel of two original signed cubic lifts. -/
theorem exchange_unitRoot_value {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {inside : (spatialBox site).Contains point.base} {exchangedInside : (spatialBox site).Contains point.exchange.base}
    (original : Lift point (UnitRoot.owner site point.base inside))
    (exchanged : Lift point.exchange (UnitRoot.owner site point.exchange.base exchangedInside)) :
    exchanged.unitRoot.value = original.unitRoot.value := by
  rewrite [exchanged.unitRoot_eq, original.unitRoot_eq, exchanged.unitOwner_eq, original.unitOwner_eq]
  let channel (value : Canonical) (admission : (spatialBox site).Contains value) :=
    let owner := UnitRoot.owner site value admission
    (owner.certificate owner.parameterNonzero).value
  have same (first last : Canonical) (equal : first = last)
      (firstInside : (spatialBox site).Contains first) (lastInside : (spatialBox site).Contains last) :
      channel first firstInside = channel last lastInside := by
    cases equal
    rfl
  exact same _ _ point.exchange_base exchangedInside inside

/-- The actual cubic channel of an exchanged conic lift agrees with the negated original cubic channel.

Both original lift owners and caches remain inputs. Their supplied cofactor
comparison and exact exchanged ordinate determine the shared operational
product-negation comparison, including zero ordinates.
-/
def exchange_value_agrees {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {unit : Owner ((unitPolynomial site).eval point.base)}
    {exchangedUnit : Owner ((unitPolynomial site).eval point.exchange.base)}
    (original : Lift point unit) (exchanged : Lift point.exchange exchangedUnit)
    (unitAgreement : NamedEquivalent exchanged.unitRoot.value.name original.unitRoot.value.name) :
    NamedEquivalent exchanged.value.name original.value.neg.name := by
  rewrite [exchanged.value_eq, original.value_eq, point.exchange_ordinate]
  have changeRoot := Product.Congruence.coherentMul_respects
    exchanged.unitRoot.value original.unitRoot.value (Coherence.exact (-point.ordinate))
    (Coherence.exact (-point.ordinate)) unitAgreement (NamedEquivalent.refl _)
  have changeFactor := Product.Congruence.coherentMul_respects
    original.unitRoot.value original.unitRoot.value (Coherence.exact (-point.ordinate))
    (Coherence.exact point.ordinate).neg (NamedEquivalent.refl _) (Arithmetic.Neg.exactNeg point.ordinate).symm
  exact changeRoot.trans (changeFactor.trans (Product.Negation.neg_right _ _))

/-- Original signed patch lifts derive their exchanged cubic-channel agreement internally from their same base. -/
def exchange_patch_agrees {site : Fin 2} {parameter : Canonical} {point : Point site parameter}
    {inside : (spatialBox site).Contains point.base} {exchangedInside : (spatialBox site).Contains point.exchange.base}
    (original : Lift point (UnitRoot.owner site point.base inside))
    (exchanged : Lift point.exchange (UnitRoot.owner site point.exchange.base exchangedInside)) :
    NamedEquivalent exchanged.value.name original.value.neg.name :=
  exchange_value_agrees original exchanged
    (NamedEquivalent.transport
      (congrArg (fun value : CoherentNamed => value.name) (exchange_unitRoot_value original exchanged)).symm rfl
      (NamedEquivalent.refl _))

end Lift

end Purelib.Curves.Legendre.Degeneration.Conic

end
