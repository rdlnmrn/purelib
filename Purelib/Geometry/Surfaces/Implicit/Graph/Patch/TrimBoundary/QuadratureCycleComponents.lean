module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycle
import Purelib.Data.Fin.Bijection.Decomposition.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Fin.Check

/-! # Signed quadrature across the original disjoint closed implicit trim components -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Component Decomposition Orbit)
open Purelib.Data.List.Rat.Linear (sum_add sum_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Boundary (ReadingRequest TurningTerms)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts}

set_option genInjectivity false in
/-- The actual bounded attempts on every original arc and their exact disjoint closed components.

The original chart index owns the request, typed reading and terminal
allowance. The retained decomposition gives the same components as the
original incidence check and does not evaluate any chart reading.
-/
public structure BoundaryBank (closed : ClosedBank attempts)
    (request : ∀ index : Fin count, ReadingRequest (bank index).patch trim) where
  /-- The actual first-return components, covering each original index once. -/
  decomposition : Decomposition closed.permutation (List.ofFn fun index : Fin count => index)
  /-- The stored decomposition is the original closed bank's deterministic decomposition. -/
  decomposition_eq : decomposition = closed.components
  /-- The original readings, cached once in original chart order. -/
  rows : DependentVector fun index : Fin count => Observation (bank index) (request index)

/-- Observe every original chart using its own original indexed request. -/
public def observeBoundaryBank (closed : ClosedBank attempts)
    (request : ∀ index : Fin count, ReadingRequest (bank index).patch trim) : BoundaryBank closed request :=
  ⟨closed.components, rfl, DependentVector.ofFn (fun index => (bank index).observe (request index))⟩

variable {request : ∀ index : Fin count, ReadingRequest (bank index).patch trim}

namespace BoundaryBank

variable (saved : BoundaryBank closed request) {start : Fin count}

/-- Read a closed orbit by selecting the same cached original arc rows. -/
public def orbitObservation (orbit : Orbit closed.permutation start) :
    BoundaryObservation orbit (fun position => request (orbit.node position)) :=
  DependentVector.ofFn (fun position => saved.rows.get (orbit.node position))

/-- Each closed-orbit observation is literally the retained original row. -/
public theorem orbitObservation_get (orbit : Orbit closed.permutation start) (position : Fin orbit.length) :
    (saved.orbitObservation orbit).get position = saved.rows.get (orbit.node position) :=
  DependentVector.ofFn_get (fun index => saved.rows.get (orbit.node index)) position

/-- Every original arc in the bank completed its actual finite quadrature. -/
public abbrev Complete : Prop := ∀ index, (saved.rows.get index).terms.isSome = true

/-- Completion at the original chart indices gives completion at the selected orbit positions. -/
public theorem orbitComplete (orbit : Orbit closed.permutation start) (complete : saved.Complete) :
    ClosedBank.Complete (saved.orbitObservation orbit) := by
  intro position
  rw [saved.orbitObservation_get]
  exact complete (orbit.node position)

/-- The same cached original row supplies signed terms regardless of how the index was reached. -/
private theorem orbitTerms (orbit : Orbit closed.permutation start) (complete : saved.Complete)
    (position : Fin orbit.length) :
    ((saved.orbitObservation orbit).get position).terms.get (saved.orbitComplete orbit complete position) =
      (saved.rows.get (orbit.node position)).terms.get (complete (orbit.node position)) := by
  have readback (first last : Option TurningTerms) (same : first = last)
      (firstComplete : first.isSome = true) (lastComplete : last.isSome = true) :
      first.get firstComplete = last.get lastComplete := by
    cases same
    rfl
  exact readback _ _ (congrArg Observation.terms (saved.orbitObservation_get orbit position)) _ _

end BoundaryBank

set_option genInjectivity false in
/-- The complete signed observation over the original closed chart bank.

All four totals sum the original finite indices exactly once. The
retained component views use those same observations, signed terms and
terminal budgets without re-running any trim or graph solve.
-/
public structure BoundaryBankTotal (saved : BoundaryBank closed request) where
  /-- Every actual retained original row produced both signed terms. -/
  complete : saved.Complete
  /-- The two signed totals in the common positive chart convention. -/
  terms : TurningTerms
  /-- The angular total uses every original index once. -/
  angular_eq : terms.angular = sumFin fun index => ((saved.rows.get index).terms.get (complete index)).angular
  /-- The connection total uses the same original chart rows. -/
  connection_eq : terms.connection =
    sumFin fun index => ((saved.rows.get index).terms.get (complete index)).connection
  /-- The aggregate allowance on omitted geodesic terminals. -/
  terminalGeodesic : Rational
  /-- The terminal geodesic allowance sums the same original retained fees. -/
  terminalGeodesic_eq : terminalGeodesic = sumFin fun index => (saved.rows.get index).allowance.1
  /-- The aggregate allowance on omitted connection terminals. -/
  terminalConnection : Rational
  /-- The terminal connection allowance sums the same original retained fees. -/
  terminalConnection_eq : terminalConnection = sumFin fun index => (saved.rows.get index).allowance.2

set_option genInjectivity false in
/-- A bounded check identifies one unresolved original arc or returns all completed component totals. -/
public inductive BoundaryBankOutcome (saved : BoundaryBank closed request) where
  /-- This original index retains the actual failed tag or refinement in its row. -/
  | unresolved (index : Fin count) (failed : ¬ (saved.rows.get index).terms.isSome = true)
  /-- The original bank is complete and its signed totals are retained. -/
  | ready (total : BoundaryBankTotal saved)

/-- Compute the all-component totals by a finite check of the actual cached original rows. -/
public def checkBoundaryBank (saved : BoundaryBank closed request) : BoundaryBankOutcome saved :=
  match Check.check (fun index => (saved.rows.get index).terms.isSome = true) with
  | .invalid index failed => .unresolved index failed
  | .valid complete =>
    let angular := sumFin fun index => ((saved.rows.get index).terms.get (complete index)).angular
    let connection := sumFin fun index => ((saved.rows.get index).terms.get (complete index)).connection
    let geodesicFee := sumFin fun index => (saved.rows.get index).allowance.1
    let connectionFee := sumFin fun index => (saved.rows.get index).allowance.2
    .ready ⟨complete, ⟨angular, connection⟩, rfl, rfl, geodesicFee, rfl, connectionFee, rfl⟩

/-- Attempt every original component with one period grid and one finite depth request. -/
public def inspectBoundaryBank (closed : ClosedBank attempts) (grid : Quadrature)
    (clockDepth heightDepth solveDepth : Nat) :
    let request := fun index : Fin count =>
      ReadingRequest.ofEquations (bank index).patch trim grid clockDepth heightDepth solveDepth
    (saved : BoundaryBank closed request) × BoundaryBankOutcome saved :=
  let request := fun index : Fin count =>
    ReadingRequest.ofEquations (bank index).patch trim grid clockDepth heightDepth solveDepth
  let saved := observeBoundaryBank closed request
  ⟨saved, checkBoundaryBank saved⟩

namespace BoundaryBankTotal

variable {saved : BoundaryBank closed request} (total : BoundaryBankTotal saved)

/-- Fold the same original observations at the positions of a retained closed component. -/
public def orbitTotal {start : Fin count} (orbit : Orbit closed.permutation start) :
    BoundaryTotal (saved.orbitObservation orbit) :=
  BoundaryTotal.ofComplete (saved.orbitObservation orbit) (saved.orbitComplete orbit total.complete)

/-- Sum a rational field on the original indices and through the same disjoint closed component views. -/
private theorem sum_components (value : Fin count → Rational) (part : Component closed.permutation → Rational)
    (same : ∀ component, part component = sumFin (fun position => value (component.orbit.node position))) :
    sumFin value = (saved.decomposition.components.map part).sum :=
  (saved.decomposition.sum_components value).trans
    (sum_congr _ _ _ (fun component _ => (same component).symm))

/-- The signed angular total is the sum of the actual closed component angular totals. -/
public theorem angular_components :
    total.terms.angular =
      (saved.decomposition.components.map fun component => (total.orbitTotal component.orbit).terms.angular).sum := by
  rw [total.angular_eq]
  apply sum_components
  intro component
  rw [(total.orbitTotal component.orbit).angular_eq]
  exact sumFin_congr (fun position =>
    congrArg TurningTerms.angular (saved.orbitTerms component.orbit total.complete position))

/-- The signed connection total is the sum of the actual closed component connection totals. -/
public theorem connection_components :
    total.terms.connection =
      (saved.decomposition.components.map fun component =>
        (total.orbitTotal component.orbit).terms.connection).sum := by
  rw [total.connection_eq]
  apply sum_components
  intro component
  rw [(total.orbitTotal component.orbit).connection_eq]
  exact sumFin_congr (fun position =>
    congrArg TurningTerms.connection (saved.orbitTerms component.orbit total.complete position))

/-- The signed geodesic total is the sum of each actual component's signed geodesic total. -/
public theorem geodesic_components :
    total.terms.geodesic =
      (saved.decomposition.components.map fun component =>
        (total.orbitTotal component.orbit).terms.geodesic).sum := by
  change total.terms.angular + total.terms.connection = _
  rw [total.angular_components, total.connection_components]
  exact (sum_add (fun component => (total.orbitTotal component.orbit).terms.angular)
    (fun component => (total.orbitTotal component.orbit).terms.connection) saved.decomposition.components).symm

/-- The geodesic terminal allowance is the sum of the original component allowances. -/
public theorem terminalGeodesic_components :
    total.terminalGeodesic =
      (saved.decomposition.components.map fun component =>
        (total.orbitTotal component.orbit).terminalGeodesic).sum := by
  rw [total.terminalGeodesic_eq]
  apply sum_components
  intro component
  rw [(total.orbitTotal component.orbit).terminalGeodesic_eq]
  exact sumFin_congr (fun position =>
    congrArg (fun row => row.allowance.1) (saved.orbitObservation_get component.orbit position))

/-- The connection terminal allowance is the sum of the original component allowances. -/
public theorem terminalConnection_components :
    total.terminalConnection =
      (saved.decomposition.components.map fun component =>
        (total.orbitTotal component.orbit).terminalConnection).sum := by
  rw [total.terminalConnection_eq]
  apply sum_components
  intro component
  rw [(total.orbitTotal component.orbit).terminalConnection_eq]
  exact sumFin_congr (fun position =>
    congrArg (fun row => row.allowance.2) (saved.orbitObservation_get component.orbit position))

end BoundaryBankTotal

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
