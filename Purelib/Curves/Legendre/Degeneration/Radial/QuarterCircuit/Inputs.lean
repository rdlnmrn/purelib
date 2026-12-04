module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterSchedule
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel.Steps.Acquisition.Quarter.Circuit.Sources
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Reading.Time
import Purelib.RootIsolation.SquareRoot.Owner.Transport
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.Data.Nat.Order

/-! # Authentic fine inputs on the retained original radial circuit

The actual circuit's eight endpoint queries are forwarded into four new
numerical layers. Four fixed coarse caches and all four sufficient depths
are selected before any new layer observations. The first continuation
Owner is acquired from the retained original source lift/preparation;
three original continuations and the literal closing seam use that Owner.
These new realizations require their own source families and crops.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit

open Purelib
open Waist.Differential
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Clearance.Envelope
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Riemann.Meshes
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence (ownerRootName ownerRootName_castOwnerParameter)
open Purelib.RootIsolation.SquareRoot.Owner.Transport (castOwnerParameter castOwnerParameter_heq)

variable {site : Fin 2} {parameter : Canonical}

namespace FineInputs

variable (circuit : Transport.Circuit site parameter)

/-- The authentic complete source-query factories of the four GIVEN original legs. -/
@[expose] def SourceFactories : Prop :=
  ∀ quarter, (circuit.leg quarter).source =
    Transport.Reading.build (circuit.leg quarter).actual 0 (by decide +kernel)

/-- The authentic complete target-query factories of the four GIVEN original legs. -/
@[expose] def TargetFactories : Prop :=
  ∀ quarter, (circuit.leg quarter).target =
    Transport.Reading.build (circuit.leg quarter).actual 1 (by decide +kernel)

variable {circuit}

/-- Forward the SAME retained source query under its authentic original factory receipt. -/
@[expose] def sourceQuery (sourceFactories : SourceFactories circuit) (quarter : UnitCircuitQuarter) :
    { reading : ReadingAt (circuit.leg quarter).actual UniformPrimitiveMesh.firstEndpoint //
      QueryCache (circuit.leg quarter).actual UniformPrimitiveMesh.firstEndpoint reading } :=
  ⟨(circuit.leg quarter).source, by
    unfold QueryCache
    exact sourceFactories quarter⟩

/-- Forward the SAME retained target query under its authentic original factory receipt. -/
@[expose] def targetQuery (targetFactories : TargetFactories circuit) (quarter : UnitCircuitQuarter) :
    { reading : ReadingAt (circuit.leg quarter).actual UniformPrimitiveMesh.lastEndpoint //
      QueryCache (circuit.leg quarter).actual UniformPrimitiveMesh.lastEndpoint reading } :=
  ⟨(circuit.leg quarter).target, by
    unfold QueryCache
    exact targetFactories quarter⟩

/-- One actual depth-seven six-row envelope and its complete original factory on the same retained leg. -/
@[expose] def Coarse {quarter : UnitCircuitQuarter} (leg : Transport.Leg site parameter quarter) :=
  { retained : Numerators.Cache (quarter := quarter) leg.regular 7
      UniformPrimitiveMesh.firstEndpoint UniformPrimitiveMesh.lastEndpoint //
    retained = Numerators.build (quarter := quarter) leg.regular 7
      UniformPrimitiveMesh.firstEndpoint UniformPrimitiveMesh.lastEndpoint }

variable (data : (index : Fin 6) →
  Bounds.Data site parameter (Specification.Table.forms parameter index))

/-- The actual sufficient depth retains the original coarse schedule and depth-ten repeat-window payment. -/
@[expose] def Depth {quarter : UnitCircuitQuarter} {leg : Transport.Leg site parameter quarter}
    (coarse : Coarse leg) (accuracy target : AccuracyRequest) :=
  { depth : Nat // depth = max (Numerators.minimum data coarse.val accuracy target) 10 }

namespace Depth

variable {data} {quarter : UnitCircuitQuarter} {leg : Transport.Leg site parameter quarter}
variable {coarse : Coarse leg} {accuracy target : AccuracyRequest}
variable (depth : Depth data coarse accuracy target)

/-- The selected depth pays the original depth-seven spatial clearance. -/
theorem enough : 7 ≤ depth.val := by
  rewrite [depth.property]
  exact (Numerators.seven_le data coarse.val accuracy target).trans (Data.Nat.Order.le_max_left _ _)

/-- The selected depth pays the SAME coarse numerical request on the original accuracy and target. -/
theorem minimum_le : Numerators.minimum data coarse.val accuracy target ≤ depth.val := by
  rewrite [depth.property]
  exact Data.Nat.Order.le_max_left _ _

/-- The selected depth pays the depth-ten repeated-visit window on the actual new layer. -/
theorem ten_le : 10 ≤ depth.val := by
  rewrite [depth.property]
  exact Data.Nat.Order.le_max_right _ _

end Depth

/-- Four complete original coarse caches are retained before choosing any finer layer. -/
@[expose] def CoarseCircuit :=
  Coarse circuit.first × (Coarse circuit.second × (Coarse circuit.third × Coarse circuit.fourth))

/-- All four scalar depth choices are retained before the first new layer observation. -/
@[expose] def DepthCircuit (coarse : CoarseCircuit (circuit := circuit)) (accuracy target : AccuracyRequest) :=
  Depth data coarse.1 accuracy target ×
    (Depth data coarse.2.1 accuracy target ×
      (Depth data coarse.2.2.1 accuracy target × Depth data coarse.2.2.2 accuracy target))

variable (row : Fin 6)
variable (sourceFactories : SourceFactories circuit) (targetFactories : TargetFactories circuit)

/-- One new numerical layer keeps its original request, selected depth and BOTH complete endpoint query caches. -/
@[expose] def Observed (accuracy : AccuracyRequest) {coarse : CoarseCircuit (circuit := circuit)}
    {target : AccuracyRequest} (depths : DepthCircuit data coarse accuracy target)
    (quarter : UnitCircuitQuarter) : Type 1 :=
  match quarter with
  | .first => { retained : Input.Numerical (data := data row) circuit.first //
      retained = Input.Numerical.ofQueries (leg := circuit.first) (data := data row) accuracy
        depths.1.val depths.1.enough (sourceQuery sourceFactories .first) (targetQuery targetFactories .first) }
  | .second => { retained : Input.Numerical (data := data row) circuit.second //
      retained = Input.Numerical.ofQueries (leg := circuit.second) (data := data row) accuracy
        depths.2.1.val depths.2.1.enough (sourceQuery sourceFactories .second) (targetQuery targetFactories .second) }
  | .third => { retained : Input.Numerical (data := data row) circuit.third //
      retained = Input.Numerical.ofQueries (leg := circuit.third) (data := data row) accuracy
        depths.2.2.1.val depths.2.2.1.enough (sourceQuery sourceFactories .third) (targetQuery targetFactories .third) }
  | .fourth => { retained : Input.Numerical (data := data row) circuit.fourth //
      retained = Input.Numerical.ofQueries (leg := circuit.fourth) (data := data row) accuracy
        depths.2.2.2.val depths.2.2.2.enough
        (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth) }

end FineInputs

/-- Four genuine fine inputs retain the requests, coarse caches, paid depths and complete endpoint query factories.

The first two levels are complete requests and an allocation computed before
any fine observations. The four actual numerical inputs are the original
ofQueries results, not transported old Steps or caller-supplied successes.
-/
@[expose] def FineInputs (circuit : Transport.Circuit site parameter)
    (data : (index : Fin 6) →
      Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy target : AccuracyRequest)
    (sourceFactories : FineInputs.SourceFactories circuit) (targetFactories : FineInputs.TargetFactories circuit) :=
  Σ requests : { retained : AccuracyRequest × AccuracyRequest // retained = (accuracy, target) },
    Σ coarse : FineInputs.CoarseCircuit (circuit := circuit),
      Σ depths : FineInputs.DepthCircuit data coarse requests.val.1 requests.val.2,
        FineInputs.Observed data row sourceFactories targetFactories requests.val.1 depths .first ×
          (FineInputs.Observed data row sourceFactories targetFactories requests.val.1 depths .second ×
            (FineInputs.Observed data row sourceFactories targetFactories requests.val.1 depths .third ×
              FineInputs.Observed data row sourceFactories targetFactories requests.val.1 depths .fourth))

namespace FineInputs

variable {circuit : Transport.Circuit site parameter}
variable {data : (index : Fin 6) →
  Bounds.Data site parameter (Specification.Table.forms parameter index)}
variable {row : Fin 6} {accuracy target : AccuracyRequest}
variable {sourceFactories : SourceFactories circuit} {targetFactories : TargetFactories circuit}

/-- Compute all four coarse caches and paid depths, then acquire each fine layer once in circuit order. -/
def acquire (circuit : Transport.Circuit site parameter)
    (data : (index : Fin 6) →
      Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy target : AccuracyRequest)
    (sourceFactories : SourceFactories circuit) (targetFactories : TargetFactories circuit) :
    FineInputs circuit data row accuracy target sourceFactories targetFactories :=
  let coarseFirst := Numerators.build (quarter := .first) circuit.first.regular 7
    UniformPrimitiveMesh.firstEndpoint UniformPrimitiveMesh.lastEndpoint
  let coarseSecond := Numerators.build (quarter := .second) circuit.second.regular 7
    UniformPrimitiveMesh.firstEndpoint UniformPrimitiveMesh.lastEndpoint
  let coarseThird := Numerators.build (quarter := .third) circuit.third.regular 7
    UniformPrimitiveMesh.firstEndpoint UniformPrimitiveMesh.lastEndpoint
  let coarseFourth := Numerators.build (quarter := .fourth) circuit.fourth.regular 7
    UniformPrimitiveMesh.firstEndpoint UniformPrimitiveMesh.lastEndpoint
  let coarse : CoarseCircuit (circuit := circuit) :=
    (⟨coarseFirst, rfl⟩, ⟨coarseSecond, rfl⟩, ⟨coarseThird, rfl⟩, ⟨coarseFourth, rfl⟩)
  let firstDepth := max (Numerators.minimum data coarseFirst accuracy target) 10
  let secondDepth := max (Numerators.minimum data coarseSecond accuracy target) 10
  let thirdDepth := max (Numerators.minimum data coarseThird accuracy target) 10
  let fourthDepth := max (Numerators.minimum data coarseFourth accuracy target) 10
  let depths : DepthCircuit data coarse accuracy target :=
    (⟨firstDepth, rfl⟩, ⟨secondDepth, rfl⟩, ⟨thirdDepth, rfl⟩, ⟨fourthDepth, rfl⟩)
  let first := Input.Numerical.ofQueries (leg := circuit.first) (data := data row) accuracy
    firstDepth depths.1.enough (sourceQuery sourceFactories .first) (targetQuery targetFactories .first)
  let second := Input.Numerical.ofQueries (leg := circuit.second) (data := data row) accuracy
    secondDepth depths.2.1.enough (sourceQuery sourceFactories .second) (targetQuery targetFactories .second)
  let third := Input.Numerical.ofQueries (leg := circuit.third) (data := data row) accuracy
    thirdDepth depths.2.2.1.enough (sourceQuery sourceFactories .third) (targetQuery targetFactories .third)
  let fourth := Input.Numerical.ofQueries (leg := circuit.fourth) (data := data row) accuracy
    fourthDepth depths.2.2.2.enough (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth)
  ⟨⟨(accuracy, target), rfl⟩, coarse, depths,
    (⟨first, rfl⟩, ⟨second, rfl⟩, ⟨third, rfl⟩, ⟨fourth, rfl⟩)⟩

/-- Authenticate and observe a GIVEN original four-quarter circuit without executing its constructor again. -/
def ofQuarters (circuit : Transport.Circuit site parameter)
    (regular : parameter ≠ criticalValue site)
    (firstQuarter : Transport.Quarter site parameter 2 .first (by decide +kernel))
    (secondQuarter : Transport.Quarter site parameter 2 .second (by decide +kernel))
    (thirdQuarter : Transport.Quarter site parameter 2 .third (by decide +kernel))
    (fourthQuarter : Transport.Quarter site parameter 2 .fourth (by decide +kernel))
    (same : circuit = Transport.Circuit.ofQuarters regular firstQuarter secondQuarter thirdQuarter fourthQuarter)
    (data : (index : Fin 6) →
      Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy target : AccuracyRequest) :
    let sourceFactories : SourceFactories circuit := by
      cases same
      exact Transport.Circuit.ofQuarters_source_eq regular firstQuarter secondQuarter thirdQuarter fourthQuarter
    let targetFactories : TargetFactories circuit := by
      cases same
      exact Transport.Circuit.ofQuarters_target_eq regular firstQuarter secondQuarter thirdQuarter fourthQuarter
    FineInputs circuit data row accuracy target sourceFactories targetFactories :=
  acquire circuit data row accuracy target (by
    cases same
    exact Transport.Circuit.ofQuarters_source_eq regular firstQuarter secondQuarter thirdQuarter fourthQuarter) (by
    cases same
    exact Transport.Circuit.ofQuarters_target_eq regular firstQuarter secondQuarter thirdQuarter fourthQuarter)

/-- Authenticate the retained shared-budget circuit and acquire its own fine inputs without root replay. -/
def ofBudget (circuit : Transport.Circuit site parameter)
    (regular : parameter ≠ criticalValue site)
    (bound : normSq (parameter - criticalValue site) ≤
      (1 / 64 : Fraction.Rational))
    (source : Owner (UnitRoot.seed site ^ 2))
    (source_eq : source = UnitRoot.Transport.source site)
    (budget : FixedRootBoxBudget.Budget source) (movement_eq : budget.movement = 1 / 2)
    (same : circuit = Transport.Circuit.ofBudget site parameter regular bound source source_eq budget movement_eq)
    (data : (index : Fin 6) →
      Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy target : AccuracyRequest) :
    let sourceFactories : SourceFactories circuit := by
      cases same
      exact Transport.Circuit.ofBudget_source_eq site parameter regular bound source source_eq budget movement_eq
    let targetFactories : TargetFactories circuit := by
      cases same
      exact Transport.Circuit.ofBudget_target_eq site parameter regular bound source source_eq budget movement_eq
    FineInputs circuit data row accuracy target sourceFactories targetFactories :=
  acquire circuit data row accuracy target (by
    cases same
    exact Transport.Circuit.ofBudget_source_eq site parameter regular bound source source_eq budget movement_eq) (by
    cases same
    exact Transport.Circuit.ofBudget_target_eq site parameter regular bound source source_eq budget movement_eq)

/-- Authenticate the intrinsic circuit result and acquire four new numerical layers with internally paid depths. -/
def ofCircuitBuild (circuit : Transport.Circuit site parameter)
    (regular : parameter ≠ criticalValue site)
    (bound : normSq (parameter - criticalValue site) ≤
      (1 / 64 : Fraction.Rational))
    (same : circuit = Transport.Circuit.build site parameter regular bound)
    (data : (index : Fin 6) →
      Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy target : AccuracyRequest) :
    let sourceFactories : SourceFactories circuit := by
      cases same
      exact Transport.Circuit.build_source_eq site parameter regular bound
    let targetFactories : TargetFactories circuit := by
      cases same
      exact Transport.Circuit.build_target_eq site parameter regular bound
    FineInputs circuit data row accuracy target sourceFactories targetFactories :=
  acquire circuit data row accuracy target (by
    cases same
    exact Transport.Circuit.build_source_eq site parameter regular bound) (by
    cases same
    exact Transport.Circuit.build_target_eq site parameter regular bound)


variable (kept : FineInputs circuit data row accuracy target sourceFactories targetFactories)

/-- Read the complete original public accuracy and target values used before all fine observations. -/
@[expose] def requests : AccuracyRequest × AccuracyRequest := kept.1.val

/-- The retained accuracy and target are the original public request values. -/
theorem requests_eq : kept.requests = (accuracy, target) := kept.1.property

/-- Read the identical four complete coarse envelope caches and their original factories. -/
@[expose] def coarse : CoarseCircuit (circuit := circuit) := kept.2.1

/-- Read the identical four pre-observation sufficient depth choices on those same request/cache owners. -/
@[expose] def depths : DepthCircuit data kept.coarse kept.requests.1 kept.requests.2 := kept.2.2.1

/-- Read the first actual fine numerical input without any midpoint or source observation. -/
@[expose] def firstNumerical : Input.Numerical (data := data row) circuit.first := kept.2.2.2.1.val

/-- Read the second actual fine numerical input without any midpoint or source observation. -/
@[expose] def secondNumerical : Input.Numerical (data := data row) circuit.second := kept.2.2.2.2.1.val

/-- Read the third actual fine numerical input without any midpoint or source observation. -/
@[expose] def thirdNumerical : Input.Numerical (data := data row) circuit.third := kept.2.2.2.2.2.1.val

/-- Read the fourth actual fine numerical input without any midpoint or source observation. -/
@[expose] def fourthNumerical : Input.Numerical (data := data row) circuit.fourth := kept.2.2.2.2.2.2.val

/-- The first input retains the actual original differential and bounds together with its complete numerical cache. -/
@[expose] def first : Input.Fine circuit.first :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, kept.firstNumerical⟩

/-- The second input retains the actual original differential and bounds together with its complete numerical cache. -/
@[expose] def second : Input.Fine circuit.second :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, kept.secondNumerical⟩

/-- The third input retains the actual original differential and bounds together with its complete numerical cache. -/
@[expose] def third : Input.Fine circuit.third :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, kept.thirdNumerical⟩

/-- The fourth input retains the actual original differential and bounds together with its complete numerical cache. -/
@[expose] def fourth : Input.Fine circuit.fourth :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, kept.fourthNumerical⟩

/-- The first retained numerical cache is the complete original once-produced ofQueries value. -/
theorem first_factory : kept.firstNumerical = Input.Numerical.ofQueries
    (leg := circuit.first) (data := data row) kept.requests.1 kept.depths.1.val
    kept.depths.1.enough (sourceQuery sourceFactories .first) (targetQuery targetFactories .first) :=
  kept.2.2.2.1.property

/-- The actual first numerical depth pays the SAME fixed-coarse schedule on the original retained requests. -/
theorem first_minimum_le :
    Numerators.minimum data kept.coarse.1.val kept.requests.1 kept.requests.2 ≤ kept.firstNumerical.depth := by
  rewrite [kept.first_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.first) (data := data row)
      kept.requests.1 kept.depths.1.val kept.depths.1.enough
      (sourceQuery sourceFactories .first) (targetQuery targetFactories .first)).symm
    kept.depths.1.minimum_le

/-- The actual first numerical input also pays the independent depth-ten repeat-window condition. -/
theorem first_ten_le : 10 ≤ kept.firstNumerical.depth := by
  rewrite [kept.first_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.first) (data := data row)
      kept.requests.1 kept.depths.1.val kept.depths.1.enough
      (sourceQuery sourceFactories .first) (targetQuery targetFactories .first)).symm
    kept.depths.1.ten_le

/-- The first new layer forwards the SAME complete original retained source Reading. -/
theorem first_source_heq : HEq kept.firstNumerical.initial.source circuit.first.source := by
  rewrite [kept.first_factory]
  exact Input.Numerical.ofQueries_source_heq (leg := circuit.first) (data := data row)
    kept.requests.1 kept.depths.1.val kept.depths.1.enough
    (sourceQuery sourceFactories .first) (targetQuery targetFactories .first)

/-- The first new input forwards the SAME entire original target-query cache. -/
theorem first_finish_heq : HEq kept.firstNumerical.finish (targetQuery targetFactories .first) := by
  rewrite [kept.first_factory]
  exact Input.Numerical.ofQueries_finish_heq (leg := circuit.first) (data := data row)
    kept.requests.1 kept.depths.1.val kept.depths.1.enough
    (sourceQuery sourceFactories .first) (targetQuery targetFactories .first)

/-- The second retained numerical cache is the complete original once-produced ofQueries value. -/
theorem second_factory : kept.secondNumerical = Input.Numerical.ofQueries
    (leg := circuit.second) (data := data row) kept.requests.1 kept.depths.2.1.val
    kept.depths.2.1.enough (sourceQuery sourceFactories .second) (targetQuery targetFactories .second) :=
  kept.2.2.2.2.1.property

/-- The actual second numerical depth pays the SAME fixed-coarse schedule on the original retained requests. -/
theorem second_minimum_le :
    Numerators.minimum data kept.coarse.2.1.val kept.requests.1 kept.requests.2 ≤ kept.secondNumerical.depth := by
  rewrite [kept.second_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.second) (data := data row)
      kept.requests.1 kept.depths.2.1.val kept.depths.2.1.enough
      (sourceQuery sourceFactories .second) (targetQuery targetFactories .second)).symm
    kept.depths.2.1.minimum_le

/-- The actual second numerical input also pays the independent depth-ten repeat-window condition. -/
theorem second_ten_le : 10 ≤ kept.secondNumerical.depth := by
  rewrite [kept.second_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.second) (data := data row)
      kept.requests.1 kept.depths.2.1.val kept.depths.2.1.enough
      (sourceQuery sourceFactories .second) (targetQuery targetFactories .second)).symm
    kept.depths.2.1.ten_le

/-- The second new layer forwards the SAME complete original retained source Reading. -/
theorem second_source_heq : HEq kept.secondNumerical.initial.source circuit.second.source := by
  rewrite [kept.second_factory]
  exact Input.Numerical.ofQueries_source_heq (leg := circuit.second) (data := data row)
    kept.requests.1 kept.depths.2.1.val kept.depths.2.1.enough
    (sourceQuery sourceFactories .second) (targetQuery targetFactories .second)

/-- The second new input forwards the SAME entire original target-query cache. -/
theorem second_finish_heq : HEq kept.secondNumerical.finish (targetQuery targetFactories .second) := by
  rewrite [kept.second_factory]
  exact Input.Numerical.ofQueries_finish_heq (leg := circuit.second) (data := data row)
    kept.requests.1 kept.depths.2.1.val kept.depths.2.1.enough
    (sourceQuery sourceFactories .second) (targetQuery targetFactories .second)

/-- The third retained numerical cache is the complete original once-produced ofQueries value. -/
theorem third_factory : kept.thirdNumerical = Input.Numerical.ofQueries
    (leg := circuit.third) (data := data row) kept.requests.1 kept.depths.2.2.1.val
    kept.depths.2.2.1.enough (sourceQuery sourceFactories .third) (targetQuery targetFactories .third) :=
  kept.2.2.2.2.2.1.property

/-- The actual third numerical depth pays the SAME fixed-coarse schedule on the original retained requests. -/
theorem third_minimum_le :
    Numerators.minimum data kept.coarse.2.2.1.val kept.requests.1 kept.requests.2 ≤ kept.thirdNumerical.depth := by
  rewrite [kept.third_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.third) (data := data row)
      kept.requests.1 kept.depths.2.2.1.val kept.depths.2.2.1.enough
      (sourceQuery sourceFactories .third) (targetQuery targetFactories .third)).symm
    kept.depths.2.2.1.minimum_le

/-- The actual third numerical input also pays the independent depth-ten repeat-window condition. -/
theorem third_ten_le : 10 ≤ kept.thirdNumerical.depth := by
  rewrite [kept.third_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.third) (data := data row)
      kept.requests.1 kept.depths.2.2.1.val kept.depths.2.2.1.enough
      (sourceQuery sourceFactories .third) (targetQuery targetFactories .third)).symm
    kept.depths.2.2.1.ten_le

/-- The third new layer forwards the SAME complete original retained source Reading. -/
theorem third_source_heq : HEq kept.thirdNumerical.initial.source circuit.third.source := by
  rewrite [kept.third_factory]
  exact Input.Numerical.ofQueries_source_heq (leg := circuit.third) (data := data row)
    kept.requests.1 kept.depths.2.2.1.val kept.depths.2.2.1.enough
    (sourceQuery sourceFactories .third) (targetQuery targetFactories .third)

/-- The third new input forwards the SAME entire original target-query cache. -/
theorem third_finish_heq : HEq kept.thirdNumerical.finish (targetQuery targetFactories .third) := by
  rewrite [kept.third_factory]
  exact Input.Numerical.ofQueries_finish_heq (leg := circuit.third) (data := data row)
    kept.requests.1 kept.depths.2.2.1.val kept.depths.2.2.1.enough
    (sourceQuery sourceFactories .third) (targetQuery targetFactories .third)

/-- The fourth retained numerical cache is the complete original once-produced ofQueries value. -/
theorem fourth_factory : kept.fourthNumerical = Input.Numerical.ofQueries
    (leg := circuit.fourth) (data := data row) kept.requests.1 kept.depths.2.2.2.val
    kept.depths.2.2.2.enough (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth) :=
  kept.2.2.2.2.2.2.property

/-- The actual fourth numerical depth pays the SAME fixed-coarse schedule on the original retained requests. -/
theorem fourth_minimum_le :
    Numerators.minimum data kept.coarse.2.2.2.val kept.requests.1 kept.requests.2 ≤ kept.fourthNumerical.depth := by
  rewrite [kept.fourth_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.fourth) (data := data row)
      kept.requests.1 kept.depths.2.2.2.val kept.depths.2.2.2.enough
      (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth)).symm
    kept.depths.2.2.2.minimum_le

/-- The actual fourth numerical input also pays the independent depth-ten repeat-window condition. -/
theorem fourth_ten_le : 10 ≤ kept.fourthNumerical.depth := by
  rewrite [kept.fourth_factory]
  exact Eq.subst (motive := fun depth => _ ≤ depth)
    (Input.Numerical.ofQueries_depth (leg := circuit.fourth) (data := data row)
      kept.requests.1 kept.depths.2.2.2.val kept.depths.2.2.2.enough
      (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth)).symm
    kept.depths.2.2.2.ten_le

/-- The fourth new layer forwards the SAME complete original retained source Reading. -/
theorem fourth_source_heq : HEq kept.fourthNumerical.initial.source circuit.fourth.source := by
  rewrite [kept.fourth_factory]
  exact Input.Numerical.ofQueries_source_heq (leg := circuit.fourth) (data := data row)
    kept.requests.1 kept.depths.2.2.2.val kept.depths.2.2.2.enough
    (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth)

/-- The fourth new input forwards the SAME entire original target-query cache. -/
theorem fourth_finish_heq : HEq kept.fourthNumerical.finish (targetQuery targetFactories .fourth) := by
  rewrite [kept.fourth_factory]
  exact Input.Numerical.ofQueries_finish_heq (leg := circuit.fourth) (data := data row)
    kept.requests.1 kept.depths.2.2.2.val kept.depths.2.2.2.enough
    (sourceQuery sourceFactories .fourth) (targetQuery targetFactories .fourth)

/-- Exact initial-query time transport preserves the original first source lift. -/
theorem first_value : kept.firstNumerical.initial.source.lift.value = circuit.first.source.lift.value := by
  have queried := congrArg (Transport.Reading.castTime
    (lastInside := (by decide +kernel : FixedRootBoxPath.Inside 0)) kept.firstNumerical.atSource)
    kept.firstNumerical.queried.readback
  have built := Transport.Reading.castTime_build
    (actual := circuit.first.actual)
    (firstInside := kept.firstNumerical.initial.within kept.firstNumerical.initial.span.lower
      ⟨Fraction.Order.Basic.le_refl _, kept.firstNumerical.initial.span.valid⟩)
    (lastInside := (by decide +kernel : FixedRootBoxPath.Inside 0))
    kept.firstNumerical.atSource
  have original := sourceFactories .first
  have equal := queried.trans (built.trans original.symm)
  exact (Transport.Reading.castTime_lift_value
    (lastInside := (by decide +kernel : FixedRootBoxPath.Inside 0))
    kept.firstNumerical.atSource kept.firstNumerical.initial.source).symm.trans
      (congrArg (fun reading => reading.lift.value) equal)

/-- The initial attachment uses the original first source lift and already retained preparation. -/
@[expose] def InitialSource :=
  { retained : Spatial.Source circuit.first.source circuit.first.sourcePrepared //
    retained = Spatial.Source.build circuit.first.source circuit.first.sourcePrepared }

namespace InitialSource

variable {kept} (source : InitialSource (circuit := circuit))

/-- Reindex the SAME acquired continuation Owner to the actual new first numerical source, using its exact time law. -/
@[expose] def owner : OwnerAt site parameter .first (of_decide_eq_true rfl)
    kept.firstNumerical.initial.lowerEndpoint :=
  castOwnerParameter (congrArg (fun time : Fraction.Rational =>
    (Paths.polynomial parameter).eval (coordinate site parameter 2 .first (of_decide_eq_true rfl) time))
      kept.firstNumerical.atSource.symm) source.val.attached.owner

/-- The first source reindexing retains the complete actual acquired Owner. -/
theorem owner_heq : HEq (source.owner (kept := kept)) source.val.attached.owner :=
  castOwnerParameter_heq _ _

/-- The original source attachment and complete query-factory readbacks derive the initial comparison. -/
def agreement : InitialAgreement kept.firstNumerical.initial.lowerEndpoint kept.firstNumerical.initial.source
    (source.owner (kept := kept)) :=
  NamedEquivalent.transport (congrArg (fun value => value.name) kept.first_value).symm
    (ownerRootName_castOwnerParameter _ source.val.attached.owner).symm source.val.agrees

end InitialSource

/-- A fine execution retains the source attachment, first paid realization and ordered continuation/closing caches. -/
@[expose] def Execution :=
  Σ source : InitialSource (circuit := circuit),
    Σ initial : { retained : Input.Realization (.inr kept.first) (source.owner (kept := kept))
          (source.agreement (kept := kept)) //
        retained = Input.Realization.build (.inr kept.first) (source.owner (kept := kept))
          (source.agreement (kept := kept)) },
      { retained : Circuit.Execution.Cache (circuit := circuit) (firstInput := .inr kept.first)
          (sourceOwner := source.owner (kept := kept)) (agreement := source.agreement (kept := kept))
          initial.val (.inr kept.second) (.inr kept.third) (.inr kept.fourth) //
        retained = Circuit.Execution.Cache.build (circuit := circuit) (firstInput := .inr kept.first)
          (sourceOwner := source.owner (kept := kept)) (agreement := source.agreement (kept := kept))
          initial.val (.inr kept.second) (.inr kept.third) (.inr kept.fourth) }

namespace Execution

/-- Acquire the first Owner internally, then execute the four fine quarters and original closing seam once. -/
def build : Execution kept :=
  let source := Spatial.Source.build circuit.first.source circuit.first.sourcePrepared
  let retainedSource : InitialSource (circuit := circuit) := ⟨source, rfl⟩
  let initial := Input.Realization.build (.inr kept.first) (retainedSource.owner (kept := kept))
    (retainedSource.agreement (kept := kept))
  let execution := Circuit.Execution.Cache.build (circuit := circuit) (firstInput := .inr kept.first)
    (sourceOwner := retainedSource.owner (kept := kept)) (agreement := retainedSource.agreement (kept := kept))
    initial (.inr kept.second) (.inr kept.third) (.inr kept.fourth)
  ⟨retainedSource, ⟨initial, rfl⟩, ⟨execution, rfl⟩⟩

variable {kept} (retained : Execution kept)

/-- Read the actual original first source attachment with its complete factory, not a replacement Owner. -/
@[expose] def source : InitialSource (circuit := circuit) := retained.1

/-- Read the complete initial paid realization without executing it again. -/
@[expose] def initial : Input.Realization (.inr kept.first) (retained.source.owner (kept := kept))
    (retained.source.agreement (kept := kept)) := retained.2.1.val

/-- Read the complete ordered circuit cache on the four actual fine inputs and same acquired source Owner. -/
@[expose] def paid : Circuit.Execution.Cache (circuit := circuit) (firstInput := .inr kept.first)
    (sourceOwner := retained.source.owner (kept := kept)) (agreement := retained.source.agreement (kept := kept))
    retained.initial (.inr kept.second) (.inr kept.third) (.inr kept.fourth) := retained.2.2.val

/-- The initial realization is the exact original producer on the SAME retained source attachment and agreement. -/
theorem initial_eq : retained.initial =
    Input.Realization.build (.inr kept.first) (retained.source.owner (kept := kept))
      (retained.source.agreement (kept := kept)) := retained.2.1.property

/-- The complete ordered execution retains the original continuation/closing cache on these same fine inputs. -/
theorem paid_eq : retained.paid =
    Circuit.Execution.Cache.build (circuit := circuit) (firstInput := .inr kept.first)
      (sourceOwner := retained.source.owner (kept := kept)) (agreement := retained.source.agreement (kept := kept))
      retained.initial (.inr kept.second) (.inr kept.third) (.inr kept.fourth) := retained.2.2.property

variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}

/-- Prepare this new execution's own four original source families; no old assembly or crop is transported onto them. -/
def sources : Circuit.Execution.Cache.Sources (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) retained.paid :=
  Circuit.Execution.Cache.Sources.build (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) retained.paid

end Execution

end FineInputs

/-- Four actual numerical inputs prepared at the geometric repeat-window depth.

These inputs carry their own numerical accuracy and endpoint queries.  The
depth pays the geometric width condition; it does not assert the stronger
six-row numerical schedule retained by `FineInputs`.
-/
@[expose] def GeometryInputs (circuit : Transport.Circuit site parameter)
    (data : (index : Fin 6) → Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) :=
  Input.Numerical (data := data row) circuit.first ×
    (Input.Numerical (data := data row) circuit.second ×
      (Input.Numerical (data := data row) circuit.third × Input.Numerical (data := data row) circuit.fourth))

namespace GeometryInputs

variable {circuit : Transport.Circuit site parameter}
variable {data : (index : Fin 6) → Bounds.Data site parameter (Specification.Table.forms parameter index)}
variable {row : Fin 6}

/-- Acquire each geometric input once using the given original endpoint factories. -/
def acquire (accuracy : AccuracyRequest) (sourceFactories : FineInputs.SourceFactories circuit)
    (targetFactories : FineInputs.TargetFactories circuit) : GeometryInputs circuit data row :=
  let numeric := fun quarter => Input.Numerical.ofQueries (data := data row)
    (leg := circuit.leg quarter) accuracy 10 (by decide +kernel)
    (FineInputs.sourceQuery sourceFactories quarter) (FineInputs.targetQuery targetFactories quarter)
  (numeric .first, numeric .second, numeric .third, numeric .fourth)

/-- All four acquired layers pay the depth-ten repeated-visit geometry condition. -/
theorem acquire_depths (accuracy : AccuracyRequest) (sourceFactories : FineInputs.SourceFactories circuit)
    (targetFactories : FineInputs.TargetFactories circuit) :
    let inputs := acquire (data := data) (row := row) accuracy sourceFactories targetFactories
    inputs.1.depth = 10 ∧ inputs.2.1.depth = 10 ∧ inputs.2.2.1.depth = 10 ∧ inputs.2.2.2.depth = 10 := by
  dsimp only [acquire]
  exact ⟨Input.Numerical.ofQueries_depth _ _ _ _ _, Input.Numerical.ofQueries_depth _ _ _ _ _,
    Input.Numerical.ofQueries_depth _ _ _ _ _, Input.Numerical.ofQueries_depth _ _ _ _ _⟩

/-- Acquire the actual geometric inputs on the internally constructed circuit factories. -/
def ofCircuitBuild (circuit : Transport.Circuit site parameter)
    (regular : parameter ≠ criticalValue site)
    (bound : normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational))
    (same : circuit = Transport.Circuit.build site parameter regular bound)
    (data : (index : Fin 6) → Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy : AccuracyRequest) : GeometryInputs circuit data row :=
  acquire accuracy (by
    cases same
    exact Transport.Circuit.build_source_eq site parameter regular bound) (by
    cases same
    exact Transport.Circuit.build_target_eq site parameter regular bound)

/-- The internally acquired circuit inputs retain the geometric repeat-window depth in every quarter. -/
theorem ofCircuitBuild_depths (circuit : Transport.Circuit site parameter)
    (regular : parameter ≠ criticalValue site)
    (bound : normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational))
    (same : circuit = Transport.Circuit.build site parameter regular bound)
    (data : (index : Fin 6) → Bounds.Data site parameter (Specification.Table.forms parameter index))
    (row : Fin 6) (accuracy : AccuracyRequest) :
    let inputs := ofCircuitBuild circuit regular bound same data row accuracy
    inputs.1.depth = 10 ∧ inputs.2.1.depth = 10 ∧ inputs.2.2.1.depth = 10 ∧ inputs.2.2.2.depth = 10 := by
  unfold ofCircuitBuild
  exact acquire_depths accuracy _ _

variable (inputs : GeometryInputs circuit data row)

/-- The first fine input uses the actual stored first numerical layer. -/
@[expose] def first : Input.Fine circuit.first :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, inputs.1⟩

/-- The second fine input uses the actual stored second numerical layer. -/
@[expose] def second : Input.Fine circuit.second :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, inputs.2.1⟩

/-- The third fine input uses the actual stored third numerical layer. -/
@[expose] def third : Input.Fine circuit.third :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, inputs.2.2.1⟩

/-- The fourth fine input uses the actual stored fourth numerical layer. -/
@[expose] def fourth : Input.Fine circuit.fourth :=
  ⟨Paths.polynomial parameter, Specification.Table.forms parameter row, data row, inputs.2.2.2⟩

/-- The actual first input and source factory identify their original source lift values. -/
theorem first_value (sourceFactories : FineInputs.SourceFactories circuit) :
    inputs.1.initial.source.lift.value = circuit.first.source.lift.value := by
  have queried := congrArg (Transport.Reading.castTime
    (lastInside := (by decide +kernel : FixedRootBoxPath.Inside 0)) inputs.1.atSource)
    inputs.1.queried.readback
  have built := Transport.Reading.castTime_build (actual := circuit.first.actual)
    (firstInside := inputs.1.initial.within inputs.1.initial.span.lower
      ⟨Fraction.Order.Basic.le_refl _, inputs.1.initial.span.valid⟩)
    (lastInside := (by decide +kernel : FixedRootBoxPath.Inside 0)) inputs.1.atSource
  have equal := queried.trans (built.trans (sourceFactories .first).symm)
  exact (Transport.Reading.castTime_lift_value
    (lastInside := (by decide +kernel : FixedRootBoxPath.Inside 0))
    inputs.1.atSource inputs.1.initial.source).symm.trans
      (congrArg (fun reading => reading.lift.value) equal)

/-- Reindex the original source Owner to this actual first numerical input. -/
@[expose] def sourceOwner (source : FineInputs.InitialSource (circuit := circuit)) :
    OwnerAt site parameter .first (of_decide_eq_true rfl) inputs.1.initial.lowerEndpoint :=
  castOwnerParameter (congrArg (fun time : Fraction.Rational =>
    (Paths.polynomial parameter).eval (coordinate site parameter 2 .first (of_decide_eq_true rfl) time))
      inputs.1.atSource.symm) source.val.attached.owner

/-- The original attachment and actual source factory give the initial signed agreement. -/
def sourceAgreement (sourceFactories : FineInputs.SourceFactories circuit)
    (source : FineInputs.InitialSource (circuit := circuit)) :
    InitialAgreement inputs.1.initial.lowerEndpoint inputs.1.initial.source (inputs.sourceOwner source) :=
  NamedEquivalent.transport (congrArg (fun value => value.name) (inputs.first_value sourceFactories)).symm
    (ownerRootName_castOwnerParameter _ source.val.attached.owner).symm source.val.agrees

/-- A geometry execution retains the source attachment, initial realization and actual closed circuit cache. -/
@[expose] def Execution (sourceFactories : FineInputs.SourceFactories circuit) :=
  Σ source : FineInputs.InitialSource (circuit := circuit),
    Σ initial : Input.Realization (.inr inputs.first) (inputs.sourceOwner source)
      (inputs.sourceAgreement sourceFactories source),
      Circuit.Execution.Cache (circuit := circuit) (firstInput := .inr inputs.first)
        (sourceOwner := inputs.sourceOwner source) (agreement := inputs.sourceAgreement sourceFactories source)
        initial (.inr inputs.second) (.inr inputs.third) (.inr inputs.fourth)

/-- Build the original ordered execution, including the literal return, on these stored geometric inputs. -/
def execute (sourceFactories : FineInputs.SourceFactories circuit) : inputs.Execution sourceFactories :=
  let source : FineInputs.InitialSource (circuit := circuit) :=
    ⟨Spatial.Source.build circuit.first.source circuit.first.sourcePrepared, rfl⟩
  let initial := Input.Realization.build (.inr inputs.first) (inputs.sourceOwner source)
    (inputs.sourceAgreement sourceFactories source)
  let closed := Circuit.Execution.Cache.build (circuit := circuit) (firstInput := .inr inputs.first)
    (sourceOwner := inputs.sourceOwner source) (agreement := inputs.sourceAgreement sourceFactories source)
    initial (.inr inputs.second) (.inr inputs.third) (.inr inputs.fourth)
  ⟨source, initial, closed⟩

namespace Execution

variable {inputs} {sourceFactories : FineInputs.SourceFactories circuit}
variable (execution : inputs.Execution sourceFactories)

/-- The original source attachment used by this execution. -/
@[expose] def source : FineInputs.InitialSource (circuit := circuit) := execution.1

/-- The stored initial realization on that source attachment. -/
@[expose] def initial : Input.Realization (.inr inputs.first) (inputs.sourceOwner execution.source)
    (inputs.sourceAgreement sourceFactories execution.source) := execution.2.1

/-- The stored ordered circuit and its literal closing continuation. -/
@[expose] def paid : Circuit.Execution.Cache (circuit := circuit) (firstInput := .inr inputs.first)
    (sourceOwner := inputs.sourceOwner execution.source)
    (agreement := inputs.sourceAgreement sourceFactories execution.source)
    execution.initial (.inr inputs.second) (.inr inputs.third) (.inr inputs.fourth) := execution.2.2

variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}

/-- Build source families on this exact geometric execution and its retained quarter inputs. -/
def sources : Circuit.Execution.Cache.Sources (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution.paid :=
  Circuit.Execution.Cache.Sources.build (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution.paid

end Execution

end GeometryInputs

end Steps.Acquisition.Quarter.Circuit

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
