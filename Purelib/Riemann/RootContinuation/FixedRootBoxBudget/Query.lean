module

public import Purelib.Riemann.RootContinuation.FixedRootBoxBudget
public import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Norm.Basic

/-! # Paid root queries in an original fixed-box budget

One query retains its exact target owner, the certified root's original
64-entry state-thunk prefix, a finite residual selection and the actual cached
state and anchor. Containment and residual laws read those same caches.
-/

public section

namespace Purelib.Riemann.RootContinuation.FixedRootBoxBudget.Budget

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.Polynomial

variable {source : Canonical} {original : Owner source} (budget : Budget original)

/-- The original square-root polynomial has strictly positive degree at every retained parameter. -/
theorem degree_positive (parameter : Canonical) :
    0 < (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo).natDegree := by
  rewrite [Power.Gaussian.rootPolynomial_degree]
  exact SquareRootDegree.degreeTwo.positive

set_option genInjectivity false in
/-- Exact factory identities tying every cached component of a fixed-box root query to its canonical builder. -/
structure QueryLaws (parameter : Canonical) (nonzero : parameter ≠ 0)
    (movement : Canonical.normSq (source - parameter) ≤ budget.movement)
    (floor : Nat) (target : Rational) (positive : 0 < target)
    (owner : Owner parameter) (root : CoherentRoot.CertifiedName owner.track)
    (scale : Rational) (selected : Selection scale floor target)
    (state : CoherentRoot.WindingOneState
      (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) owner.ambient)
    (value : Canonical) : Prop where
  /-- The cached owner is the original budget owner at this parameter. -/
  owner_eq : owner = budget.ownerAt nonzero movement
  /-- The cached root is the original certified name for this owner. -/
  root_eq : root = CoherentRoot.certifiedName owner.track (degree_positive parameter)
  /-- The cached residual scale is the original scale of this owner. -/
  scale_eq : scale = CoherentRoot.residualScale
    (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) owner.ambient owner.track
  /-- The cached selection is the original selection built for this scale and request. -/
  selected_eq : selected = Selection.build scale
    (scale_eq.symm ▸ CoherentRoot.residualScale_nonneg _ _ owner.track) floor target positive
  /-- The cached state is the root's state at the selected stage. -/
  state_eq : state = root.stateAt selected.stage
  /-- The cached anchor is the anchor of the queried state box. -/
  value_eq : value = state.box.anchor

set_option genInjectivity false in
/-- One paid query retains the original target owner, certified name, scale, selection, state and anchor. -/
structure Query (parameter : Canonical) (nonzero : parameter ≠ 0)
    (movement : Canonical.normSq (source - parameter) ≤ budget.movement)
    (floor : Nat) (target : Rational) (positive : 0 < target) where
  /-- The same cached target owner. -/
  owner : Owner parameter
  /-- The same certified name and its retained original state-thunk prefix. -/
  root : CoherentRoot.CertifiedName owner.track
  /-- The same cached residual scale. -/
  scale : Rational
  /-- The same paid residual selection. -/
  selected : Selection scale floor target
  /-- The same queried original root state. -/
  state : CoherentRoot.WindingOneState
    (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) owner.ambient
  /-- The same cached anchor. -/
  value : Canonical
  /-- The exact factory identities for all retained query caches. -/
  laws : QueryLaws budget parameter nonzero movement floor target positive owner root scale selected state value

namespace Query

variable {budget} {parameter : Canonical} {nonzero : parameter ≠ 0}
    {movement : Canonical.normSq (source - parameter) ≤ budget.movement}
    {floor : Nat} {target : Rational} {positive : 0 < target}
    (query : Query budget parameter nonzero movement floor target positive)

/-- The cached owner is the original budget owner at this parameter. -/
theorem owner_eq : query.owner = budget.ownerAt nonzero movement :=
  query.laws.owner_eq

/-- The cached root is the original certified name for this owner. -/
theorem root_eq : query.root = CoherentRoot.certifiedName query.owner.track (degree_positive parameter) :=
  query.laws.root_eq

/-- The cached residual scale is the original scale of this owner. -/
theorem scale_eq : query.scale = CoherentRoot.residualScale
    (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) query.owner.ambient query.owner.track :=
  query.laws.scale_eq

/-- The cached selection is the original selection built for this scale and request. -/
theorem selected_eq : query.selected = Selection.build query.scale
    (query.scale_eq.symm ▸ CoherentRoot.residualScale_nonneg _ _ query.owner.track) floor target positive :=
  query.laws.selected_eq

/-- The cached state is the root's state at the selected stage. -/
theorem state_eq : query.state = query.root.stateAt query.selected.stage :=
  query.laws.state_eq

/-- The cached anchor is the anchor of the queried state box. -/
theorem value_eq : query.value = query.state.box.anchor :=
  query.laws.value_eq

/-- The cached owner keeps the exact initial source box. -/
theorem owner_box : query.owner.track.initial.box = original.track.initial.box :=
  (congrArg (fun value : Owner parameter => value.track.initial.box) query.owner_eq).trans
    (budget.ownerAt_box nonzero movement)

/-- The cached anchor is the sample of the SAME retained root approximation at its actual paid stage. -/
theorem value_sample : query.value = query.root.approximation.sample query.selected.stage :=
  query.value_eq.trans
    ((congrArg (fun value : CoherentRoot.WindingOneState
      (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) query.owner.ambient => value.box.anchor)
      query.state_eq).trans (query.root.sample_stateAt query.selected.stage).symm)

/-- The actual queried anchor remains in the original source owner's initial box. -/
theorem inside : original.track.initial.box.Contains query.value := by
  have retained := query.root.sample_initial_inside query.selected.stage
  rewrite [← query.value_sample, query.owner_box] at retained
  exact retained

/-- The same original queried anchor has square residual strictly below the retained positive request. -/
theorem residual : Norm.Basic.normSq (query.value * query.value - parameter) < target := by
  have retained := query.root.residual query.selected.stage
  rewrite [← query.root.approximation_eq, ← query.value_sample] at retained
  rewrite [Power.Gaussian.rootPolynomial_eval, SquareRootDegree.degreeTwo_value, pow_two] at retained
  have scaleEq : query.scale = CoherentRoot.residualScale
      (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) query.owner.ambient query.owner.track :=
    query.scale_eq
  rewrite [← scaleEq] at retained
  exact retained.trans_lt (query.selected.later_accurate (Nat.le_refl _))

/-- The queried root stage does not precede the requested original floor. -/
theorem floor_le : floor ≤ query.selected.stage := query.selected.lower

end Query

/-- Execute one original target-owner construction, one certified cache, one finite selection and one state query. -/
@[expose] def query (parameter : Canonical) (nonzero : parameter ≠ 0)
    (movement : Canonical.normSq (source - parameter) ≤ budget.movement)
    (floor : Nat) (target : Rational) (positive : 0 < target) :
    Query budget parameter nonzero movement floor target positive := by
  let owner := budget.ownerAt nonzero movement
  let root := CoherentRoot.certifiedName owner.track (degree_positive parameter)
  let scale := CoherentRoot.residualScale
    (Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo) owner.ambient owner.track
  let selected := Selection.build scale (CoherentRoot.residualScale_nonneg _ _ owner.track) floor target positive
  let state := root.stateAt selected.stage
  let value := state.box.anchor
  exact ⟨owner, root, scale, selected, state, value, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Purelib.Riemann.RootContinuation.FixedRootBoxBudget.Budget

end
