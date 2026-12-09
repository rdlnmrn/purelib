module

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

public import Purelib.Curves.Superelliptic.Monodromy
public import Purelib.Curves.Superelliptic.Ramification
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Data.Fin.Bijection.Power.Orbits
public import Purelib.Data.Fin.Bijection.Power
public import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.Nat.Division
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Basic

/-!
# Saved infinity-action components of the original unit loop

The actual positive loop retains its original root programs and permutation.
Its reverse action raised to the original polynomial degree is computed once
and decomposed by the original first-return procedure. The computed gcd
counts these finite components, and its quotient gives every orbit length.
These are actual finite root-owner actions; analytic infinity charts remain
an additional construction.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- The same original loop, once-computed infinity action and its complete retained first-return decomposition. -/
@[expose] def Components {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : Type 2 :=
  (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) ×
    (action : {value : Bijection sheets sheets // value =
      Bijection.power actual.phase.permutation.reverse curve.polynomial.natDegree}) ×
      action.val.CompleteDecomposition

namespace Components

section

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

/-- Read the same complete original loop with its frames, unit-root programs, products and selected phase. -/
@[expose] def loop (prepared : Components curve) : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo := prepared.1

/-- Read the once-computed reverse-degree action without repeating any loop preparation or powering. -/
@[expose] def action (prepared : Components curve) : Bijection sheets sheets := prepared.2.1.val

/-- The stored infinity action is the original polynomial degree power of the same actual saved reverse loop. -/
theorem action_eq (prepared : Components curve) :
    prepared.action = Bijection.power prepared.loop.phase.permutation.reverse curve.polynomial.natDegree :=
  prepared.2.1.property

/-- Read the same stored complete first-return decomposition without scanning original labels again. -/
@[expose] def decomposition (prepared : Components curve) : prepared.action.CompleteDecomposition := prepared.2.2

/-- Retain the actual original loop and compute its infinity action and complete first-return components once. -/
def ofLoop {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) :
    Components curve :=
  let permutation := actual.phase.permutation
  let exponent := curve.polynomial.natDegree
  let action := Bijection.power permutation.reverse exponent
  let decomposition := Bijection.CompleteDecomposition.ofBijection action
  ⟨actual, ⟨action, rfl⟩, decomposition⟩

/-- Construct the original complete unit loop once and retain its same computed infinity-action components. -/
def ofCurve {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : Components curve :=
  let actual := Loop.prepare curve.rootDegree curve.sheetsAtLeastTwo
  ofLoop curve actual

/-- The supplied-loop construction retains its actual loop value exactly. -/
theorem ofLoop_loop {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) :
    (ofLoop curve actual).loop = actual := by rfl

/-- Prepare the original components and retain the same loop's ordered edge phases.

The loop and its phase bank are obtained together. The component action and
its decomposition are prepared from that exact loop once.
-/
def ofCurveWithPhases {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    (components : Components curve) × components.loop.Phases := by
  let retained := Loop.prepareWithPhases curve.rootDegree curve.sheetsAtLeastTwo
  let components := ofLoop curve retained.1
  have same : components.loop = retained.1 := ofLoop_loop curve retained.1
  exact ⟨components, Eq.mpr (congrArg (fun actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo =>
    actual.Phases) same) retained.2⟩

/-- The phase-producing construction retains the same complete original components. -/
theorem ofCurveWithPhases_components {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    (ofCurveWithPhases curve).1 = ofCurve curve := by
  change ofLoop curve (Loop.prepareWithPhases curve.rootDegree curve.sheetsAtLeastTwo).1 =
    ofLoop curve (Loop.prepare curve.rootDegree curve.sheetsAtLeastTwo)
  exact congrArg (ofLoop curve) (Loop.prepareWithPhases_prepared curve.rootDegree curve.sheetsAtLeastTwo)

/-- The component producer retains the complete original loop and its same edge-phase bank. -/
theorem ofCurveWithPhases_loop_pair {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    let retained := ofCurveWithPhases curve
    (⟨retained.1.loop, retained.2⟩ :
      (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) × actual.Phases) =
      Loop.prepareWithPhases curve.rootDegree curve.sheetsAtLeastTwo := by
  have pairTransport {α : Type 2} {family : α → Type 2} {first last : α}
      (same : first = last) (saved : family last) :
      (⟨first, Eq.mpr (congrArg family same) saved⟩ : (actual : α) × family actual) =
        ⟨last, saved⟩ := by
    cases same
    rfl
  let actual := Loop.prepareWithPhases curve.rootDegree curve.sheetsAtLeastTwo
  change (⟨(ofLoop curve actual.1).loop,
    Eq.mpr (congrArg (fun value : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo => value.Phases)
      (ofLoop_loop curve actual.1)) actual.2⟩ :
      (value : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) × value.Phases) = actual
  exact (pairTransport (ofLoop_loop curve actual.1) actual.2).trans (by cases actual; rfl)

/-- The actual saved loop permutation keeps the original curve's complete single-cycle law. -/
private theorem loop_cycle (prepared : Components curve) : Bijection.IsSingleCycle prepared.loop.phase.permutation :=
  curve.powerMonodromy_isSingleCycle.of_same (Bijection.same_symm prepared.loop.phase.permutation_agrees)

/-- Every stored action reading is the original reverse circuit raised to the same polynomial degree. -/
theorem action_forward (prepared : Components curve) (index : Fin sheets) :
    prepared.action.forward index =
      (Bijection.power curve.powerMonodromy.reverse curve.polynomial.natDegree).forward index := by
  have same := Bijection.Basic.reverse_same prepared.loop.phase.permutation_agrees
  exact (congrArg (fun action : Bijection sheets sheets => action.forward index) prepared.action_eq).trans
    ((Bijection.power_forward _ _ _).trans
      ((Bijection.Iteration.iterateForward_same same _ index).trans (Bijection.power_forward _ _ _).symm))

/-- Read the same actual stored orbit packets, including each original starting root-owner label. -/
@[expose] def components (prepared : Components curve) :
    List ((base : Fin sheets) × prepared.action.Orbit base) := prepared.decomposition.components

/-- Read the original complete cached component-label word without flattening or enumerating it again. -/
@[expose] def labels (prepared : Components curve) : List (Fin sheets) := prepared.decomposition.labels

/-- The complete cached component word has no repeated original root-owner labels. -/
theorem labels_nodup (prepared : Components curve) : prepared.labels.Nodup := prepared.decomposition.labels_nodup

/-- Every original unit-root owner label belongs to the same saved complete component word. -/
theorem contains (prepared : Components curve) (label : Fin sheets) : label ∈ prepared.labels :=
  prepared.decomposition.contains label

/-- The original cached component word has exactly the retained sheet count. -/
theorem labels_length (prepared : Components curve) : prepared.labels.length = sheets :=
  prepared.decomposition.labels_length

/-- The actual retained infinity-action packets are counted by the original curve's computed ramification divisor. -/
theorem components_length (prepared : Components curve) : prepared.components.length = curve.ramificationDivisor := by
  have transported : ∀ (action : Bijection sheets sheets),
      action = Bijection.power prepared.loop.phase.permutation.reverse curve.polynomial.natDegree →
      (decomposition : action.CompleteDecomposition) → decomposition.components.length = curve.ramificationDivisor := by
    intro action same decomposition
    cases same
    exact decomposition.components_length_power
      (Bijection.Cycle.IsSingleCycle.reverse prepared.loop_cycle) curve.polynomial.natDegree
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)
  exact transported prepared.action prepared.action_eq prepared.decomposition

end

/-- A computed ramification divisor of one leaves a single original component occurrence. -/
theorem component_eq_of_ramification_one {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
    (prepared : Components curve) (one : curve.ramificationDivisor = 1)
    (first last : Fin prepared.components.length) : first = last := by
  have count : prepared.components.length = 1 := prepared.components_length.trans one
  have firstBound : first.val < 1 := Eq.mp (congrArg (fun count : Nat => first.val < count) count) first.isLt
  have lastBound : last.val < 1 := Eq.mp (congrArg (fun count : Nat => last.val < count) count) last.isLt
  have firstZero : first.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ firstBound)
  have lastZero : last.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lastBound)
  exact Fin.ext (firstZero.trans lastZero.symm)

section

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

/-- Read an actual retained component at its original bounded component occurrence. -/
@[expose] def component (prepared : Components curve) (index : Fin prepared.components.length) :
    (base : Fin sheets) × prepared.action.Orbit base := prepared.components.get index

/-- Every actual component's original first-return length is the curve's divided infinity base power. -/
theorem component_length (prepared : Components curve) (index : Fin prepared.components.length) :
    (prepared.component index).2.labels.length = curve.infinityBasePower := by
  have transported : ∀ (action : Bijection sheets sheets),
      action = Bijection.power prepared.loop.phase.permutation.reverse curve.polynomial.natDegree →
      ∀ {base : Fin sheets} (orbit : action.Orbit base), orbit.labels.length = curve.infinityBasePower := by
    intro action same base orbit
    cases same
    exact orbit.length_power (Bijection.Cycle.IsSingleCycle.reverse prepared.loop_cycle)
      curve.polynomial.natDegree
  exact transported prepared.action prepared.action_eq (prepared.component index).2

/-- The actual number of component packets times their common original return length is the sheet count. -/
theorem ramification_balance (prepared : Components curve) :
    prepared.components.length * curve.infinityBasePower = sheets :=
  (congrArg (· * curve.infinityBasePower) prepared.components_length).trans
    ((Nat.mul_comm _ _).trans (Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets))

/-- Read the same saved loop root program at one actual retained component position. -/
@[expose] def reading (prepared : Components curve) (index : Fin prepared.components.length)
    (position : Fin (prepared.component index).2.labels.length) : CoherentNamed :=
  prepared.loop.reading ((prepared.component index).2.get position)

/-- The actual infinity action advances each saved component label to its original cyclic successor. -/
theorem component_successor (prepared : Components curve) (index : Fin prepared.components.length)
    (position : Fin (prepared.component index).2.labels.length) :
    prepared.action.forward ((prepared.component index).2.get position) =
      (prepared.component index).2.get
        (Fin.Cyclic.Successor.cyclicSuccessor
          (prepared.component index).2.labels_positive position) :=
  (prepared.component index).2.successor position

/-- The successor component reading is exactly the same saved loop program at the acted original owner label. -/
theorem reading_successor (prepared : Components curve) (index : Fin prepared.components.length)
    (position : Fin (prepared.component index).2.labels.length) :
    prepared.reading index
      (Fin.Cyclic.Successor.cyclicSuccessor (prepared.component index).2.labels_positive position) =
    prepared.loop.reading (prepared.action.forward ((prepared.component index).2.get position)) :=
  congrArg prepared.loop.reading (prepared.component_successor index position).symm

end

end Components

end Purelib.Curves.Superelliptic.Charts.Infinity
