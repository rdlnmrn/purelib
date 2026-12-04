module

public import Purelib.Dynamics.Interval.PeriodicOrbit
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Contract
public import Purelib.Data.CCL.Progressive.Cursor.Request
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealBracket
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Persistent CCL requests for certified periodic orbits

Every `PeriodicOrbit` exposes a persistent CCL state retaining the selected
base site cursor alongside a persistent progressive cursor for each orbit
coordinate `x_0, ..., x_n` constructed by shared Horner evaluation of that same
base channel.

For real-bracketed nonlinear isolated roots, the persistent cursor pairs pure
1D rational sign-bracket bisection with the certified operationally equivalent
bisection CCL stream, avoiding repeated 2D Newton-band grid subdivision while
preserving nested box refinement, box accuracy, chordal-cylinder accuracy,
exact raw-parser semantics, and operational equivalence to the original site
and orbit channels. Exact rational sites and direct three-cycle owners retain
their original root and channel cursors directly.
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.CCL.Progressive.Cursor
open Purelib.Data.CCL.Progressive.Cursor.Image
open Purelib.Data.CCL.Transducer.Machine
open Purelib.Data.CCL.Transducer.Mode.Semantics
open Purelib.Geometry.Projective.Chordal.Basic (chordalSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Persistent.NonzeroResult

set_option genInjectivity false in
/-- Persistent pure-rational bisection box and CCL cursor state for a real-bracketed isolated root. -/
structure BracketState {channel : CoherentNamed} (view : CertifiedName.View channel)
    (data : RealBracket.RealRootData view) where
  /-- Current refined real sign bracket nested inside the initial isolating box. -/
  refined : RealBracket.RealRootData view
  /-- Current nonpositive lower imaginary bound. -/
  yLower : Rational
  /-- Current nonnegative upper imaginary bound. -/
  yUpper : Rational
  /-- The lower imaginary bound stays nonpositive so the real axis stays inside the box. -/
  yLower_nonpos : yLower ≤ 0
  /-- The upper imaginary bound stays nonnegative so the real axis stays inside the box. -/
  yUpper_nonneg : 0 ≤ yUpper
  /-- Persistent progressive CCL cursor on the operationally equivalent bisection channel. -/
  cursor : Request.State data.bracketChannel.name.process data.bracketChannel.name.state

constructive_injectivity BracketState

namespace BracketState

variable {channel : CoherentNamed} {view : CertifiedName.View channel} {data : RealBracket.RealRootData view}

/-- Construct the empty-prefix initial persistent state from the initial real sign bracket. -/
def initial (data : RealBracket.RealRootData view) : BracketState view data :=
  { refined := data
    yLower := view.track.initial.box.yLower
    yUpper := view.track.initial.box.yUpper
    yLower_nonpos := data.yLoNeg.le
    yUpper_nonneg := data.yHiPos.le
    cursor := Request.State.initial data.bracketChannel.name.process data.bracketChannel.name.state }

/-- Read the current nested rational isolating box containing the real root. -/
@[expose] def box (state : BracketState view data) : Box :=
  ⟨state.refined.interval.lower, state.refined.interval.upper, state.yLower, state.yUpper,
    state.refined.interval.valid, state.yLower_nonpos.trans state.yUpper_nonneg⟩

/-- Advance the bisection box to squared diagonal at most `epsilon ^ 2` and emit `count` CCL bits. -/
def request (state : BracketState view data) (epsilon : Rational) (positive : 0 < epsilon) (count : Nat) :
    BracketState view data :=
  let half := epsilon * (1 / 4 : Rational)
  have halfPos : 0 < half := Arithmetic.mul_pos_direct positive (by decide)
  let epsSq := epsilon ^ 2
  have epsSqPos : 0 < epsSq := Arithmetic.pow_pos_direct positive 2
  let target := epsSq * (1 / 2 : Rational)
  have targetPos : 0 < target := Arithmetic.mul_pos_direct epsSqPos (by decide)
  let step := state.refined.refineTo target targetPos
  let yLo' := max state.yLower (-half)
  let yHi' := min state.yUpper half
  have negHalfNonpos : -half ≤ 0 := by
    have h := Arithmetic.neg_le_neg_direct halfPos.le
    have eq0 : -(0 : Rational) = 0 := by decide
    rwa [eq0] at h
  { refined := step.1
    yLower := yLo'
    yUpper := yHi'
    yLower_nonpos := Basic.max_le state.yLower_nonpos negHalfNonpos
    yUpper_nonneg := Basic.le_min state.yUpper_nonneg halfPos.le
    cursor := state.cursor.request epsSq epsSqPos count }

/-- Requesting a tighter box preserves nesting inside the previous box. -/
theorem request_box_refines (state : BracketState view data) (epsilon : Rational) (positive : 0 < epsilon)
    (count : Nat) : (state.request epsilon positive count).box.Refines state.box := by
  unfold request box
  dsimp only
  let step := state.refined.refineTo (epsilon ^ 2 * (1 / 2 : Rational))
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct positive 2) (by decide))
  exact ⟨step.2.down.1, step.2.down.2.1, Basic.le_max_left _ _, Basic.min_le_left _ _⟩

/-- Every refined bisection box has squared diagonal at most `epsilon ^ 2`. -/
theorem request_box_accurate (state : BracketState view data) (epsilon : Rational) (positive : 0 < epsilon)
    (count : Nat) : (state.request epsilon positive count).box.diagonalSq ≤ epsilon ^ 2 := by
  unfold request box
  dsimp only
  rw [Box.diagonalSq_eq_original]
  have halfPos : 0 < epsilon * (1 / 4 : Rational) := Arithmetic.mul_pos_direct positive (by decide)
  let step := state.refined.refineTo (epsilon ^ 2 * (1 / 2 : Rational))
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct positive 2) (by decide))
  have xSqLe : (step.1.interval.upper - step.1.interval.lower) ^ 2 ≤ epsilon ^ 2 * (1 / 2 : Rational) :=
    step.2.down.2.2
  have yHiLe : min state.yUpper (epsilon * (1 / 4 : Rational)) ≤ epsilon * (1 / 4 : Rational) :=
    Basic.min_le_right _ _
  have yLoGe : -(epsilon * (1 / 4 : Rational)) ≤ max state.yLower (-(epsilon * (1 / 4 : Rational))) :=
    Basic.le_max_right _ _
  have ySpanNonneg : 0 ≤ min state.yUpper (epsilon * (1 / 4 : Rational)) -
      max state.yLower (-(epsilon * (1 / 4 : Rational))) := by
    have yLoNonpos : max state.yLower (-(epsilon * (1 / 4 : Rational))) ≤ 0 :=
      Basic.max_le state.yLower_nonpos (by
        have h := Arithmetic.neg_le_neg_direct halfPos.le
        have eq0 : -(0 : Rational) = 0 := by decide
        rwa [eq0] at h)
    have yHiNonneg : 0 ≤ min state.yUpper (epsilon * (1 / 4 : Rational)) :=
      Basic.le_min state.yUpper_nonneg halfPos.le
    have h := Arithmetic.sub_le_sub_right_direct (yLoNonpos.trans yHiNonneg)
      (max state.yLower (-(epsilon * (1 / 4 : Rational))))
    have eq0 : max state.yLower (-(epsilon * (1 / 4 : Rational))) -
        max state.yLower (-(epsilon * (1 / 4 : Rational))) = 0 := by ring1
    rwa [eq0] at h
  have ySpanLe : min state.yUpper (epsilon * (1 / 4 : Rational)) -
      max state.yLower (-(epsilon * (1 / 4 : Rational))) ≤ epsilon * (1 / 2 : Rational) := by
    have h := Arithmetic.sub_le_sub_direct yHiLe yLoGe
    have eqR : epsilon * (1 / 4 : Rational) - -(epsilon * (1 / 4 : Rational)) = epsilon * (1 / 2 : Rational) := by
      have c : (1 / 4 : Rational) + (1 / 4 : Rational) = (1 / 2 : Rational) := by decide
      calc epsilon * (1 / 4 : Rational) - -(epsilon * (1 / 4 : Rational))
          = epsilon * ((1 / 4 : Rational) + (1 / 4 : Rational)) := by ring1
        _ = epsilon * (1 / 2 : Rational) := by rw [c]
    rwa [eqR] at h
  have ySqLe : (min state.yUpper (epsilon * (1 / 4 : Rational)) -
      max state.yLower (-(epsilon * (1 / 4 : Rational)))) ^ 2 ≤ epsilon ^ 2 * (1 / 2 : Rational) := by
    have h1 := Arithmetic.pow_le_pow_direct ySpanNonneg ySpanLe 2
    have h2 : (epsilon * (1 / 2 : Rational)) ^ 2 ≤ epsilon ^ 2 * (1 / 2 : Rational) := by
      have c1 : (1 / 2 : Rational) ^ 2 = (1 / 4 : Rational) := by decide
      have eqL : (epsilon * (1 / 2 : Rational)) ^ 2 = epsilon ^ 2 * (1 / 4 : Rational) := by
        calc (epsilon * (1 / 2 : Rational)) ^ 2 = epsilon ^ 2 * (1 / 2 : Rational) ^ 2 := by ring1
          _ = epsilon ^ 2 * (1 / 4 : Rational) := by rw [c1]
      rw [eqL]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) (Arithmetic.pow_pos_direct positive 2).le
    exact h1.trans h2
  have sumLe := Arithmetic.add_le_add_direct xSqLe ySqLe
  have eqSum : epsilon ^ 2 * (1 / 2 : Rational) + epsilon ^ 2 * (1 / 2 : Rational) = epsilon ^ 2 := by
    have c : (1 / 2 : Rational) + (1 / 2 : Rational) = 1 := by decide
    calc epsilon ^ 2 * (1 / 2 : Rational) + epsilon ^ 2 * (1 / 2 : Rational)
        = epsilon ^ 2 * ((1 / 2 : Rational) + (1 / 2 : Rational)) := by ring1
      _ = epsilon ^ 2 * 1 := by rw [c]
      _ = epsilon ^ 2 := by ring1
  rwa [eqSum] at sumLe

end BracketState

/-- Detect a real-bracketed nonlinear isolating view on an admitted bank site. -/
@[expose] def isolatedBracket? {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} (bank : NonzeroResult table.gaussian) (index : RootIndex bank)
    (admission : Admission bank index) :
    Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view) :=
  match admission.view? with
  | none => none
  | some view => (RealBracket.RealRootData.ofView? view).map fun data => ⟨view, data⟩

/-- Persistent cursor type for an isolated site indexed by its optional real-bracket state. -/
@[expose] def IsolatedCursor {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} (bank : NonzeroResult table.gaussian) (index : RootIndex bank)
    (admission : Admission bank index) :
    Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view) → Type 1
  | some ⟨view, data⟩ => BracketState view data
  | none => RootState bank index

namespace IsolatedCursor

variable {polynomial : CoefficientPolynomial} {period : Nat} {table : ReturnTable polynomial period}
variable {bank : NonzeroResult table.gaussian} {index : RootIndex bank} {admission : Admission bank index}

/-- Empty-prefix initial cursor for an isolated site. -/
@[expose] def initial :
    (opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)) →
    IsolatedCursor bank index admission opt
  | some ⟨_, data⟩ => BracketState.initial data
  | none => rootInitial bank index

/-- Advance an isolated-site cursor by `count` bits and squared tolerance `epsilon ^ 2`. -/
@[expose] def request :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    IsolatedCursor bank index admission opt → (epsilon : Rational) → 0 < epsilon → Nat →
    IsolatedCursor bank index admission opt
  | some _, state, epsilon, positive, count => BracketState.request state epsilon positive count
  | none, state, epsilon, positive, count => rootRequest bank index state epsilon positive count

/-- Read the raw CCL transducer machine of an isolated-site cursor. -/
@[expose] def machine :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    IsolatedCursor bank index admission opt → Purelib.Data.CCL.Transducer.Machine
  | some _, state => state.cursor.machine
  | none, state => rootMachine bank index state

/-- Read the nested isolating box of an isolated-site cursor. -/
@[expose] def box? :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    IsolatedCursor bank index admission opt → Option Box
  | some _, state => some state.box
  | none, state => rootBox? bank index state

/-- Advancing an isolated-site cursor extends its emitted CCL prefix. -/
theorem request_word_extends :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    (state : IsolatedCursor bank index admission opt) → (epsilon : Rational) → (positive : 0 < epsilon) →
    (count : Nat) →
    (machine state).emitted.IsPrefix (machine (request state epsilon positive count)).emitted
  | some _, state, epsilon, positive, count =>
    state.cursor.request_extends (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count
  | none, state, epsilon, positive, count =>
    rootRequest_word_extends bank index state epsilon positive count

/-- Advancing an isolated-site cursor appends exactly `count` bits. -/
theorem request_word_length :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    (state : IsolatedCursor bank index admission opt) → (epsilon : Rational) → (positive : 0 < epsilon) →
    (count : Nat) →
    (machine (request state epsilon positive count)).emitted.length = (machine state).emitted.length + count
  | some _, state, epsilon, positive, count =>
    state.cursor.request_length (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count
  | none, state, epsilon, positive, count =>
    rootRequest_word_length bank index state epsilon positive count

/-- Advancing an isolated-site cursor preserves box nesting. -/
theorem request_box_refines :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    (state : IsolatedCursor bank index admission opt) → (epsilon : Rational) → (positive : 0 < epsilon) →
    (count : Nat) →
    match box? (request state epsilon positive count), box? state with
    | none, none => True
    | some inner, some outer => inner.Refines outer
    | none, some _ => False
    | some _, none => False
  | some _, state, epsilon, positive, count => BracketState.request_box_refines state epsilon positive count
  | none, state, epsilon, positive, count => rootRequest_box_refines bank index state epsilon positive count

/-- Any isolating box after a request has squared diagonal at most `epsilon ^ 2`. -/
theorem request_box_accurate :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    (state : IsolatedCursor bank index admission opt) → (epsilon : Rational) → (positive : 0 < epsilon) →
    (count : Nat) →
    match box? (request state epsilon positive count) with
    | none => True
    | some box => box.diagonalSq ≤ epsilon ^ 2
  | some _, state, epsilon, positive, count => BracketState.request_box_accurate state epsilon positive count
  | none, state, epsilon, positive, count => rootRequest_box_accurate bank index state epsilon positive count

/-- Admissible tails after a request lie in a chordal cylinder of squared diameter at most `epsilon ^ 2`. -/
theorem request_cylinder_accurate :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    (state : IsolatedCursor bank index admission opt) → (epsilon : Rational) → (positive : 0 < epsilon) →
    (count : Nat) →
    {left right : Canonical} →
    SemanticMode.possible (machine (request state epsilon positive count)).mode left →
    SemanticMode.possible (machine (request state epsilon positive count)).mode right →
    chordalSq (Machine.image (machine (request state epsilon positive count)) left)
      (Machine.image (machine (request state epsilon positive count)) right) ≤ epsilon ^ 2
  | some _, state, epsilon, positive, count, _, _, lp, rp =>
    state.cursor.request_pair_chordalSq_le (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count lp rp
  | none, state, epsilon, positive, count, _, _, lp, rp =>
    rootRequest_cylinder_accurate bank index state epsilon positive count lp rp

/-- Exact raw-parser semantics statement for an isolated-site cursor machine. -/
@[expose] def Exact (bank : NonzeroResult table.gaussian) (index : RootIndex bank)
    (admission : Admission bank index)
    (opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view))
    (m : Purelib.Data.CCL.Transducer.Machine) : Prop :=
  match opt with
  | some ⟨_, data⟩ =>
    Semantics.Basic.ExactCursor data.bracketChannel.name.process data.bracketChannel.name.state m
  | none =>
    Semantics.Basic.ExactCursor
      (Name.NonzeroResult.rootName bank index).process
      (Name.NonzeroResult.rootName bank index).state m

/-- Every isolated-site cursor retains exact raw-parser semantics. -/
theorem exact :
    {opt : Option ((view : CertifiedName.View admission.channel) × RealBracket.RealRootData view)} →
    (state : IsolatedCursor bank index admission opt) → Exact bank index admission opt (machine state)
  | some _, state => Request.State.exact state.cursor
  | none, state => rootState_exact bank index state

end IsolatedCursor

/-- Optional stage-zero real-axis sign bracket for a real-bank site. -/
@[expose] def realSiteBracket? {p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (bank : Purelib.RootIsolation.Real.RealBank p) (index : bank.SiteIndex) :
    Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view) :=
  match (bank.siteAt index).view? with
  | some view =>
    match RealBracket.RealRootData.ofView? view with
    | some data => some ⟨view, data⟩
    | none => none
  | none => none

/-- Persistent cursor for a 1D real-bank isolated site (pure rational bisection or exact progressive cursor). -/
@[expose] def RealIsolatedCursor {p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (bank : Purelib.RootIsolation.Real.RealBank p) (index : bank.SiteIndex)
    (opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)) : Type 1 :=
  match opt with
  | some ⟨view, data⟩ => BracketState view data
  | none => Request.State (bank.siteAt index).channel.name.process (bank.siteAt index).channel.name.state

namespace RealIsolatedCursor

variable {p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
variable {bank : Purelib.RootIsolation.Real.RealBank p} {index : bank.SiteIndex}

/-- Initial persistent cursor for a 1D real-bank site. -/
def initial :
    (opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)) →
    RealIsolatedCursor bank index opt
  | some ⟨_, data⟩ => BracketState.initial data
  | none => Request.State.initial (bank.siteAt index).channel.name.process (bank.siteAt index).channel.name.state

/-- Advance a 1D real-bank site cursor by `count` bits with accuracy `epsilon`. -/
def request :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    RealIsolatedCursor bank index opt → (epsilon : Rational) → (0 < epsilon) → Nat →
    RealIsolatedCursor bank index opt
  | some _, state, epsilon, positive, count => BracketState.request state epsilon positive count
  | none, state, epsilon, positive, count =>
    Request.State.request state (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count

/-- Current raw CCL machine of a 1D real-bank site cursor. -/
def machine :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    RealIsolatedCursor bank index opt → Purelib.Data.CCL.Transducer.Machine
  | some _, state => Request.State.machine state.cursor
  | none, state => Request.State.machine state

/-- Current nested isolating box for a 1D real-bank site cursor (`none` for exact rational sites). -/
def box? :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    RealIsolatedCursor bank index opt → Option Box
  | some _, state => some state.box
  | none, _ => none

/-- Exact raw-parser semantics statement for a 1D real-bank site cursor machine. -/
@[expose] def Exact (bank : Purelib.RootIsolation.Real.RealBank p) (index : bank.SiteIndex)
    (opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view))
    (m : Purelib.Data.CCL.Transducer.Machine) : Prop :=
  match opt with
  | some ⟨_, data⟩ =>
    Semantics.Basic.ExactCursor data.bracketChannel.name.process data.bracketChannel.name.state m
  | none =>
    Semantics.Basic.ExactCursor (bank.siteAt index).channel.name.process (bank.siteAt index).channel.name.state m

/-- Advancing a 1D real-bank site cursor preserves its emitted CCL prefix. -/
theorem request_word_extends :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    (state : RealIsolatedCursor bank index opt) → (epsilon : Rational) → (positive : 0 < epsilon) → (count : Nat) →
    (machine state).emitted.IsPrefix (machine (request state epsilon positive count)).emitted
  | some _, state, epsilon, positive, count =>
    state.cursor.request_extends (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count
  | none, state, epsilon, positive, count =>
    state.request_extends (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count

/-- Advancing a 1D real-bank site cursor appends exactly `count` CCL bits. -/
theorem request_word_length :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    (state : RealIsolatedCursor bank index opt) → (epsilon : Rational) → (positive : 0 < epsilon) → (count : Nat) →
    (machine (request state epsilon positive count)).emitted.length = (machine state).emitted.length + count
  | some _, state, epsilon, positive, count =>
    state.cursor.request_length (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count
  | none, state, epsilon, positive, count =>
    state.request_length (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count

/-- Advancing a 1D real-bank site cursor nests its isolating box when present. -/
theorem request_box_refines :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    (state : RealIsolatedCursor bank index opt) → (epsilon : Rational) → (positive : 0 < epsilon) → (count : Nat) →
    match box? (request state epsilon positive count), box? state with
    | none, none => True
    | some inner, some outer => inner.Refines outer
    | none, some _ => False
    | some _, none => False
  | some _, state, epsilon, positive, count => BracketState.request_box_refines state epsilon positive count
  | none, _, _, _, _ => trivial

/-- Any nested isolating box after a 1D real-bank request has squared diagonal at most `epsilon ^ 2`. -/
theorem request_box_accurate :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    (state : RealIsolatedCursor bank index opt) → (epsilon : Rational) → (positive : 0 < epsilon) → (count : Nat) →
    match box? (request state epsilon positive count) with
    | none => True
    | some box => box.diagonalSq ≤ epsilon ^ 2
  | some _, state, epsilon, positive, count => BracketState.request_box_accurate state epsilon positive count
  | none, _, _, _, _ => trivial

/-- Every pair of admissible tails after a 1D real-bank request lies in a chordal cylinder of diameter `≤ ε`. -/
theorem request_cylinder_accurate :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    (state : RealIsolatedCursor bank index opt) → (epsilon : Rational) → (positive : 0 < epsilon) → (count : Nat) →
    {left right : Canonical} →
    SemanticMode.possible (machine (request state epsilon positive count)).mode left →
    SemanticMode.possible (machine (request state epsilon positive count)).mode right →
    chordalSq (Machine.image (machine (request state epsilon positive count)) left)
      (Machine.image (machine (request state epsilon positive count)) right) ≤ epsilon ^ 2
  | some _, state, epsilon, positive, count, _, _, lp, rp =>
    state.cursor.request_pair_chordalSq_le (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count lp rp
  | none, state, epsilon, positive, count, _, _, lp, rp =>
    state.request_pair_chordalSq_le (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count lp rp

/-- Every 1D real-bank site cursor retains exact raw-parser semantics. -/
theorem exact :
    {opt : Option ((view : CertifiedName.View (bank.siteAt index).channel) × RealBracket.RealRootData view)} →
    (state : RealIsolatedCursor bank index opt) → Exact bank index opt (machine state)
  | some _, state => Request.State.exact state.cursor
  | none, state => Request.State.exact state

end RealIsolatedCursor

/-- Persistent CCL cursor for the base point of a certified periodic orbit.

Real-bracketed nonlinear isolated roots pair pure rational sign-bracket
bisection with their certified operationally equivalent bisection CCL cursor;
exact isolated sites use exact progressive cursors; reused three-cycle owners
use a progressive cursor on the original cycle channel.
-/
@[expose] def BaseCursor {polynomial : CoefficientPolynomial} {period : Nat}
    {table : ReturnTable polynomial period} {base : CoherentNamed}
    (admitted : BaseAdmission table base) : Type 1 :=
  match admitted with
  | .isolated bank index adm _ _ => IsolatedCursor bank index adm (isolatedBracket? bank index adm)
  | .realIsolated bank index _ => RealIsolatedCursor bank index (realSiteBracket? bank index)
  | .cycleOwner _ _ => Request.State base.name.process base.name.state

namespace BaseCursor

variable {polynomial : CoefficientPolynomial} {period : Nat}
variable {table : ReturnTable polynomial period} {base : CoherentNamed}

/-- The operational channel realized by the base persistent cursor (equivalent to `base`). -/
@[expose] def channel (admitted : BaseAdmission table base) : CoherentNamed :=
  match admitted with
  | .isolated bank index adm _ _ =>
    match isolatedBracket? bank index adm with
    | some ⟨_, data⟩ => data.bracketChannel
    | none => base
  | .realIsolated bank index _ =>
    match realSiteBracket? bank index with
    | some ⟨_, data⟩ => data.bracketChannel
    | none => base
  | .cycleOwner _ _ => base

/-- The base cursor channel is operationally equivalent to the original admitted base channel. -/
def channel_equivalent (admitted : BaseAdmission table base) :
    NamedEquivalent base.name (channel admitted).name :=
  match admitted with
  | .isolated bank index adm own channelEq =>
    match hBr : isolatedBracket? bank index adm with
    | none =>
      have eqCh : channel (.isolated bank index adm own channelEq) = base := by
        unfold channel; dsimp only; rw [hBr]
      eqCh.symm ▸ NamedEquivalent.refl base.name
    | some ⟨_, data⟩ =>
      have eqCh : channel (.isolated bank index adm own channelEq) = data.bracketChannel := by
        unfold channel; dsimp only; rw [hBr]
      eqCh.symm ▸ (channelEq.symm ▸ data.equivalentBracket)
  | .realIsolated bank index channelEq =>
    match hBr : realSiteBracket? bank index with
    | none =>
      have eqCh : channel (.realIsolated bank index channelEq) = base := by unfold channel; dsimp only; rw [hBr]
      eqCh.symm ▸ NamedEquivalent.refl base.name
    | some ⟨_, data⟩ =>
      have eqCh : channel (.realIsolated bank index channelEq) = data.bracketChannel := by
        unfold channel; dsimp only; rw [hBr]
      eqCh.symm ▸ (channelEq.symm ▸ data.equivalentBracket)
  | .cycleOwner _ _ => NamedEquivalent.refl base.name

/-- Empty-prefix initial persistent cursor for the base periodic point. -/
def initial (admitted : BaseAdmission table base) : BaseCursor admitted :=
  match admitted with
  | .isolated bank index adm _ _ => IsolatedCursor.initial (isolatedBracket? bank index adm)
  | .realIsolated bank index _ => RealIsolatedCursor.initial (realSiteBracket? bank index)
  | .cycleOwner _ _ => Request.State.initial base.name.process base.name.state

/-- Advance the base cursor by `count` bits and contract its sidecar to squared tolerance `epsilon ^ 2`. -/
def request {admitted : BaseAdmission table base} (current : BaseCursor admitted)
    (epsilon : Rational) (positive : 0 < epsilon) (count : Nat) : BaseCursor admitted :=
  match admitted, current with
  | .isolated _ _ _ _ _, state => IsolatedCursor.request state epsilon positive count
  | .realIsolated _ _ _, state => RealIsolatedCursor.request state epsilon positive count
  | .cycleOwner _ _, state => Request.State.request state (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count

/-- Read the current raw CCL transducer machine of the base cursor. -/
def machine {admitted : BaseAdmission table base} (current : BaseCursor admitted) :
    Purelib.Data.CCL.Transducer.Machine :=
  match admitted, current with
  | .isolated _ _ _ _ _, state => IsolatedCursor.machine state
  | .realIsolated _ _ _, state => RealIsolatedCursor.machine state
  | .cycleOwner _ _, state => Request.State.machine state

/-- Read the current emitted binary prefix word of the base cursor. -/
@[expose] def word {admitted : BaseAdmission table base} (current : BaseCursor admitted) :
    List.Basic.BinaryWord :=
  (machine current).emitted

/-- Read the current nested isolating box (if the base is a higher isolated root site). -/
def box? {admitted : BaseAdmission table base} (current : BaseCursor admitted) : Option Box :=
  match admitted, current with
  | .isolated _ _ _ _ _, state => IsolatedCursor.box? state
  | .realIsolated _ _ _, state => RealIsolatedCursor.box? state
  | .cycleOwner _ _, _ => none

/-- Advancing the base cursor never retracts any previously emitted CCL bit. -/
theorem request_word_extends {admitted : BaseAdmission table base} (current : BaseCursor admitted)
    (epsilon : Rational) (positive : 0 < epsilon) (count : Nat) :
    (word current).IsPrefix (word (request current epsilon positive count)) := by
  cases admitted with
  | isolated _ _ _ _ _ => exact IsolatedCursor.request_word_extends current epsilon positive count
  | realIsolated _ _ _ => exact RealIsolatedCursor.request_word_extends current epsilon positive count
  | cycleOwner _ _ => exact current.request_extends (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count

/-- Advancing the base cursor appends exactly `count` CCL bits. -/
theorem request_word_length {admitted : BaseAdmission table base} (current : BaseCursor admitted)
    (epsilon : Rational) (positive : 0 < epsilon) (count : Nat) :
    (word (request current epsilon positive count)).length = (word current).length + count := by
  cases admitted with
  | isolated _ _ _ _ _ => exact IsolatedCursor.request_word_length current epsilon positive count
  | realIsolated _ _ _ => exact RealIsolatedCursor.request_word_length current epsilon positive count
  | cycleOwner _ _ => exact current.request_length (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count

/-- Higher isolated sites refine their nested isolating boxes; exact and cycle-owner cursors stay `none`. -/
theorem request_box_refines {admitted : BaseAdmission table base} (current : BaseCursor admitted)
    (epsilon : Rational) (positive : 0 < epsilon) (count : Nat) :
    match box? (request current epsilon positive count), box? current with
    | none, none => True
    | some inner, some outer => inner.Refines outer
    | none, some _ => False
    | some _, none => False := by
  cases admitted with
  | isolated _ _ _ _ _ => exact IsolatedCursor.request_box_refines current epsilon positive count
  | realIsolated _ _ _ => exact RealIsolatedCursor.request_box_refines current epsilon positive count
  | cycleOwner _ _ => trivial

/-- Any nested isolating box after a request has squared diagonal at most `epsilon ^ 2`. -/
theorem request_box_accurate {admitted : BaseAdmission table base} (current : BaseCursor admitted)
    (epsilon : Rational) (positive : 0 < epsilon) (count : Nat) :
    match box? (request current epsilon positive count) with
    | none => True
    | some box => box.diagonalSq ≤ epsilon ^ 2 := by
  cases admitted with
  | isolated _ _ _ _ _ => exact IsolatedCursor.request_box_accurate current epsilon positive count
  | realIsolated _ _ _ => exact RealIsolatedCursor.request_box_accurate current epsilon positive count
  | cycleOwner _ _ => trivial

/-- Every pair of admissible tails after a base request lies in a chordal cylinder
of squared diameter at most `epsilon ^ 2`. -/
theorem request_cylinder_accurate {admitted : BaseAdmission table base} (current : BaseCursor admitted)
    (epsilon : Rational) (positive : 0 < epsilon) (count : Nat)
    {left right : Canonical}
    (leftPossible : SemanticMode.possible (machine (request current epsilon positive count)).mode left)
    (rightPossible : SemanticMode.possible (machine (request current epsilon positive count)).mode right) :
    chordalSq (Machine.image (machine (request current epsilon positive count)) left)
      (Machine.image (machine (request current epsilon positive count)) right) ≤ epsilon ^ 2 := by
  cases admitted with
  | isolated _ _ _ _ _ =>
    exact IsolatedCursor.request_cylinder_accurate current epsilon positive count leftPossible rightPossible
  | realIsolated _ _ _ =>
    exact RealIsolatedCursor.request_cylinder_accurate current epsilon positive count leftPossible rightPossible
  | cycleOwner _ _ =>
    exact current.request_pair_chordalSq_le (epsilon ^ 2) (Arithmetic.pow_pos_direct positive 2) count
      leftPossible rightPossible

/-- Every base cursor retains exact raw-parser semantics for its realized cursor channel (or original root name). -/
theorem exact {admitted : BaseAdmission table base} (current : BaseCursor admitted) :
    match admitted with
    | .isolated bank index adm _ _ =>
      IsolatedCursor.Exact bank index adm (isolatedBracket? bank index adm) (machine current)
    | .realIsolated bank index _ =>
      RealIsolatedCursor.Exact bank index (realSiteBracket? bank index) (machine current)
    | .cycleOwner _ _ =>
      Semantics.Basic.ExactCursor base.name.process base.name.state (machine current) := by
  cases admitted with
  | isolated _ _ _ _ _ => exact IsolatedCursor.exact current
  | realIsolated _ _ _ => exact RealIsolatedCursor.exact current
  | cycleOwner _ _ => exact Request.State.exact current

end BaseCursor

/-- Shared Horner orbit evaluated from the base cursor's realized channel (equivalent to `result.orbit`). -/
@[expose] def cursorOrbit {input : Input} {period : Nat} {positive : 0 < period}
    {pullbackRequest rootRequest : Option Rational}
    (result : PeriodicOrbit input period positive pullbackRequest rootRequest) :
    Horner.Orbit (gaussianTable input.polynomial) (BaseCursor.channel result.admission) period :=
  Horner.orbit (gaussianTable input.polynomial) (BaseCursor.channel result.admission) period

/-- Operational equivalence propagates across finite polynomial iterates of equivalent base channels. -/
private def iterateRespects {table : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {first second : CoherentNamed} (same : NamedEquivalent first.name second.name) :
    (steps : Nat) →
    NamedEquivalent (Data.Function.iterateMap (Horner.polynomialEval table) steps first).name
      (Data.Function.iterateMap (Horner.polynomialEval table) steps second).name
  | 0 => same
  | steps + 1 =>
    let nextSame : NamedEquivalent (Horner.polynomialEval table first).name
        (Horner.polynomialEval table second).name :=
      Horner.horner_respects first second (Coherence.exact 0) (Coherence.exact 0)
        same (NamedEquivalent.refl (Coherence.exact 0).name) table.coeffs
    iterateRespects nextSame steps

/-- Every coordinate of `cursorOrbit` is operationally equivalent to the corresponding coordinate of `result.orbit`. -/
def cursorOrbit_equivalent {input : Input} {period : Nat} {positive : 0 < period}
    {pullbackRequest rootRequest : Option Rational}
    (result : PeriodicOrbit input period positive pullbackRequest rootRequest)
    (position : Fin (period + 1)) :
    NamedEquivalent (result.orbit.read position).name ((cursorOrbit result).read position).name := by
  have leftEq : result.orbit.read position =
      Data.Function.iterateMap (Horner.polynomialEval (gaussianTable input.polynomial)) position.val result.base :=
    result.orbit.read_eq_iterate position
  have rightEq : (cursorOrbit result).read position =
      Data.Function.iterateMap (Horner.polynomialEval (gaussianTable input.polynomial)) position.val
        (BaseCursor.channel result.admission) :=
    (cursorOrbit result).read_eq_iterate position
  rw [leftEq, rightEq]
  exact iterateRespects (BaseCursor.channel_equivalent result.admission) position.val

set_option genInjectivity false in
/-- Persistent CCL state for a certified periodic orbit and all of its orbit coordinates.

Indexed by the exact `PeriodicOrbit`, so every request preserves the selected
root site, return bank, itinerary and orbit coordinate channels while extending
prefixes and refining quantitative sidecars.
-/
structure OrbitCursor {input : Input} {period : Nat} {positive : 0 < period}
    {pullbackRequest rootRequest : Option Rational}
    (result : PeriodicOrbit input period positive pullbackRequest rootRequest) where
  /-- Persistent CCL cursor for the selected base periodic root. -/
  baseCursor : BaseCursor result.admission
  /-- Persistent CCL cursor for every orbit coordinate `x_0, ..., x_period` via shared Horner evaluation. -/
  coordinateCursor : (position : Fin (period + 1)) →
    Request.State ((cursorOrbit result).read position).name.process ((cursorOrbit result).read position).name.state

constructive_injectivity OrbitCursor

namespace OrbitCursor

variable {input : Input} {period : Nat} {positive : 0 < period}
variable {pullbackRequest rootRequest : Option Rational}
variable {result : PeriodicOrbit input period positive pullbackRequest rootRequest}

/-- Start persistent CCL cursors at the empty prefix for the base site and every orbit coordinate. -/
def initial (result : PeriodicOrbit input period positive pullbackRequest rootRequest) :
    OrbitCursor result :=
  { baseCursor := BaseCursor.initial result.admission
    coordinateCursor := fun position =>
      Request.State.initial ((cursorOrbit result).read position).name.process
        ((cursorOrbit result).read position).name.state }

/-- Joint persistent request refining the base site cursor and all orbit coordinate cursors together. -/
def request (state : OrbitCursor result) (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    OrbitCursor result :=
  let epsSqPos : 0 < epsilon ^ 2 := Arithmetic.pow_pos_direct positiveEps 2
  { baseCursor := BaseCursor.request state.baseCursor epsilon positiveEps count
    coordinateCursor := fun position =>
      (state.coordinateCursor position).request (epsilon ^ 2) epsSqPos count }

/-- Split persistent request refining only the base site cursor while keeping all orbit coordinate cursors unchanged. -/
def requestBase (state : OrbitCursor result) (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    OrbitCursor result :=
  { baseCursor := BaseCursor.request state.baseCursor epsilon positiveEps count
    coordinateCursor := state.coordinateCursor }

/-- Split persistent request refining only one orbit coordinate cursor while leaving
the base and all other coordinates unchanged. -/
def requestCoordinate (state : OrbitCursor result) (target : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    OrbitCursor result :=
  let epsSqPos : 0 < epsilon ^ 2 := Arithmetic.pow_pos_direct positiveEps 2
  { baseCursor := state.baseCursor
    coordinateCursor := fun position =>
      if position = target then
        (state.coordinateCursor position).request (epsilon ^ 2) epsSqPos count
      else
        state.coordinateCursor position }

/-- Read the emitted binary prefix word of the base site cursor. -/
@[expose] def baseWord (state : OrbitCursor result) : List.Basic.BinaryWord :=
  BaseCursor.word state.baseCursor

/-- Read the emitted binary prefix word of an orbit coordinate cursor. -/
@[expose] def coordinateWord (state : OrbitCursor result) (position : Fin (period + 1)) : List.Basic.BinaryWord :=
  (state.coordinateCursor position).machine.emitted

/-- A joint request extends the base cursor's previously emitted CCL prefix. -/
theorem request_base_extends (state : OrbitCursor result)
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    state.baseWord.IsPrefix (state.request epsilon positiveEps count).baseWord :=
  BaseCursor.request_word_extends state.baseCursor epsilon positiveEps count

/-- A joint request appends exactly `count` bits to the base cursor. -/
theorem request_base_length (state : OrbitCursor result)
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    (state.request epsilon positiveEps count).baseWord.length = state.baseWord.length + count :=
  BaseCursor.request_word_length state.baseCursor epsilon positiveEps count

/-- A joint request extends every orbit coordinate's previously emitted CCL prefix. -/
theorem request_coordinate_extends (state : OrbitCursor result) (position : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    (state.coordinateWord position).IsPrefix ((state.request epsilon positiveEps count).coordinateWord position) :=
  (state.coordinateCursor position).request_extends (epsilon ^ 2) (Arithmetic.pow_pos_direct positiveEps 2) count

/-- A joint request appends exactly `count` bits to every orbit coordinate cursor. -/
theorem request_coordinate_length (state : OrbitCursor result) (position : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    ((state.request epsilon positiveEps count).coordinateWord position).length =
      (state.coordinateWord position).length + count :=
  (state.coordinateCursor position).request_length (epsilon ^ 2) (Arithmetic.pow_pos_direct positiveEps 2) count

/-- Every orbit coordinate cursor after a joint request has squared-chordal cylinder diameter at most `epsilon ^ 2`. -/
theorem request_coordinate_chordal (state : OrbitCursor result) (position : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat)
    {left right : Canonical}
    (leftPossible :
      SemanticMode.possible ((state.request epsilon positiveEps count).coordinateCursor position).machine.mode left)
    (rightPossible :
      SemanticMode.possible ((state.request epsilon positiveEps count).coordinateCursor position).machine.mode right) :
    chordalSq
        (Machine.image ((state.request epsilon positiveEps count).coordinateCursor position).machine left)
        (Machine.image ((state.request epsilon positiveEps count).coordinateCursor position).machine right) ≤
      epsilon ^ 2 :=
  (state.coordinateCursor position).request_pair_chordalSq_le (epsilon ^ 2)
    (Arithmetic.pow_pos_direct positiveEps 2) count leftPossible rightPossible

/-- Every orbit coordinate cursor retains exact raw-parser semantics for its realized shared-Horner channel. -/
theorem coordinate_exact (state : OrbitCursor result) (position : Fin (period + 1)) :
    Semantics.Basic.ExactCursor ((cursorOrbit result).read position).name.process
      ((cursorOrbit result).read position).name.state (state.coordinateCursor position).machine :=
  (state.coordinateCursor position).exact

/-- A base-only split request preserves every orbit coordinate cursor verbatim. -/
theorem requestBase_preserves_coordinates (state : OrbitCursor result) (position : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    (state.requestBase epsilon positiveEps count).coordinateCursor position = state.coordinateCursor position := by
  unfold requestBase
  rfl

/-- A base-only split request extends the base prefix and appends `count` bits. -/
theorem requestBase_extends_and_length (state : OrbitCursor result)
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    state.baseWord.IsPrefix (state.requestBase epsilon positiveEps count).baseWord ∧
      (state.requestBase epsilon positiveEps count).baseWord.length = state.baseWord.length + count :=
  ⟨BaseCursor.request_word_extends state.baseCursor epsilon positiveEps count,
    BaseCursor.request_word_length state.baseCursor epsilon positiveEps count⟩

/-- A single-coordinate split request preserves the base cursor verbatim. -/
theorem requestCoordinate_preserves_base (state : OrbitCursor result) (target : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    (state.requestCoordinate target epsilon positiveEps count).baseCursor = state.baseCursor := by
  unfold requestCoordinate
  rfl

/-- A single-coordinate split request preserves every other orbit coordinate cursor verbatim. -/
theorem requestCoordinate_preserves_other (state : OrbitCursor result) {target other : Fin (period + 1)}
    (different : other ≠ target) (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    (state.requestCoordinate target epsilon positiveEps count).coordinateCursor other =
      state.coordinateCursor other := by
  unfold requestCoordinate
  dsimp only
  split
  · rename_i same
    exact False.elim (different same)
  · rfl

/-- A single-coordinate split request extends the target coordinate's prefix and appends `count` bits. -/
theorem requestCoordinate_extends_and_length (state : OrbitCursor result) (target : Fin (period + 1))
    (epsilon : Rational) (positiveEps : 0 < epsilon) (count : Nat) :
    (state.coordinateWord target).IsPrefix
        ((state.requestCoordinate target epsilon positiveEps count).coordinateWord target) ∧
      ((state.requestCoordinate target epsilon positiveEps count).coordinateWord target).length =
        (state.coordinateWord target).length + count := by
  have atTarget : (state.requestCoordinate target epsilon positiveEps count).coordinateCursor target =
      (state.coordinateCursor target).request (epsilon ^ 2) (Arithmetic.pow_pos_direct positiveEps 2) count := by
    unfold requestCoordinate
    dsimp only
    split
    · rfl
    · rename_i different
      exact False.elim (different rfl)
  constructor
  · change (state.coordinateCursor target).machine.emitted.IsPrefix
      ((state.requestCoordinate target epsilon positiveEps count).coordinateCursor target).machine.emitted
    rw [atTarget]
    exact (state.coordinateCursor target).request_extends (epsilon ^ 2)
      (Arithmetic.pow_pos_direct positiveEps 2) count
  · change ((state.requestCoordinate target epsilon positiveEps count).coordinateCursor target).machine.emitted.length =
      (state.coordinateCursor target).machine.emitted.length + count
    rw [atTarget]
    exact (state.coordinateCursor target).request_length (epsilon ^ 2)
      (Arithmetic.pow_pos_direct positiveEps 2) count

end OrbitCursor

end Purelib.Dynamics.Interval
end
