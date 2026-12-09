module

public import Purelib.RootIsolation.Track.Comparison
public import Purelib.RootIsolation.Track.Rebase
public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
public import Purelib.Approximation.Gaussian.Sequence.Constant
import Purelib.Geometry.Rational.Box.Interior

open Purelib.Approximation.Gaussian.Sequence
open Purelib.Polynomial.Clearance.Box.Line
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Elimination.Axis

/-!
# Root agreement under retained initial-box refinement

One original inner refinement gives a common strictly nested track.
Comparisons through that same retained state identify the two original
root programs even when their initial containment is weak or reflexive.
-/

public section

namespace Purelib.RootIsolation.Track.Comparison

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Riemann.RootContinuation

/-- Compare retained complete root approximations through strict initial-box containment.

Both supplied approximations keep their exact original track readbacks.
The original zero-tail comparisons surround the same strict comparison
in the same order, retaining every independent request start and the
original comparison composition without constructing another root cache.
-/
@[expose] def namedEquivalent_of_initial_strict_of_values
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : Basic.WindingOneTrack polynomial outerAmbient) (inner : Basic.WindingOneTrack polynomial innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box)
    (outerRetained : {value : CoherentRoot.Approximation // value = CoherentRoot.approximation outer})
    (innerRetained : {value : CoherentRoot.Approximation // value = CoherentRoot.approximation inner}) :
    Equivalence.NamedEquivalent outerRetained.val.toNamed innerRetained.val.toNamed :=
  (Name.Equivalence.approximationEquivalent_toNamed
    (outerRetained.val.tail_equivalent 0)).trans
    ((Name.Equivalence.approximationEquivalent_toNamed
      (approximationEquivalent_of_initial_strict_of_values input elimination clearances outer inner strict 0 0
        ⟨outerRetained.val.tail 0,
          congrArg (fun actual : CoherentRoot.Approximation => actual.tail 0) outerRetained.property⟩
        ⟨innerRetained.val.tail 0,
          congrArg (fun actual : CoherentRoot.Approximation => actual.tail 0) innerRetained.property⟩)).trans
        (Name.Equivalence.approximationEquivalent_toNamed
          (innerRetained.val.tail_equivalent 0)).symm)

/-- Compare the original complete root names through an already retained strict initial-box containment.

The supplied strict witness identifies the same occurrence directly. The
same elimination and line-clearance provider serve requested comparisons,
without constructing another refinement when this agreement is prepared.
-/
@[expose] def namedEquivalent_of_initial_strict
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : Basic.WindingOneTrack polynomial outerAmbient) (inner : Basic.WindingOneTrack polynomial innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box) :
    Equivalence.NamedEquivalent (CoherentRoot.named outer).name (CoherentRoot.named inner).name :=
  (Name.Equivalence.approximationEquivalent_toNamed
    ((CoherentRoot.approximation outer).tail_equivalent 0)).trans
    ((Name.Equivalence.approximationEquivalent_toNamed
      (approximationEquivalent_of_initial_strict input elimination clearances outer inner strict 0 0)).trans
        (Name.Equivalence.approximationEquivalent_toNamed
          ((CoherentRoot.approximation inner).tail_equivalent 0)).symm)

/-- Compare root tails under initial-box containment using the supplied original inner tail.

The same original inner refinement gives a common strictly nested track.
The outer comparison and both independent tail floors are preserved; the
inner comparison consumes the supplied tail before the same reversal and
composition, retaining the original selected comparison indices.
-/
@[expose] def approximationEquivalent_of_initial_refines_of_inner_value
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : Basic.WindingOneTrack polynomial outerAmbient) (inner : Basic.WindingOneTrack polynomial innerAmbient)
    (refines : inner.initial.box.Refines outer.initial.box) (outerBase innerBase : Nat)
    (innerRetained : {value : CoherentRoot.Approximation //
      value = (CoherentRoot.approximation inner).tail innerBase}) :
    Equivalence.Equivalent ((CoherentRoot.approximation outer).tail outerBase) innerRetained.val :=
  let state := inner.refine inner.initial 1 (by decide)
  let common := inner.startingAt state
  have innerStrict : common.initial.box.StrictInterior inner.initial.box := inner.strict inner.initial 1 (by decide)
  have outerStrict : common.initial.box.StrictInterior outer.initial.box :=
    Box.Refinement.StrictInterior.Boxes.trans_refines innerStrict refines
  (approximationEquivalent_of_initial_strict input elimination clearances outer common outerStrict outerBase 0).trans
    (approximationEquivalent_of_initial_strict_of_values input elimination clearances
      inner common innerStrict innerBase 0 innerRetained
      ⟨(CoherentRoot.approximation common).tail 0, rfl⟩).symm

/-- Compare the original root tails of two winding-one tracks with retained initial-box containment.

The inner track performs one original refinement. Its same retained state
and refinement program give a common strictly nested track; both finite
comparisons reuse the supplied elimination and axis-clearance provider.
-/
@[expose] def approximationEquivalent_of_initial_refines
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : Basic.WindingOneTrack polynomial outerAmbient) (inner : Basic.WindingOneTrack polynomial innerAmbient)
    (refines : inner.initial.box.Refines outer.initial.box) (outerBase innerBase : Nat) :
    Equivalence.Equivalent ((CoherentRoot.approximation outer).tail outerBase)
      ((CoherentRoot.approximation inner).tail innerBase) :=
  approximationEquivalent_of_initial_refines_of_inner_value input elimination clearances
    outer inner refines outerBase innerBase
    ⟨(CoherentRoot.approximation inner).tail innerBase, rfl⟩

/-- Retained initial-box containment identifies the complete original coherent root names.

The comparison uses both original approximation programs and their own
zero-floor views. The supplied finite elimination and clearance provider
are reused through the same common strict inner refinement.
-/
@[expose] def namedEquivalent_of_initial_refines
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : Basic.WindingOneTrack polynomial outerAmbient) (inner : Basic.WindingOneTrack polynomial innerAmbient)
    (refines : inner.initial.box.Refines outer.initial.box) :
    Equivalence.NamedEquivalent (CoherentRoot.named outer).name (CoherentRoot.named inner).name :=
  (Name.Equivalence.approximationEquivalent_toNamed
    ((CoherentRoot.approximation outer).tail_equivalent 0)).trans
    ((Name.Equivalence.approximationEquivalent_toNamed
      (approximationEquivalent_of_initial_refines input elimination clearances outer inner refines 0 0)).trans
        (Name.Equivalence.approximationEquivalent_toNamed
          ((CoherentRoot.approximation inner).tail_equivalent 0)).symm)

/-- Refine an original exact-root track into a prescribed positive interior region.

One original refinement pays half the exact point's minimum side gap in
the target box. The retained elimination compares that refinement with
the original root program, keeping the exact root inside the new state.
The returned state retains its original ambient, both box refinements and
the exact point's containment.
-/
def refineInside
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    {ambient : Box} (track : Basic.WindingOneTrack polynomial ambient)
    {point : Gaussian.Basic.Canonical}
    (root : Equivalence.Equivalent (CoherentRoot.approximation track)
      (Sequence.Constant.constantApproximation point))
    (target : Box) (strict : target.StrictContains point) :
    { state : State.WindingOne.Basic.WindingOneState polynomial ambient //
      state.box.Refines track.initial.box ∧ state.box.Refines target ∧ state.box.Contains point } := by
  let gap := Box.Interior.strictCoordinateGap target point
  have gapPositive : 0 < gap := Box.Interior.strictCoordinateGap_pos strict
  let radius := gap / 2
  have radiusPositive : 0 < radius := Fraction.Order.Field.div_pos_direct gapPositive (by decide)
  have radiusSmall : radius < gap := by
    have half := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct gapPositive
      (show (1 / 2 : Fraction.Rational) < 1 by decide)
    simpa only [radius, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
      Fraction.Field.mul_one_direct] using half
  let state := track.refine track.initial radius radiusPositive
  let refined := track.startingAt state
  have refines : state.box.Refines track.initial.box := track.nested _ _ _
  have roots := approximationEquivalent_of_initial_refines input elimination clearances track refined refines 0 0
  have exactRoot : Equivalence.Equivalent (CoherentRoot.approximation refined)
      (Sequence.Constant.constantApproximation point) :=
    ((CoherentRoot.approximation refined).tail_equivalent 0).symm.trans
      (roots.symm.trans (((CoherentRoot.approximation track).tail_equivalent 0).trans root))
  have pointInside : state.box.Contains point := exactRoot.exact_inside_box _ (by
    intro index
    rw [CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le refined (Nat.zero_le index)).contains
      (CoherentRoot.state refined index).box.contains_anchor)
  have squareSmall : radius ^ 2 < gap ^ 2 := by
    rw [pow_two, pow_two]
    exact (Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct radiusPositive radiusSmall).trans_le
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusSmall.le gapPositive.le)
  have targetRefines : state.box.Refines target := Box.Interior.refines_of_diagonal_lt_gap pointInside strict
    ((track.accurate _ _ _).trans_lt squareSmall)
  exact ⟨state, refines, targetRefines, pointInside⟩

end Purelib.RootIsolation.Track.Comparison
