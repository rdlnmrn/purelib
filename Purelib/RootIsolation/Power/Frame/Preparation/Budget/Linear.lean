module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Bounds
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Linear
import Purelib.RootIsolation.Power.Track.Linear.Owner
import Purelib.RootIsolation.Power.Track.Linear
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Polynomial.Power.Gaussian.Linear
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Translated
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.RootIsolation.Newton.Restart.Separated.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic

/-! The original scalar budget prepares actual linear power roots on their
same retained Newton squares and common boundary margin. Its positive-degree
factories select this construction or the unchanged higher-degree factory,
keeping original frames, prepared roots and complete fibre payloads.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)
open Purelib.RootIsolation.Power
open Purelib.RootIsolation.Owner.Local.Basic (LocalOwner)
open Purelib.Polynomial.Power.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Newton.Box
open Purelib.Polynomial.Clearance.Box
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}

/-- Materialize the original linear row on its exact saved Newton square with the original common clearance.

The degree-one Newton center and retained radius identify only scalar box
coordinates. The original radius bound pays budget.bound on that same
square, and the actual owner completion retains both required readbacks.
-/
private def realizeDegreeOneOwner (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (prepared : Preparation frame (budget.separationAt parameter lower))
    (radiusSame : prepared.radius = budget.radius) (one : degree.value = 1) (index : Fin degree.value) :
    Preparation.Row prepared budget.bound index := by
  let owner := prepared.owner index
  have centerRead := anchorNewtonCenter_eq_of_degree_one parameter degree one owner.input.source
  have radiusRead := owner.radius_eq.trans radiusSame
  have squareRead : owner.input.centeredBox = centeredSquare parameter budget.radius budget.radius_positive.1 := by
    apply Box.ext <;>
      simp only [-eq_self, -iff_self, RootIsolation.Newton.Restart.Separated.Basic.SeparatedRestartInput.centeredBox,
        centeredSquare, centerRead, radiusRead] <;> rfl
  have polynomialSame := rootPolynomial_eq_translated_of_degree_one parameter degree one
  let originalClearance := Boundary.Translated.translatedCoordinate_boundaryClearance parameter budget.radius_positive
  let clearance : Boundary.Basic.BoundaryClearance (rootPolynomial parameter degree) owner.input.centeredBox :=
    { bound := budget.bound
      positive := budget.bound_positive
      lower := fun point boundary => by
        have squareBoundary : Box.Boundary.OnBoxBoundary
            (centeredSquare parameter budget.radius budget.radius_positive.1) point :=
          Eq.mp (congrArg (fun box : Box => Box.Boundary.OnBoxBoundary box point) squareRead) boundary
        have scalarLower := originalClearance.lower point squareBoundary
        have evaluationRead := congrArg (fun polynomial : CoefficientPolynomial =>
          Data.Gaussian.Basic.Canonical.normSq (polynomial.eval point)) polynomialSame
        exact Fraction.Order.Basic.le_trans _ _ _ budget.bound_le_radius_sq
          (Eq.mpr (congrArg (fun reading : Fraction.Rational => budget.radius ^ 2 ≤ reading) evaluationRead)
            scalarLower) }
  have proper : owner.input.centeredBox.Proper :=
    Eq.mpr (congrArg Box.Proper squareRead)
      (Box.Square.Centered.centeredSquare_proper parameter budget.radius_positive)
  have windingRead := congrArg₂ (fun (polynomial : CoefficientPolynomial) (box : Box) =>
    Polynomial.Winding.Box.Basic.quadrupledBoxWinding polynomial box) polynomialSame squareRead
  let actualOwner : LocalOwner (rootPolynomial parameter degree) :=
    { box := owner.input.centeredBox
      proper := proper
      clearance := clearance
      rawWindingFour := windingRead.trans
        (Polynomial.Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate_centeredSquare
          parameter budget.radius_positive) }
  let saved := Track.prepareDegreeOneOwner parameter degree one actualOwner actualOwner.box
    (Box.refines_refl actualOwner.box)
  let continued : Occurrence parameter degree := ⟨owner.input.centeredBox, saved.val⟩
  let originalOccurrence := frame.owners index
  let originalCache := Track.Cache.prepare originalOccurrence.2
  let preparedCache := Track.Cache.prepare continued.2
  let originalRaw := CoherentNamed.ofApproximation originalCache.tail.val
  let originalValue := Track.prepareRoot nonzero originalOccurrence.2 originalCache.tail.val
    originalCache.tail_eq originalRaw rfl
  let preparedRaw := CoherentNamed.ofApproximation preparedCache.tail.val
  let preparedValue := Track.prepareRoot nonzero continued.2 preparedCache.tail.val
    preparedCache.tail_eq preparedRaw rfl
  let originalRawPower := Track.rawRoot_power_of_values_with_scale originalOccurrence.2 originalCache.tail.val
    originalCache.tail_eq originalRaw rfl originalCache.residualScale
  let preparedRawPower := Track.rawRoot_power_of_values_with_scale continued.2 preparedCache.tail.val
    preparedCache.tail_eq preparedRaw rfl preparedCache.residualScale
  let left := Track.root_equivalent_parameter_of_degree_one_of_values nonzero originalOccurrence.2 one
    originalCache.tail.val originalCache.tail_eq originalRaw rfl originalValue.val originalValue.property
    originalRawPower
  let right := Track.root_equivalent_parameter_of_degree_one_of_values nonzero continued.2 one
    preparedCache.tail.val preparedCache.tail_eq preparedRaw rfl preparedValue.val preparedValue.property
    preparedRawPower
  let actualAgreement := left.trans right.symm
  let agreement := actualAgreement.transport (congrArg CoherentNamed.name originalValue.property)
    (congrArg CoherentNamed.name preparedValue.property)
  let originalRawEquation := originalRawPower.transport
    (congrArg (fun count => (Name.Coherent.Power.positivePower originalRaw count).name)
      (congrArg (fun count : Nat => count - 1) one)) rfl
  let preparedRawEquation := preparedRawPower.transport
    (congrArg (fun count => (Name.Coherent.Power.positivePower preparedRaw count).name)
      (congrArg (fun count : Nat => count - 1) one)) rfl
  let originalTailComparison : Equivalent originalCache.approximation.val originalCache.tail.val :=
    Eq.mpr (congrArg (fun actual : Sequence.ApproximationData =>
      Equivalent originalCache.approximation.val actual) originalCache.tail.property)
      (originalCache.approximation.val.tail_equivalent originalCache.baseIndex.val)
  let preparedTailComparison : Equivalent preparedCache.approximation.val preparedCache.tail.val :=
    Eq.mpr (congrArg (fun actual : Sequence.ApproximationData =>
      Equivalent preparedCache.approximation.val actual) preparedCache.tail.property)
      (preparedCache.approximation.val.tail_equivalent preparedCache.baseIndex.val)
  let originalFullEquation := (Sequence.Name.Equivalence.approximationEquivalent_toNamed originalTailComparison).trans
    originalRawEquation
  let preparedFullEquation := (Sequence.Name.Equivalence.approximationEquivalent_toNamed preparedTailComparison).trans
    preparedRawEquation
  let rawComparison := originalFullEquation.trans preparedFullEquation.symm
  exact ⟨⟨continued, saved.property.1, saved.property.2, saved.property.1.symm⟩,
    ⟨originalCache, preparedCache⟩, ⟨rawComparison, agreement⟩⟩

/-- Prepare the original degree-one root bank with the same supplied frame and retained scalar budget.

One original prepareAt result is retained before the dependent-vector
callback. Every row keeps its saved Newton square, common radius and exact
budget.bound; no higher-degree isolation or elimination is constructed.
-/
def realizeAtDegreeOne (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) (one : degree.value = 1) :
    RealizationAt budget parameter lower frame := by
  let prepared := budget.prepareAt parameter lower upper frame supported
  have same : prepared.radius = budget.radius := budget.prepareAt_radius parameter lower upper frame supported
  let rows := Vector.DependentVector.ofFn (realizeDegreeOneOwner budget parameter lower frame prepared same one)
  let roots : Preparation.Realization prepared := ⟨⟨budget.bound, budget.bound_positive⟩, rows⟩
  exact ⟨⟨prepared, same⟩, roots, rfl⟩

/-- Prepare the same original frame at every positive degree with the same retained budget.

The higher branch invokes the original factory unchanged. The linear
branch materializes its actual original rows and exact cache readbacks.
-/
def realizeAtPositive (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) :
    RealizationAt budget parameter lower frame :=
  if two : 2 ≤ degree.value then budget.realizeAt parameter lower upper frame supported two
  else budget.realizeAtDegreeOne parameter lower upper frame supported
    (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge two)) degree.positive)

/-- The positive-degree preparation retains the complete original higher-degree payload. -/
theorem realizeAtPositive_eq_of_two (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) {nonzero : parameter ≠ 0}
    (frame : Frame nonzero degree) (supported : Frame.Supported frame) (two : 2 ≤ degree.value) :
    budget.realizeAtPositive parameter lower upper frame supported =
      budget.realizeAt parameter lower upper frame supported two := by
  unfold realizeAtPositive
  rewrite [dite_eq_left two]
  rfl

namespace FibreAt

/-- Prepare the supplied identical original realization at every positive degree.

The same original is retained as a value. One positive-degree preparation
and its materialized prepared frame supply the original FibreAt fields.
-/
def ofPositiveOriginal (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree) :
    FibreAt budget parameter lower :=
  let prepared := budget.realizeAtPositive parameter lower upper original.2.val original.supported
  let frame := prepared.roots.toFrame
  ⟨original, prepared, frame, rfl⟩

/-- Positive-degree preparation retains the exact supplied original frame realization. -/
theorem ofPositiveOriginal_original (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree) :
    (ofPositiveOriginal budget parameter lower upper original).original = original := by
  unfold ofPositiveOriginal
  rfl

/-- The supplied-original positive factory retains the full original higher-degree FibreAt payload. -/
theorem ofPositiveOriginal_eq_of_two (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) (original : Frame.Realization parameter degree)
    (two : 2 ≤ degree.value) :
    ofPositiveOriginal budget parameter lower upper original =
      ofOriginal budget parameter lower upper original two := by
  let pack (prepared : RealizationAt budget parameter lower original.2.val) : FibreAt budget parameter lower :=
    ⟨original, prepared, prepared.roots.toFrame, rfl⟩
  exact congrArg pack
    (realizeAtPositive_eq_of_two budget parameter lower upper original.2.val original.supported two)

/-- Automatically materialize the original prepared fibre at every positive retained power degree.

The same positive lower bound proves the actual radicand nonzero. The
positive-degree original-frame factory and supplied-original preparation
then retain the complete original frame, caches, root bank and frame view.
-/
def ofParameter (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) : FibreAt budget parameter lower :=
  let original := Frame.Realization.ofPositiveParameter (budget.parameter_ne_zero parameter lower) degree
  ofPositiveOriginal budget parameter lower upper original

/-- The automatic positive fibre retains the exact original higher-degree construction when that branch applies. -/
theorem ofParameter_eq_of_two (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter)
    (upper : normSq parameter ≤ budget.upper) (two : 2 ≤ degree.value) :
    ofParameter budget parameter lower upper = ofOriginal budget parameter lower upper
      (Frame.Realization.ofParameter (budget.parameter_ne_zero parameter lower) degree two) two := by
  unfold ofParameter
  exact (congrArg (fun original : Frame.Realization parameter degree =>
    ofPositiveOriginal budget parameter lower upper original)
      (Frame.Realization.ofPositiveParameter_eq_of_two (budget.parameter_ne_zero parameter lower) degree two)).trans
        (ofPositiveOriginal_eq_of_two budget parameter lower upper _ two)

end FibreAt

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
