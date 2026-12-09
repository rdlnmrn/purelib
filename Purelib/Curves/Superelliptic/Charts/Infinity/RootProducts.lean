module

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Power.Orbits
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Gaussian.Power
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility

public import Purelib.Curves.Superelliptic.Charts.Infinity
public import Purelib.Curves.Superelliptic.Charts.Infinity.Components
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Outputs
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.Data.Fin.Bijection.Search
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Polynomial.Dense.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws

open Purelib.RootIsolation.Residual

/-!
# Saved leading-root products at infinity

One actual leading-coefficient isolation and its original root Family retain
all geometric outputs. One fixed original root is multiplied with each saved
unit-loop output, and the original complete localization selects every product.
Its positive isolation gaps and cancellation by the nonzero leading power
prove a bijection with the same original leading-coefficient root owners.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)

namespace RootProducts

variable {parameter : Canonical} {nonzero : parameter ≠ 0}
  {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- The same retained multiplication output realizes its original coherent operand product. -/
private def product_named (first second : GeometricApproximation)
    (product : {value : GeometricApproximation // value = first.mul second}) :
    NamedEquivalent (CoherentNamed.mul (CoherentNamed.ofApproximation first.toApproximation)
      (CoherentNamed.ofApproximation second.toApproximation)).name product.val.toApproximation.toNamed :=
  Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    first.toApproximation second.toApproximation product.val.toApproximation (fun stage =>
      (congrArg (fun value : GeometricApproximation => value.sample stage) product.property).trans
        (GeometricApproximation.mul_sample first second stage))

/-- Select one saved-anchor product using the supplied actual ambient, track and original certificate. -/
private def prepareEntry (ambient : Geometry.Rational.Box)
    (track : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (certificate : CoherentRoot.CertifiedName track)
    (localized : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (output : {value : GeometricApproximation // value = certificate.geometric})
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :=
  let selected := Power.Localization.selectProduct nonzero degreeTwo localized certificate output factor unit
  (⟨output, selected⟩ :
    (saved : {value : GeometricApproximation // value = certificate.geometric}) ×
      (product : {value : GeometricApproximation // value = saved.val.mul factor}) ×
        Provenance.Power.PowerIdentity
          (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter ×
        localized.RootSelection product.val)

/-- Materialize all unit-factor products of one actual saved original anchor output. -/
private def prepareEntries (ambient : Geometry.Rational.Box)
    (track : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree) ambient)
    (certificate : CoherentRoot.CertifiedName track)
    (localized : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (output : {value : GeometricApproximation // value = certificate.geometric})
    (factors : Fin degree.value → GeometricApproximation)
    (units : ∀ index, Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation (factors index).toApproximation) degree.value 1) :
    DependentVector (fun index : Fin degree.value =>
      (saved : {value : GeometricApproximation // value = certificate.geometric}) ×
        (product : {value : GeometricApproximation // value = saved.val.mul (factors index)}) ×
          Provenance.Power.PowerIdentity
            (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter ×
          localized.RootSelection product.val) :=
  DependentVector.ofFn (fun index => prepareEntry ambient track certificate localized output
    (factors index) (units index))

/-- Equal selected owners compare two actual products through one saved original target Family output. -/
private def selected_equivalent (frame : Preparation.Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (outputs : frame.Outputs roots)
    (localized : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (localized_eq : localized = frame.localization) (first last : GeometricApproximation)
    (firstSelected : localized.RootSelection first) (lastSelected : localized.RootSelection last)
    (same : Power.Localization.ownerIndex firstSelected = Power.Localization.ownerIndex lastSelected) :
    NamedEquivalent first.toApproximation.toNamed last.toApproximation.toNamed := by
  cases localized_eq
  let firstIndex := Power.Localization.ownerIndex firstSelected
  let lastIndex := Power.Localization.ownerIndex lastSelected
  let firstComparison := frame.selection_output_equivalent roots first firstSelected (outputs.get firstIndex)
  let lastComparison := frame.selection_output_equivalent roots last lastSelected (outputs.get lastIndex)
  have names : (outputs.get firstIndex).val.toApproximation.toNamed =
      (outputs.get lastIndex).val.toApproximation.toNamed :=
    congrArg (fun index => (outputs.get index).val.toApproximation.toNamed) same
  exact (firstComparison.transport rfl names).trans lastComparison.symm

/-- A stored entry's product realizes the same fixed saved anchor and its supplied actual factor. -/
private def entry_named (frame : Preparation.Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks)
    (localized : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (factor : GeometricApproximation) (index : Fin degree.value)
    (entry : Preparation.Prepared.ProductEntry frame roots localized factor index)
    (anchor : {value : GeometricApproximation // value = (frame.root roots index).geometric}) :
    NamedEquivalent (CoherentNamed.mul (CoherentNamed.ofApproximation anchor.val.toApproximation)
      (CoherentNamed.ofApproximation factor.toApproximation)).name entry.product.val.toApproximation.toNamed :=
  product_named anchor.val factor ⟨entry.product.val, entry.product.property.trans
    (congrArg (fun value : GeometricApproximation => value.mul factor)
      (entry.output.property.trans anchor.property.symm))⟩

/-- Original product selection is injective on any supplied pairwise distinct unit-factor outputs. -/
private theorem entries_injective (frame : Preparation.Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (outputs : frame.Outputs roots)
    (localized : Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree degreeTwo))
    (localized_eq : localized = frame.localization) (factors : Fin degree.value → GeometricApproximation)
    (distinct : ∀ first last, first ≠ last →
      NamedEquivalent (factors first).toApproximation.toNamed (factors last).toApproximation.toNamed → False)
    (entries : DependentVector (fun index : Fin degree.value => Preparation.Prepared.ProductEntry frame roots localized
      (factors index) ⟨0, degree.positive⟩)) :
    Function.Injective (fun index => Power.Localization.ownerIndex (entries.get index).selection) := by
  intro first last same
  by_cases equal : first = last
  · exact equal
  · let firstEntry := entries.get first
    let lastEntry := entries.get last
    let anchor := outputs.get ⟨0, degree.positive⟩
    have firstAnchor : firstEntry.output.val = anchor.val :=
      firstEntry.output.property.trans anchor.property.symm
    have lastAnchor : lastEntry.output.val = anchor.val :=
      lastEntry.output.property.trans anchor.property.symm
    let firstProduct : {value : GeometricApproximation // value = anchor.val.mul (factors first)} :=
      ⟨firstEntry.product.val, firstEntry.product.property.trans
        (congrArg (fun value : GeometricApproximation => value.mul (factors first)) firstAnchor)⟩
    let lastProduct : {value : GeometricApproximation // value = anchor.val.mul (factors last)} :=
      ⟨lastEntry.product.val, lastEntry.product.property.trans
        (congrArg (fun value : GeometricApproximation => value.mul (factors last)) lastAnchor)⟩
    have products := selected_equivalent frame roots outputs localized localized_eq
      firstEntry.product.val lastEntry.product.val firstEntry.selection lastEntry.selection same
    have multiplied := (product_named anchor.val (factors first) firstProduct).trans
      (products.trans (product_named anchor.val (factors last) lastProduct).symm)
    have cancelled := Division.Cancellation.coherentMul_cancel_left_of_power
      (CoherentNamed.ofApproximation anchor.val.toApproximation)
      (CoherentNamed.ofApproximation (factors first).toApproximation)
      (CoherentNamed.ofApproximation (factors last).toApproximation) (CoherentNamed.Coherence.exact parameter)
      (Name.Apart.Exact.exactApart parameter nonzero) degree.value degree.positive
      (frame.output_equation roots ⟨0, degree.positive⟩ anchor) multiplied
    exact (distinct first last equal cancelled).elim

end RootProducts

/-- The original infinity frame, Family outputs, anchor products and their once-computed complete owner matching. -/
@[expose] def RootProducts {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : Type 2 :=
  (components : Components curve) ×
  (frame : Preparation.Prepared (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
    curve.rootDegree curve.sheetsAtLeastTwo) ×
  ((roots : CoherentRoot.Family frame.isolation.tracks) ×
    frame.Outputs roots ×
    (localization : {value : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
        curve.rootDegree curve.sheetsAtLeastTwo) // value = frame.localization}) ×
    (entries : DependentVector (fun index : Fin sheets => Preparation.Prepared.ProductEntry
      frame roots localization.val (components.loop.output index) ⟨0, curve.rootDegree.positive⟩)) ×
    {value : Bijection sheets sheets // ∀ index, value.forward index =
      Power.Localization.ownerIndex (entries.get index).selection} ×
    {value : Box // value = RootRadius.Box.largeSquareBox
      (Power.Gaussian.rootPolynomial curve.polynomial.leadingCoeff curve.rootDegree)})

namespace RootProducts

section

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

/-- The actual unit loop, reverse-degree action and complete original component packets. -/
@[expose] def components (prepared : RootProducts curve) : Components curve := prepared.1

/-- The leading-coefficient frame with its original input, elimination and isolation. -/
@[expose] def frame (prepared : RootProducts curve) :
    Preparation.Prepared (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
      curve.rootDegree curve.sheetsAtLeastTwo := prepared.2.1

/-- The original complete leading-coefficient root Family and its retained state caches. -/
@[expose] def roots (prepared : RootProducts curve) :
    CoherentRoot.Family prepared.frame.isolation.tracks := prepared.2.2.1

/-- The materialized geometric outputs of the leading-coefficient root Family. -/
@[expose] def outputs (prepared : RootProducts curve) :
    prepared.frame.Outputs prepared.roots := prepared.2.2.2.1

/-- The localization sharing the leading frame's saved elimination and isolation. -/
@[expose] def localization (prepared : RootProducts curve) :
    {value : Global.Assignment.Preparation
      (Power.Isolation.isolationInput (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero)
        curve.rootDegree curve.sheetsAtLeastTwo) // value = prepared.frame.localization} := prepared.2.2.2.2.1

/-- The anchor-by-unit products, equations and owner selections for every sheet. -/
@[expose] def entries (prepared : RootProducts curve) :
    DependentVector (fun index : Fin sheets => Preparation.Prepared.ProductEntry
      prepared.frame prepared.roots prepared.localization.val
      (prepared.components.loop.output index) ⟨0, curve.rootDegree.positive⟩) := prepared.2.2.2.2.2.1

/-- The once-computed bijection from unit owners to original infinity-frame owners. -/
@[expose] def matchingData (prepared : RootProducts curve) :
    {value : Bijection sheets sheets // ∀ index, value.forward index =
      Power.Localization.ownerIndex (prepared.entries.get index).selection} := prepared.2.2.2.2.2.2.1

/-- The original leading-root ambient box retained by the product preparation. -/
@[expose] def leadingAmbient (prepared : RootProducts curve) :
    {value : Box // value = RootRadius.Box.largeSquareBox
      (Power.Gaussian.rootPolynomial curve.polynomial.leadingCoeff curve.rootDegree)} := prepared.2.2.2.2.2.2.2

/-- The saved frame is the same original infinity frame at the same leading coefficient. -/
theorem frame_eq (prepared : RootProducts curve) : prepared.frame.frame = curve.infinityFrame :=
  prepared.frame.frame_eq

/-- Read one actual saved anchor-by-unit product, equation and original complete owner selection. -/
@[expose] def entry (prepared : RootProducts curve) (index : Fin sheets) :
    Preparation.Prepared.ProductEntry prepared.frame prepared.roots prepared.localization.val
      (prepared.components.loop.output index) ⟨0, curve.rootDegree.positive⟩ := prepared.entries.get index

/-- Read the once-computed original finite matching from saved unit owners to original infinity-frame owners. -/
@[expose] def matching (prepared : RootProducts curve) : Bijection sheets sheets := prepared.matchingData.val

/-- The saved matching reads the original selected owner of the same actual product. -/
theorem matching_forward (prepared : RootProducts curve) (index : Fin sheets) :
    prepared.matching.forward index = Power.Localization.ownerIndex (prepared.entry index).selection :=
  prepared.matchingData.property index

/-- Read the original coherent view of the same stored anchor-by-unit product program. -/
@[expose] def reading (prepared : RootProducts curve) (index : Fin sheets) : CoherentNamed :=
  CoherentNamed.ofApproximation (prepared.entry index).product.val.toApproximation

/-- Each actual saved product satisfies the original leading-coefficient power equation. -/
def equation (prepared : RootProducts curve) (index : Fin sheets) :
    Provenance.Power.PowerIdentity (prepared.reading index) sheets curve.polynomial.leadingCoeff :=
  (prepared.entry index).equation

/-- The same saved product compares to the actual original infinity-root output at its selected matched owner. -/
def reading_equivalent (prepared : RootProducts curve) (index : Fin sheets) :
    NamedEquivalent (prepared.reading index).name
      (prepared.outputs.get (prepared.matching.forward index)).val.toApproximation.toNamed :=
  (prepared.frame.selected_output prepared.roots prepared.outputs prepared.localization.val
    prepared.localization.property (prepared.entry index).product.val (prepared.entry index).selection).transport rfl
      (congrArg (fun owner => (prepared.outputs.get owner).val.toApproximation.toNamed)
        (prepared.matching_forward index).symm)

/-- Every original leading-root output compares to the same saved product at its bounded inverse matching index. -/
def output_equivalent (prepared : RootProducts curve) (index : Fin sheets) :
    NamedEquivalent (prepared.reading (prepared.matching.backward index)).name
      (prepared.outputs.get index).val.toApproximation.toNamed :=
  (prepared.reading_equivalent (prepared.matching.backward index)).transport rfl
    (congrArg (fun owner => (prepared.outputs.get owner).val.toApproximation.toNamed)
      (prepared.matching.forward_backward index))

/-- The same actual loop action multiplies saved leading products by its actual selected phase.

The operational comparison uses the supplied loop's original saved output
action, the same fixed anchor and the same actual retained product programs.
It does not identify unrelated isolated root families or replace an action
by the scalar power equations alone.
-/
def reading_forward (prepared : RootProducts curve) (index : Fin sheets) :
    NamedEquivalent (prepared.reading (prepared.components.loop.phase.permutation.forward index)).name
      (CoherentNamed.mul (prepared.reading index) prepared.components.loop.programs.values.value.val).name := by
  let anchor := prepared.outputs.get ⟨0, curve.rootDegree.positive⟩
  let source := prepared.components.loop.output index
  let target := prepared.components.loop.output (prepared.components.loop.phase.permutation.forward index)
  let anchorName := CoherentNamed.ofApproximation anchor.val.toApproximation
  let sourceName := CoherentNamed.ofApproximation source.toApproximation
  let targetName := CoherentNamed.ofApproximation target.toApproximation
  let phase := prepared.components.loop.programs.values.value.val
  have first := entry_named prepared.frame prepared.roots prepared.localization.val source
    ⟨0, curve.rootDegree.positive⟩ (prepared.entry index) anchor
  have last := entry_named prepared.frame prepared.roots prepared.localization.val target
    ⟨0, curve.rootDegree.positive⟩
    (prepared.entry (prepared.components.loop.phase.permutation.forward index)) anchor
  have action := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    anchorName anchorName targetName (CoherentNamed.mul sourceName phase) (NamedEquivalent.refl _)
      (prepared.components.loop.output_forward index)
  have reassociate := (Name.Coherent.Arithmetic.Product.Laws.coherentMul_assoc anchorName sourceName phase).symm
  have replace := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    (CoherentNamed.mul anchorName sourceName) (prepared.reading index) phase phase first (NamedEquivalent.refl _)
  exact last.symm.trans (action.trans (reassociate.trans replace))

/-- Read the original selected infinity-root owner at one actual saved component occurrence. -/
@[expose] def component_owner (prepared : RootProducts curve) (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) : Fin sheets :=
  prepared.matching.forward ((prepared.components.component component).2.get position)

/-- Read the same actual saved leading product at one original component occurrence. -/
@[expose] def component_reading (prepared : RootProducts curve)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) : CoherentNamed :=
  prepared.reading ((prepared.components.component component).2.get position)

/-- Each component reading compares to its same matched original leading-coefficient root output. -/
def component_equivalent (prepared : RootProducts curve) (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    NamedEquivalent (prepared.component_reading component position).name
      (prepared.outputs.get (prepared.component_owner component position)).val.toApproximation.toNamed :=
  prepared.reading_equivalent ((prepared.components.component component).2.get position)

/-- The exact saved infinity-action successor carries the same matched original leading-root owner labels. -/
theorem component_owner_successor (prepared : RootProducts curve)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    prepared.matching.forward
      (prepared.components.action.forward ((prepared.components.component component).2.get position)) =
      prepared.component_owner component
        (Fin.Cyclic.Successor.cyclicSuccessor (prepared.components.component component).2.labels_positive position) :=
  congrArg prepared.matching.forward (prepared.components.component_successor component position)

end

section

variable {sheets : Nat} {curve : Curve sheets}

/-- One saved reverse step divides the same leading-root reading by the actual retained phase value.

The original forward-step comparison at the predecessor has the same phase
factor. Its retained apartness cancels that factor against the original
quotient, preserving both actual leading-root readings.
-/
private def reading_backward (prepared : RootProducts curve)
    (apart : Name.Basic.Named.Apart prepared.components.loop.programs.values.value.val.name) (index : Fin sheets) :
    NamedEquivalent (prepared.reading (prepared.components.loop.phase.permutation.backward index)).name
      (CoherentNamed.div (prepared.reading index) prepared.components.loop.programs.values.value.val apart).name := by
  let previous := prepared.components.loop.phase.permutation.backward index
  let phase := prepared.components.loop.programs.values.value.val
  have forward := (prepared.reading_forward previous).transport
    (congrArg (fun value : Fin sheets => (prepared.reading value).name)
      (prepared.components.loop.phase.permutation.forward_backward index)) rfl
  exact (Division.Cancellation.coherentMul_cancel_right phase
    (CoherentNamed.div (prepared.reading index) phase apart) (prepared.reading previous) apart
    ((Division.Cancellation.coherentDiv_mul_cancel (prepared.reading index) phase apart).trans forward)).symm

/-- Saved reverse powers compare the original leading products with division by the same retained phase.

Induction follows the original reverse permutation one step at a time.
Each quotient uses the same saved phase and its same apartness; the
intermediate original root reading remains the retained predecessor.
-/
private def reading_reverse_power (prepared : RootProducts curve)
    (apart : Name.Basic.Named.Apart prepared.components.loop.programs.values.value.val.name)
    (steps : Nat) (index : Fin sheets) :
    NamedEquivalent
      (prepared.reading ((Bijection.power prepared.components.loop.phase.permutation.reverse steps).forward index)).name
      (CoherentNamed.divPower (prepared.reading index) prepared.components.loop.programs.values.value.val apart
        steps).name := by
  induction steps with
  | zero => exact NamedEquivalent.refl _
  | succ steps previous =>
      let atIndex := (Bijection.power prepared.components.loop.phase.permutation.reverse steps).forward index
      let phase := prepared.components.loop.programs.values.value.val
      exact (reading_backward prepared apart atIndex).trans
        (Name.Coherent.Division.Equivalence.coherentDiv_respects
          (prepared.reading atIndex) (CoherentNamed.divPower (prepared.reading index) phase apart steps)
          phase phase apart apart previous (NamedEquivalent.refl _))

/-- Equal divided powers of original leading readings identify their same retained infinity component.

The actual saved phase action and its primitive period identify a gcd-divisible
step between the original labels. The computed quotient Bézout witnesses put
that same step in the original reverse-degree orbit, whose cached label
uniqueness identifies the component occurrence. No component count is used
to infer equality, and no chart unit at a nonzero parameter is substituted
for its different leading-coefficient reading.
-/
theorem component_eq_of_leading_powers (prepared : RootProducts curve)
    (first last : Fin prepared.components.components.length)
    (same : NamedEquivalent
      (Name.Coherent.Power.namedPower (prepared.reading (prepared.components.component first).1)
        curve.infinityBasePower).name
      (Name.Coherent.Power.namedPower (prepared.reading (prepared.components.component last).1)
        curve.infinityBasePower).name) : first = last := by
  let action := prepared.components.loop.phase.permutation
  have cycle : Bijection.IsSingleCycle action :=
    curve.powerMonodromy_isSingleCycle.of_same
      (Bijection.same_symm prepared.components.loop.phase.permutation_agrees)
  have reverseCycle := Bijection.Cycle.IsSingleCycle.reverse cycle
  let firstLabel := (prepared.components.component first).1
  let lastLabel := (prepared.components.component last).1
  obtain ⟨steps, reaches⟩ := reverseCycle.reaches firstLabel lastLabel
  let phase := prepared.components.loop.programs.values.value.val
  let phaseApart : Name.Basic.Named.Apart phase.name :=
    Eq.mpr (congrArg (fun value : CoherentNamed => Name.Basic.Named.Apart value.name)
      prepared.components.loop.programs.values.value.property)
      prepared.components.loop.phase.phase.selected.apart
  let numerator := Name.Coherent.Power.namedPower (prepared.reading firstLabel) curve.infinityBasePower
  let period := steps.val * curve.infinityBasePower
  have reached :
      (Bijection.power action.reverse steps.val).forward firstLabel = lastLabel :=
    (Bijection.power_forward action.reverse steps.val firstLabel).trans reaches
  have moved := (reading_reverse_power prepared phaseApart steps.val firstLabel).transport
    (congrArg (fun value : Fin sheets => (prepared.reading value).name) reached) rfl
  have raised := (Name.Coherent.Power.namedPower_respects (prepared.reading lastLabel)
    (CoherentNamed.divPower (prepared.reading firstLabel) phase phaseApart steps.val)
    moved curve.infinityBasePower).trans
      (CoherentNamed.divPower.power_equivalent (prepared.reading firstLabel) phase phaseApart
        steps.val curve.infinityBasePower)
  have fixed : NamedEquivalent (CoherentNamed.divPower numerator phase phaseApart period).name numerator.name :=
    raised.symm.trans same.symm
  have cleared : NamedEquivalent
      (CoherentNamed.mul numerator (Name.Coherent.Power.namedPower phase period)).name
      (CoherentNamed.mul numerator (CoherentNamed.Coherence.exact 1)).name :=
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects numerator
      (CoherentNamed.divPower numerator phase phaseApart period)
      (Name.Coherent.Power.namedPower phase period) (Name.Coherent.Power.namedPower phase period)
      fixed.symm (NamedEquivalent.refl _)).trans
        ((CoherentNamed.divPower.mul_cancel numerator phase phaseApart period).trans
          (Arithmetic.Mul.coherentMul_one_right numerator).symm)
  have firstPower : NamedEquivalent (Name.Coherent.Power.namedPower numerator sheets).name
      (CoherentNamed.Coherence.exact (curve.polynomial.leadingCoeff ^ curve.infinityBasePower)).name :=
    ((Name.Coherent.Power.namedPower_compose (prepared.reading firstLabel)
      curve.infinityBasePower sheets).transport rfl
        (congrArg (fun value : Nat => (Name.Coherent.Power.namedPower (prepared.reading firstLabel) value).name)
          (Nat.mul_comm curve.infinityBasePower sheets))).trans
      ((Name.Coherent.Power.namedPower_compose (prepared.reading firstLabel) sheets curve.infinityBasePower).symm.trans
        ((Name.Coherent.Power.namedPower_respects (Name.Coherent.Power.namedPower (prepared.reading firstLabel) sheets)
          (CoherentNamed.Coherence.exact curve.polynomial.leadingCoeff)
          (prepared.equation firstLabel) curve.infinityBasePower).trans
            (Name.Coherent.Power.namedPower_exact_equivalent curve.polynomial.leadingCoeff curve.infinityBasePower)))
  have nonzero := Gaussian.Power.pow_ne_zero_direct curve.polynomial.leadingCoeff
    (Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero) curve.infinityBasePower
  have unit := Division.Cancellation.coherentMul_cancel_left_of_power numerator
    (Name.Coherent.Power.namedPower phase period) (CoherentNamed.Coherence.exact 1)
    (CoherentNamed.Coherence.exact (curve.polynomial.leadingCoeff ^ curve.infinityBasePower))
    (Name.Apart.Exact.exactApart _ nonzero) sheets curve.rootDegree.positive firstPower cleared
  have divides : sheets ∣ steps.val * curve.infinityBasePower :=
    prepared.components.loop.power_period_dvd period unit
  have sheetRead : curve.ramificationDivisor * curve.infinityBasePower = sheets :=
    (Nat.mul_comm _ _).trans (Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets)
  have multiplied : curve.ramificationDivisor * curve.infinityBasePower ∣ steps.val * curve.infinityBasePower :=
    Eq.mpr (congrArg (fun value : Nat => value ∣ steps.val * curve.infinityBasePower) sheetRead) divides
  have divisorSteps : curve.ramificationDivisor ∣ steps.val :=
    Nat.Divisibility.of_mul_dvd_mul_right curve.infinityBasePower_pos multiplied
  let orbit := (prepared.components.component first).2
  have transported (actual : Bijection sheets sheets)
      (actual_eq : actual = Bijection.power action.reverse curve.polynomial.natDegree)
      (stored : actual.Orbit firstLabel) :
      Bijection.iterateForward action.reverse steps.val firstLabel ∈ stored.labels := by
    cases actual_eq
    exact stored.mem_of_gcd_dvd_steps reverseCycle curve.polynomial.natDegree
      steps.val divisorSteps
  have inFirst : lastLabel ∈ orbit.labels :=
    Eq.mp (congrArg (fun value : Fin sheets => value ∈ orbit.labels) reaches)
      (transported prepared.components.action prepared.components.action_eq orbit)
  obtain ⟨position, reads⟩ := orbit.mem_iff.mp inFirst
  let firstPosition : prepared.components.decomposition.Position := ⟨first, position⟩
  let lastPosition : prepared.components.decomposition.Position :=
    ⟨last, ⟨0, (prepared.components.component last).2.labels_positive⟩⟩
  have sameRead : prepared.components.decomposition.read firstPosition =
      prepared.components.decomposition.read lastPosition :=
    reads.trans (prepared.components.component last).2.first.symm
  exact congrArg (fun value : prepared.components.decomposition.Position => value.1)
    (prepared.components.decomposition.read_injective sameRead)

end

section

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]

/-- Prepare one leading-coefficient Family and select every saved-loop product once in its same complete isolation.

The original input and elimination are bound before the frame and Family.
Every root output is materialized once; the zero-index anchor is reused by
all products. The complete finite matching is derived from original positive
isolation gaps and the nonzero leading-power equation without a supplied action.
-/
def ofComponents {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (components : Components curve) : RootProducts curve :=
  let nonzero := Basic.DensePolynomial.leadingCoeff_ne_zero curve.nonzero
  let polynomial := Power.Gaussian.rootPolynomial curve.polynomial.leadingCoeff curve.rootDegree
  let ambient := RootRadius.Box.largeSquareBox polynomial
  let input := Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo
  let localized := Global.Assignment.Preparation.ofInput input
  let frame := Preparation.fromCachedIsolation nonzero curve.rootDegree curve.sheetsAtLeastTwo input rfl
    localized.elimination localized.elimination_eq localized.output localized.output_eq
  let roots : CoherentRoot.Family (polynomial := polynomial) (ambient := ambient) frame.isolation.tracks :=
    CoherentRoot.Family.ofTracks (polynomial := polynomial) (ambient := ambient)
      input.degreePositive frame.isolation.tracks
  let outputs := frame.prepareOutputs roots
  let localization := frame.localization
  let units := components.loop.prepareOutputEquations
  let anchor : Fin sheets := ⟨0, curve.rootDegree.positive⟩
  let rawEntries :=
    prepareEntries ambient (frame.track anchor).val (frame.root roots anchor) localization
      (outputs.get anchor) components.loop.output units.get
  let entries : DependentVector (fun index : Fin sheets => Preparation.Prepared.ProductEntry
      frame roots localization (components.loop.output index) anchor) :=
    DependentVector.ofFn (fun index =>
      let entry := rawEntries.get index
      ⟨entry.1, entry.2.1, entry.2.2.1, entry.2.2.2⟩)
  let injective := entries_injective frame roots outputs localization rfl components.loop.output
    components.loop.output_distinct entries
  let map := fun index => Power.Localization.ownerIndex (entries.get index).selection
  let matching := Bijection.ofInjectiveEndomap map injective
  ⟨components, frame, ⟨roots, outputs, ⟨localization, rfl⟩, entries, ⟨matching, fun _ => rfl⟩, ⟨ambient, rfl⟩⟩⟩

/-- Prepare the original unit loop, its complete infinity components and their leading-root products once. -/
def ofCurve {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : RootProducts curve :=
  let components := Components.ofCurve curve
  ofComponents curve components

/-- The supplied-component construction retains that exact actual loop and component decomposition. -/
theorem ofComponents_components {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] (components : Components curve) :
    (ofComponents curve components).components = components := by rfl

/-- Prepare the original product bank together with the same loop's ordered edge phases.

One component construction supplies both the product bank and its retained
phase sidecar. The supplied component and its original complete loop are not
prepared a second time.
-/
def ofCurveWithPhases {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    (products : RootProducts curve) × products.components.loop.Phases := by
  let retained := Components.ofCurveWithPhases curve
  let products := ofComponents curve retained.1
  have same : products.components.loop = retained.1.loop :=
    congrArg Components.loop (ofComponents_components curve retained.1)
  exact ⟨products, Eq.mpr (congrArg (fun actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo =>
    actual.Phases) same) retained.2⟩

/-- The phase-producing construction retains the same complete original product bank. -/
theorem ofCurveWithPhases_products {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    (ofCurveWithPhases curve).1 = ofCurve curve := by
  change ofComponents curve (Components.ofCurveWithPhases curve).1 =
    ofComponents curve (Components.ofCurve curve)
  exact congrArg (ofComponents curve) (Components.ofCurveWithPhases_components curve)

/-- The product producer retains the complete original loop and its same edge-phase bank. -/
theorem ofCurveWithPhases_loop_pair {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    let retained := ofCurveWithPhases curve
    (⟨retained.1.components.loop, retained.2⟩ :
      (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) × actual.Phases) =
      Loop.prepareWithPhases curve.rootDegree curve.sheetsAtLeastTwo := by
  have pairTransport {α : Type 2} {family : α → Type 2} {first last : α}
      (same : first = last) (saved : family last) :
      (⟨first, Eq.mpr (congrArg family same) saved⟩ : (actual : α) × family actual) =
        ⟨last, saved⟩ := by
    cases same
    rfl
  let retained := Components.ofCurveWithPhases curve
  have same : (ofComponents curve retained.1).components.loop = retained.1.loop :=
    congrArg Components.loop (ofComponents_components curve retained.1)
  change (⟨(ofComponents curve retained.1).components.loop,
    Eq.mpr (congrArg (fun value : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo => value.Phases)
      same) retained.2⟩ :
      (value : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) × value.Phases) =
    Loop.prepareWithPhases curve.rootDegree curve.sheetsAtLeastTwo
  exact (pairTransport same retained.2).trans (Components.ofCurveWithPhases_loop_pair curve)

/-- The retained product loop's edge and phase spine is its exact original chain preparation. -/
theorem ofCurveWithPhases_fromPreparation {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    let retained := ofCurveWithPhases curve
    let actual := retained.1.components.loop
    UnitChain.EdgeEntries.Phases.FromPreparation
      actual.frames.chain.val actual.frames.chainEntries actual.frames.last actual.path.1.edges retained.2 := by
  let family := fun pair : (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo) × actual.Phases =>
    UnitChain.EdgeEntries.Phases.FromPreparation
      pair.1.frames.chain.val pair.1.frames.chainEntries pair.1.frames.last pair.1.path.1.edges pair.2
  exact Eq.mpr (congrArg family (ofCurveWithPhases_loop_pair curve))
    (Loop.prepareWithPhases_fromPreparation curve.rootDegree curve.sheetsAtLeastTwo)

end

end RootProducts

end Purelib.Curves.Superelliptic.Charts.Infinity
