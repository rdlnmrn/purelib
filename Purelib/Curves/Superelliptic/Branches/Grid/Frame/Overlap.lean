module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
public import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Track.Inverse
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.Grid.FromStates
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Nat.Order

/-!
# Original power-sheet programs in their retained branch charts

A sheet occurrence supplies its own power equation. The computed branch
budget selects a cofinal floor of that same program's geometric samples.
The retained power tail supplies the original branch inverse cache, whose
uniqueness identifies its x reading with the original exact base point.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed.ChartDomains

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- The original branch inverse recovers an exact base point from its retained sheet-power equation.

The point lies in the actual selected cell and hence in its original
inverse source. The same inverse sample family and derivative margin
compare the retained output to that constant candidate.
-/
private def point_equivalent (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    {input : GeometricApproximation} {inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage)}
    (samples : Progressive neighborhoods index input inside)
    (powerEquation : NamedEquivalent samples.power.toApproximation.toNamed
      (Name.Basic.Named.exact (curve.polynomial.eval point))) :
    NamedEquivalent samples.value.name (Name.Basic.Named.exact point) := by
  have sourceInside := (domains.val.bank.cell_refines_source index).contains pointInside
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ =>
          let retained := samples.2.1
          let candidate := GeometricApproximation.exact point
          have contained : ∀ stage, (realization.get index).state.box.Contains (candidate.sample stage) :=
            fun _ => sourceInside
          have candidateEquation :=
            (Geometric.polynomialEval_equivalent curve.polynomial (CoherentNamed.Coherence.exact point)
              candidate (Geometric.exact_equivalent point)).symm.trans
                (Horner.polynomialEval_exact curve.polynomial point)
          have inverseEquation :=
            (Geometric.polynomialEval_equivalent curve.polynomial retained.value retained.geometric
              (NamedEquivalent.refl _)).symm.trans (retained.equation.trans powerEquation)
          let comparison := GeometricApproximation.equivalent_of_named
            (Geometric.polynomialEval curve.polynomial candidate)
            (Geometric.polynomialEval curve.polynomial retained.geometric)
            (candidateEquation.trans inverseEquation.symm)
          have recovered := retained.equivalent_of_values candidate contained comparison
          change NamedEquivalent (CoherentNamed.ofApproximation samples.2.2.val.toApproximation).name _
          rw [samples.2.2.property]
          exact recovered.symm.trans (Geometric.exact_equivalent point).symm

set_option genInjectivity false in
/-- A retained curve program with its actual geometric parameter tail and original branch inverse overlap.

The original branch domain, exact base point, coherent value and geometric
source remain indices. Their stored values retain literal owner identities.
The paid floor selects a tail of that same source, and both channel
comparisons use its original branch inverse cache and coherent value.
-/
structure Overlap (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (_pointInside : (domains.val.bank.cell index).box.Contains point)
    (value : CoherentNamed) (source : GeometricApproximation) (start : Nat) : Type 1 where
  /-- The retained coherent curve value with its literal owner identity. -/
  retainedData : { retained : CoherentNamed // retained = value }
  /-- The retained geometric sample source with its literal owner identity. -/
  originalData : { original : GeometricApproximation // original = source }
  /-- The retained geometric parameter tail of the original curve program. -/
  input : GeometricApproximation
  /-- The retained cofinal sampling floor and chart containment certificate. -/
  paidData : { floor : Nat // start ≤ floor ∧
    (∀ stage, input.sample stage = originalData.val.sample (max floor stage)) ∧
    ∀ stage, (neighborhoods.box index).Contains (input.sample stage) }
  /-- The retained branch inverse cache with smaller cap-square containment. -/
  coordinateData : { _coordinate : Progressive neighborhoods index input paidData.property.2.2 //
    ∀ stage, (neighborhoods.capBox index).Contains (input.sample stage) }
  /-- The channel comparison between the branch inverse x reading and the exact base point. -/
  baseData : NamedEquivalent coordinateData.val.value.name (Name.Basic.Named.exact point)
  /-- The channel comparison between the branch y reading and the retained coherent value. -/
  parameterData : NamedEquivalent (CoherentNamed.ofApproximation input.toApproximation).name retainedData.val.name

namespace Overlap

variable {domains : ChartDomains original} {index : Fin curve.polynomial.natDegree}
  {point : Gaussian.Basic.Canonical} {pointInside : (domains.val.bank.cell index).box.Contains point}
  {value : CoherentNamed} {originalSource : GeometricApproximation} {start : Nat}

/-- Read the stored original curve value without reconstructing its root program. -/
@[expose] def originalValue (overlap : Overlap domains index point pointInside value originalSource start) :
    CoherentNamed := overlap.retainedData.val

/-- The cached value is literally the same original coherent program. -/
theorem originalValue_eq (overlap : Overlap domains index point pointInside value originalSource start) :
    overlap.originalValue = value := overlap.retainedData.property

/-- Read the actual geometric source retained by the overlap before taking its paid tail. -/
@[expose] def source (overlap : Overlap domains index point pointInside value originalSource start) :
    GeometricApproximation := overlap.originalData.val

/-- The stored geometric source is literally the supplied original sample program. -/
theorem source_eq (overlap : Overlap domains index point pointInside value originalSource start) :
    overlap.source = originalSource := overlap.originalData.property

/-- Read the retained cofinal floor paid by the original curve equation. -/
@[expose] def floor (overlap : Overlap domains index point pointInside value originalSource start) : Nat :=
  overlap.paidData.val

/-- The retained sampling floor respects the caller's original starting request. -/
theorem floor_ge (overlap : Overlap domains index point pointInside value originalSource start) :
    start ≤ overlap.floor :=
  overlap.paidData.property.1

/-- Every actual input sample is the same retained geometric source sample at the paid floor. -/
theorem input_sample (overlap : Overlap domains index point pointInside value originalSource start) (stage : Nat) :
    overlap.input.sample stage = overlap.source.sample (max overlap.floor stage) :=
  overlap.paidData.property.2.1 stage

/-- A canonical named source retains the original overlap's canonical geometric sampling law. -/
theorem input_sample_of_named
    (overlap : Overlap domains index point pointInside value (GeometricApproximation.ofNamed value.name) start)
    (stage : Nat) : overlap.input.sample stage =
      (GeometricApproximation.ofNamed overlap.originalValue.name).sample (max overlap.floor stage) := by
  rw [overlap.input_sample, overlap.source_eq, overlap.originalValue_eq]

/-- Every original cofinal parameter sample lies in its same retained branch chart. -/
theorem inside (overlap : Overlap domains index point pointInside value originalSource start) (stage : Nat) :
    (neighborhoods.box index).Contains (overlap.input.sample stage) := overlap.paidData.property.2.2 stage

/-- Read the complete original branch inverse cache over the stored actual parameter stream. -/
@[expose] def coordinate (overlap : Overlap domains index point pointInside value originalSource start) :
    Progressive neighborhoods index overlap.input overlap.inside := overlap.coordinateData.val

/-- Every paid tail sample belongs to the same original branch cap's actual smaller parameter square. -/
theorem cap_inside (overlap : Overlap domains index point pointInside value originalSource start) (stage : Nat) :
    (neighborhoods.capBox index).Contains (overlap.input.sample stage) := overlap.coordinateData.property stage

/-- The actual original branch inverse x reading agrees with the exact original base point. -/
@[expose] def base (overlap : Overlap domains index point pointInside value originalSource start) :
    NamedEquivalent overlap.coordinate.value.name (Name.Basic.Named.exact point) := overlap.baseData

/-- The actual branch y reading agrees with the same retained original curve value. -/
@[expose] def parameter (overlap : Overlap domains index point pointInside value originalSource start) :
    NamedEquivalent overlap.coordinate.image.2.name overlap.originalValue.name := overlap.parameterData

/-- Construct an original branch overlap whose paid samples also belong to a supplied square.

The tighter budget pays the same power equation and the retained domain's
original cap requirement. Its containment law certifies the extra square
for that exact cofinal tail. Both chart comparisons use the one inverse cache.
-/
def ofGeometricWithin (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    (value : CoherentNamed) (source : GeometricApproximation)
    (equivalent : NamedEquivalent (CoherentNamed.ofApproximation source.toApproximation).name value.name)
    (power : GeometricApproximation) (powerLaw : ∀ stage, power.sample stage = source.sample stage ^ sheets)
    (powerEquation : NamedEquivalent power.toApproximation.toNamed
      (Name.Basic.Named.exact (curve.polynomial.eval point)))
    (start : Nat) (square : Geometry.Rational.Box) (allowance : Fraction.Rational)
    (positive : 0 < allowance) (below : allowance ≤ domains.allowance index)
    (contained : ∀ parameter, Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
      allowance → square.Contains parameter) :
    { overlap : Overlap domains index point pointInside value source start //
      ∀ stage, square.Contains (overlap.input.sample stage) } := by
  let comparison := (GeometricApproximation.equivalent_of_named power
    (GeometricApproximation.exact (curve.polynomial.eval point))
    (powerEquation.trans (Geometric.exact_equivalent (curve.polynomial.eval point)))).compare
      start 0 allowance positive
  let input := source.tail comparison.leftIndex
  have residual : ∀ stage, Gaussian.Norm.Basic.normSq (input.sample stage ^ sheets - curve.polynomial.eval point) ≤
      allowance := by
    intro stage
    have close := comparison.close (Data.Nat.Order.le_max_left comparison.leftIndex stage)
      (Nat.le_refl comparison.rightIndex)
    change Gaussian.Norm.Basic.normSq
      (power.sample (max comparison.leftIndex stage) - curve.polynomial.eval point) < _ at close
    rw [powerLaw] at close
    exact close.le
  have capInside : ∀ stage, (neighborhoods.capBox index).Contains (input.sample stage) := fun stage =>
    domains.cap_contains_of_residual_le index pointInside ((residual stage).trans below)
  have inputInside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage) :=
    fun stage => (neighborhoods.capBox_refines index).contains (capInside stage)
  let powerTail := power.tail comparison.leftIndex
  have tailLaw : ∀ stage, powerTail.sample stage = input.sample stage ^ sheets := by
    intro stage
    exact powerLaw (max comparison.leftIndex stage)
  let coordinate := Progressive.ofPower neighborhoods index input inputInside powerTail tailLaw
  have targetEquation : NamedEquivalent coordinate.power.toApproximation.toNamed
      (Name.Basic.Named.exact (curve.polynomial.eval point)) := by
    change NamedEquivalent
      (Progressive.ofPower neighborhoods index input inputInside powerTail tailLaw).power.toApproximation.toNamed
      (Name.Basic.Named.exact (curve.polynomial.eval point))
    rw [Progressive.ofPower_power]
    exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (power.tail_equivalent comparison.leftIndex)).symm.trans powerEquation
  have baseComparison := point_equivalent domains index point pointInside coordinate targetEquation
  have parameterComparison := (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (source.tail_equivalent comparison.leftIndex)).symm.trans equivalent
  exact ⟨⟨⟨value, rfl⟩, ⟨source, rfl⟩, input,
    ⟨comparison.leftIndex, comparison.left_ge, (fun _ => rfl), inputInside⟩,
    ⟨coordinate, capInside⟩, baseComparison, parameterComparison⟩,
    fun stage => contained _ (residual stage)⟩

/-- Construct a branch overlap from an actual geometric curve program and its retained power equation.

One power comparison computes the cofinal floor. Both tails consume the
supplied source and power programs, and the branch inverse consumes that
same retained power tail. Source uniqueness constructs the base comparison. The original
coherent value and geometric program are stored without sampling a new name.
-/
def ofGeometric (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    (value : CoherentNamed) (source : GeometricApproximation)
    (equivalent : NamedEquivalent (CoherentNamed.ofApproximation source.toApproximation).name value.name)
    (power : GeometricApproximation) (powerLaw : ∀ stage, power.sample stage = source.sample stage ^ sheets)
    (powerEquation : NamedEquivalent power.toApproximation.toNamed
      (Name.Basic.Named.exact (curve.polynomial.eval point)))
    (start : Nat) : Overlap domains index point pointInside value source start :=
  (ofGeometricWithin domains index point pointInside value source equivalent power powerLaw powerEquation start
    (neighborhoods.capBox index) (domains.allowance index) (domains.allowance_positive index) (le_refl _)
    (fun _ residual => domains.cap_contains_of_residual_le index pointInside residual)).val

/-- Use a cached original sheet value to prepare an overlap inside a supplied paid square.

The chosen budget pays the actual power program of the cached value.
The original value identity transports the overlap and its tighter square
containment together.
-/
def ofValueWithin (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    (nonzero : curve.polynomial.eval point ≠ 0)
    (occurrence : Power.Occurrence (curve.polynomial.eval point) ⟨sheets, neighborhoods.sheetsPositive⟩)
    (value : CoherentNamed) (value_eq : value = occurrence.value nonzero) (start : Nat)
    (square : Geometry.Rational.Box) (allowance : Fraction.Rational)
    (positive : 0 < allowance) (below : allowance ≤ domains.allowance index)
    (contained : ∀ parameter, Gaussian.Norm.Basic.normSq (parameter ^ sheets - curve.polynomial.eval point) ≤
      allowance → square.Contains parameter) :
    { overlap : { base : Overlap domains index point pointInside (occurrence.value nonzero)
          (GeometricApproximation.ofNamed value.name) start // base.originalValue = value } //
      ∀ stage, square.Contains (overlap.val.input.sample stage) } := by
  let source := GeometricApproximation.ofNamed value.name
  have equation := (occurrence.equation nonzero).transport
    (congrArg (fun value => (Name.Coherent.Power.namedPower value sheets).name) value_eq).symm rfl
  let power := source.power sheets
  have powerEquation := (source.power_equivalent_namedPower_of_samples sheets power (source.power_sample sheets)).trans
    ((Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation source.toApproximation) value
      (GeometricApproximation.ofNamed_equivalent value.name) sheets).trans equation)
  let overlap := ofGeometricWithin domains index point pointInside value source
    (GeometricApproximation.ofNamed_equivalent value.name) power (source.power_sample sheets) powerEquation start
    square allowance positive below contained
  let retained := Eq.ndrec
    (motive := fun owner =>
      { original : Overlap domains index point pointInside owner source start //
        ∀ stage, square.Contains (original.input.sample stage) })
    overlap value_eq
  refine ⟨⟨retained.val, ?_⟩, retained.property⟩
  dsimp [retained]
  cases value_eq
  exact overlap.val.originalValue_eq

/-- Construct a branch overlap using the supplied cached original sheet value and its exact owner identity.

The actual cached value supplies one canonical geometric source. The shared
geometric constructor retains that source and both tails. Transport changes
only the owner index; the complete stored value remains the supplied cache.
-/
def ofValue (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    (nonzero : curve.polynomial.eval point ≠ 0)
    (occurrence : Power.Occurrence (curve.polynomial.eval point) ⟨sheets, neighborhoods.sheetsPositive⟩)
    (value : CoherentNamed) (value_eq : value = occurrence.value nonzero)
    (start : Nat) : { overlap : Overlap domains index point pointInside (occurrence.value nonzero)
        (GeometricApproximation.ofNamed value.name) start // overlap.originalValue = value } :=
  (ofValueWithin domains index point pointInside nonzero occurrence value value_eq start
    (neighborhoods.capBox index) (domains.allowance index) (domains.allowance_positive index) (le_refl _)
    (fun _ residual => domains.cap_contains_of_residual_le index pointInside residual)).val

/-- The cached-value constructor retains the supplied complete original sheet value. -/
theorem ofValue_originalValue (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    (nonzero : curve.polynomial.eval point ≠ 0)
    (occurrence : Power.Occurrence (curve.polynomial.eval point) ⟨sheets, neighborhoods.sheetsPositive⟩)
    (value : CoherentNamed) (value_eq : value = occurrence.value nonzero) (start : Nat) :
    (ofValue domains index point pointInside nonzero occurrence value value_eq start).val.originalValue = value :=
  (ofValue domains index point pointInside nonzero occurrence value value_eq start).property

/-- Construct an original branch overlap from the same retained occurrence and its complete root program.

The occurrence supplies its power equation. The cached-value constructor
computes the cofinal parameter floor, retains both geometric tails and
constructs both channel comparisons without another root selection.
-/
def ofOccurrence (domains : ChartDomains original) (index : Fin curve.polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointInside : (domains.val.bank.cell index).box.Contains point)
    (nonzero : curve.polynomial.eval point ≠ 0)
    (occurrence : Power.Occurrence (curve.polynomial.eval point) ⟨sheets, neighborhoods.sheetsPositive⟩)
    (start : Nat) : Overlap domains index point pointInside (occurrence.value nonzero)
      (GeometricApproximation.ofNamed (occurrence.value nonzero).name) start :=
  (ofValue domains index point pointInside nonzero occurrence (occurrence.value nonzero) rfl start).val

/-- Construct a branch overlap for one actual retained sheet of the same original grid-frame bank.

The original grid vertex and sheet index select their stored occurrence.
Its own power equation supplies the cofinal containment and both channel
comparisons; no root classification or overlap evidence is supplied.
-/
def ofGridSheet (domains : ChartDomains original)
    (frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩)
    (index : Fin curve.polynomial.natDegree) (point : Gaussian.Basic.Canonical)
    (member : Geometry.Grid.FromStates.ContainsVertex domains.val.bank.grid point)
    (pointInside : (domains.val.bank.cell index).box.Contains point) (sheet : Fin sheets) (start : Nat) :
    Overlap domains index point pointInside
      (((frames.rootFrame point member).owners sheet).value (frames.nonzero point member))
      (GeometricApproximation.ofNamed
        (((frames.rootFrame point member).owners sheet).value (frames.nonzero point member)).name) start :=
  ofOccurrence domains index point pointInside (frames.nonzero point member)
    ((frames.rootFrame point member).owners sheet) start

end Overlap

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed.ChartDomains
