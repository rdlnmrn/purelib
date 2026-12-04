module

import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric.Insertion
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Triangles.Metric.Sector
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Integration.CertifiedProgram
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic

/-!
# Original sector observations with retained signed-turn data

The view stores the actual signed turn beside its existing complete source
observation. Its exact sector equation is cache provenance, not a supplied
source comparison. The same original sector, source programs, period and
paid denominator remain indices; no bank or observer is reconstructed.
-/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)

variable {form : Gram Rational} {positive : form.Positive} {sector : Sector form}
  {canonical : Diamond.Source form.determinant} {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- A same-sector view retains the actual complete signed turn and its original completed source observation.

This is an exact tuple of existing owners. The original sector lift is only
a defining cache equation, so clients can read the stored turn without
recomputing its rays or reconstructing the source observation.
-/
abbrev Observation (positive : form.Positive) (sector : Sector form) (canonical : Diamond.Source form.determinant)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first) :=
  (turn : Lifted form.determinant) ×
  { _actual : canonical.TurnObservation turn comparison outputs period denominator // turn = sector.lifted positive }

namespace Observation

/-- Read the original signed turn from the retained tuple, including its unchanged direction and winding. -/
@[expose] def turn (actual : Observation positive sector canonical comparison outputs period denominator) := actual.1

/-- Read the same complete source observation indexed by that retained original turn. -/
@[expose] def source (actual : Observation positive sector canonical comparison outputs period denominator) :=
  actual.2.val

/-- Equal retained sector views have the same complete indexed source observation. -/
private theorem source_congr (first last : Observation positive sector canonical comparison outputs period denominator)
    (same : first = last) : HEq first.source last.source := by
  cases same
  exact HEq.rfl

/-- A materialized sector bank reads the same complete supplied source observation at each original index. -/
theorem ofFn_source {count : Nat} (sectors : Fin count → Sector form)
    (entries : ∀ position, Observation positive (sectors position) canonical comparison outputs period denominator)
    (position : Fin count) :
    HEq ((DependentVector.ofFn entries).get position).source (entries position).source :=
  source_congr _ _ (DependentVector.ofFn_get entries position)

/-- The stored turn retains its defining provenance to the same original sector and positive Gram form. -/
theorem turn_eq (actual : Observation positive sector canonical comparison outputs period denominator) :
    actual.turn = sector.lifted positive := actual.2.property

/-- Adopt a supplied cached signed turn and complete observation at their same original sector.

The exact equation certifies geometric cache provenance. Only the two
original values are stored, with no ray normalization, source preparation,
program, fold, quotient or observer factory.
-/
@[expose] def ofTurn (turn : Lifted form.determinant)
    (actual : canonical.TurnObservation turn comparison outputs period denominator)
    (original : turn = sector.lifted positive) :
    Observation positive sector canonical comparison outputs period denominator := ⟨turn, ⟨actual, original⟩⟩

/-- The original tuple adopter retains both complete input owners and the same signed source reading. -/
private theorem ofTurn_original_proof (turn : Lifted form.determinant)
    (actual : canonical.TurnObservation turn comparison outputs period denominator)
    (original : turn = sector.lifted positive) :
    (ofTurn turn actual original).turn = turn ∧ HEq (ofTurn turn actual original).source actual ∧
      (ofTurn turn actual original).source.reading = actual.reading := ⟨rfl, HEq.rfl, rfl⟩

/-- Read both retained owners and the unchanged reading after adopting the original sector provenance. -/
theorem ofTurn_original (turn : Lifted form.determinant)
    (actual : canonical.TurnObservation turn comparison outputs period denominator)
    (original : turn = sector.lifted positive) :
    (ofTurn turn actual original).turn = turn ∧ HEq (ofTurn turn actual original).source actual ∧
      (ofTurn turn actual original).source.reading = actual.reading :=
  ofTurn_original_proof turn actual original

/-- Adopt a completed target observation at the original source sector through its actual same-Gram isometry.

Both cached turn and complete source observation are reused literally.
The retained matrix and positive ray factors derive sector provenance;
no new turn normalization or source observation is constructed.
-/
def pullback {targetSector : Sector form} {targetPositive : form.Positive}
    (chart : Isometry sector targetSector)
    (actual : Observation targetPositive targetSector canonical comparison outputs period denominator) :
    Observation positive sector canonical comparison outputs period denominator :=
  ⟨actual.turn, ⟨actual.source, actual.turn_eq.trans ((chart.lifted positive targetPositive).trans
    (Lifted.transport_same_parameter chart.change.parameterMap chart.change.positive positive.2
      (sector.lifted positive)))⟩⟩

/-- The geometric pullback retains the actual target's complete signed turn and source observation. -/
private theorem pullback_original_proof {targetSector : Sector form} {targetPositive : form.Positive}
    (chart : Isometry sector targetSector)
    (actual : Observation targetPositive targetSector canonical comparison outputs period denominator) :
    (actual.pullback (positive := positive) chart).turn = actual.turn ∧
      HEq (actual.pullback (positive := positive) chart).source actual.source ∧
      (actual.pullback (positive := positive) chart).source.reading = actual.source.reading := ⟨rfl, HEq.rfl, rfl⟩

/-- Read both original cached owners and the same source reading after actual geometric pullback. -/
theorem pullback_original {targetSector : Sector form} {targetPositive : form.Positive}
    (chart : Isometry sector targetSector)
    (actual : Observation targetPositive targetSector canonical comparison outputs period denominator) :
    (actual.pullback (positive := positive) chart).turn = actual.turn ∧
      HEq (actual.pullback (positive := positive) chart).source actual.source ∧
      (actual.pullback (positive := positive) chart).source.reading = actual.source.reading :=
  pullback_original_proof (positive := positive) chart actual

/-- Adopt the same completed source observation at the actual image sector of a same-Gram ray isometry.

The actual cached signed turn and every source observation field are
retained. The original oriented matrix and positive ray factors derive
its new sector provenance, without observing the image sector again.
-/
def pushforward {targetSector : Sector form} {targetPositive : form.Positive}
    (chart : Isometry sector targetSector)
    (actual : Observation positive sector canonical comparison outputs period denominator) :
    Observation targetPositive targetSector canonical comparison outputs period denominator :=
  ⟨actual.turn, ⟨actual.source, actual.turn_eq.trans
    ((Lifted.transport_same_parameter chart.change.parameterMap chart.change.positive targetPositive.2
      (sector.lifted positive)).symm.trans (chart.lifted positive targetPositive).symm)⟩⟩

/-- The actual sector image adopter retains both complete cached owners and the same reading. -/
private theorem pushforward_original_proof {targetSector : Sector form} {targetPositive : form.Positive}
    (chart : Isometry sector targetSector)
    (actual : Observation positive sector canonical comparison outputs period denominator) :
    (actual.pushforward (targetPositive := targetPositive) chart).turn = actual.turn ∧
      HEq (actual.pushforward (targetPositive := targetPositive) chart).source actual.source ∧
      (actual.pushforward (targetPositive := targetPositive) chart).source.reading = actual.source.reading :=
  ⟨rfl, HEq.rfl, rfl⟩

/-- Read the original signed turn, complete source observation and unchanged reading after geometric image adoption. -/
theorem pushforward_original {targetSector : Sector form} {targetPositive : form.Positive}
    (chart : Isometry sector targetSector)
    (actual : Observation positive sector canonical comparison outputs period denominator) :
    (actual.pushforward (targetPositive := targetPositive) chart).turn = actual.turn ∧
      HEq (actual.pushforward (targetPositive := targetPositive) chart).source actual.source ∧
      (actual.pushforward (targetPositive := targetPositive) chart).source.reading = actual.source.reading :=
  pushforward_original_proof (targetPositive := targetPositive) chart actual

/-- An actual same-Gram sector isometry gives equivalent completed readings in both retained source banks.

The matrix, positive ray factors and original cached corner vectors derive
the same signed turn. The two observations keep their own source programs,
period units, head and whole outputs and paid quotients. No source relation
or desired turn equality is supplied.
-/
def isometry_reading {otherForm : Gram Rational} {otherSector : Sector otherForm}
    {otherPositive : otherForm.Positive} {otherSource : Diamond.Source otherForm.determinant}
    {otherWord : List RefinementProgram}
    {otherComparison : RefinementProgram.OutputSumComparison otherWord otherSource.word}
    {otherOutputs : VectorData CoherentNamed 4} {otherPeriod : CoherentNamed × GeometricApproximation}
    {otherDenominator : Division.Prepared otherComparison.first}
    (chart : Isometry sector otherSector) (same : form = otherForm)
    (first : Observation positive sector canonical comparison outputs period denominator)
    (last : Observation otherPositive otherSector otherSource
      otherComparison otherOutputs otherPeriod otherDenominator) :
    NamedEquivalent first.source.reading.name last.source.reading.name := by
  cases same
  have geometric := (chart.lifted positive otherPositive).trans
    (Lifted.transport_same_parameter chart.change.parameterMap chart.change.positive positive.2
      (sector.lifted positive))
  have turns : last.turn = first.turn := last.turn_eq.trans (geometric.trans first.turn_eq.symm)
  let target := last.source.cast turns
  have relation := Diamond.Source.TurnObservation.source_equivalent first.source target
  exact Eq.ndrec (motive := fun reading : CoherentNamed =>
    NamedEquivalent first.source.reading.name reading.name) relation (last.source.cast_reading turns)

/-- One actual internal ray cut is additive on the three completed original sector source readings.

The retained original and child corners derive the complete lifted split.
Actual quarter scans and genuine source admissions then derive source
composition and its signed carry. Only the supplied completed observations
and their common original source and period bank are consumed.
-/
def cut_reading {base first last middle : Point Rational}
    (corner : Corner form base first last) (initial : Corner form base first middle)
    (terminal : Corner form base middle last)
    (before : Observation positive (Sector.ofCorner initial) canonical comparison outputs period denominator)
    (after : Observation positive (Sector.ofCorner terminal) canonical comparison outputs period denominator)
    (whole : Observation positive (Sector.ofCorner corner) canonical comparison outputs period denominator)
    (diagonalForm : Gram Rational) (diagonal : diagonalForm.matrix = ⟨1, 0, 0, form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram) :
    NamedEquivalent (CoherentNamed.add before.source.reading after.source.reading).name whole.source.reading.name := by
  have split : whole.turn = Lifted.compose before.turn after.turn :=
    whole.turn_eq.trans ((Corner.lifted_split positive corner initial terminal).symm.trans
      (congrArg₂ Lifted.compose before.turn_eq.symm after.turn_eq.symm))
  let product := whole.source.cast split
  have relation := (Diamond.Source.TurnObservation.composeFromQuarters before.source after.source product
    diagonalForm diagonal quarters periodProgram period_original).2
  exact Eq.ndrec (motive := fun reading : CoherentNamed =>
    NamedEquivalent (CoherentNamed.add before.source.reading after.source.reading).name reading.name)
    relation (whole.source.cast_reading split)

end Observation

end Purelib.Geometry.Triangles.Metric.Sector
