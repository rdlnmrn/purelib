module

public import Purelib.Geometry.Space.Sphere.Stereographic.Atlas
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Bank
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
import Purelib.Data.List.Map
import Purelib.Integration.Program.Gaussian.Combination

/-!
# The original twelve-occurrence sphere connection seam

The original circle source and existing atlas frame programs remain the
retained parents. Bounded occurrence views preserve every actual quadrant,
restoring window, prepared differential and source cell. The new signed
connection word is assembled from those original programs, with genuine
physical local comparisons, before using the independent original scan.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Seam

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space.Sphere.Stereographic.Cells
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.List
open Occurrences (Occurrence)

/-- Cache the actual original loop program list from its same retained primitive path. -/
def programs := Integral.circleSource.2.programs

/-- The same original loop bank retains all twelve stored source occurrences. -/
theorem programs_length : programs.length = 12 :=
  Occurrences.loop_length Integral.seed Integral.circleSource Integral.circleSource_eq programs rfl

/-- Materialize the actual source-chart integrand models once from the same original twelve source occurrences. -/
def sources := programs.map (fun program => program.scale (⟨0, 1⟩ : Canonical))

/-- The source-chart bank preserves the original twelve ordered occurrences. -/
theorem sources_length : sources.length = 12 := by
  rewrite [sources, Map.length_map]
  exact programs_length

/-- The original real-circle bank is the actual opposite-chart pullback source bank. -/
theorem targets_length : Integral.realPeriodPrograms.length = 12 := by
  rewrite [Integral.realPeriodPrograms_eq, Map.length_map]
  exact programs_length

/-- Retain the same actual signed opposite-target models, independently of geometric parameter reversal. -/
def opposites := Integral.realPeriodPrograms.map (fun program => program.scale (-1))

/-- The actual signed target bank retains all twelve original target occurrences. -/
theorem opposites_length : opposites.length = 12 := by
  rewrite [opposites, Map.length_map]
  exact targets_length

/-- Read the same original source program using its own exact retained bank bound. -/
@[expose] def original (index : Occurrence) := Occurrences.programAt programs programs_length index

/-- Read the actual retained source-chart program at its same original position. -/
@[expose] def source (index : Occurrence) := Occurrences.programAt sources sources_length index

/-- Read the actual original opposite-chart target source from its existing retained circle bank. -/
@[expose] def target (index : Occurrence) :=
  Occurrences.programAt Integral.realPeriodPrograms targets_length index

/-- Read the existing actual original atlas frame-correction program without constructing a replacement. -/
@[expose] def correction (index : Occurrence) :=
  Occurrences.programAt framePrograms framePrograms_length index

/-- Read the supplied actual signed opposite-target occurrence at the original same source position. -/
@[expose] def opposite (index : Occurrence) := Occurrences.programAt opposites opposites_length index

/-- The source occurrence adopts the same original integrand-scaled cache. -/
theorem source_eq (index : Occurrence) : source index = (original index).scale (⟨0, 1⟩ : Canonical) :=
  Map.getElem_map _ programs index.val _ _

/-- The target occurrence keeps the original independently retained real-source construction. -/
theorem target_eq (index : Occurrence) : target index = (original index).scale (⟨0, -1⟩ : Canonical) := by
  have read := getElem_congr Integral.realPeriodPrograms_eq (Eq.refl index.val)
    (by rewrite [targets_length]; exact index.isLt)
  exact read.trans (Map.getElem_map _ _ index.val _ _)

/-- The actual correction occurrence adopts the same original atlas frame-program cache. -/
theorem correction_eq (index : Occurrence) : correction index = (original index).scale (⟨0, 2⟩ : Canonical) := by
  have read := getElem_congr framePrograms_eq (Eq.refl index.val)
    (by rewrite [framePrograms_length]; exact index.isLt)
  exact read.trans (Map.getElem_map _ _ index.val _ _)

/-- The actual signed target occurrence retains its original minus-one integrand scaling. -/
theorem opposite_eq (index : Occurrence) : opposite index = (target index).scale (-1) :=
  Map.getElem_map _ Integral.realPeriodPrograms index.val _ _

/-- The same original preparations supply the genuine circle differential at each actual quadrant. -/
@[expose] def differential (index : Occurrence) :
    RationalCurve.Differential (Circle.circle (Sector.base (Occurrences.quadrant index))) :=
  circleDifferentials (Occurrences.quadrant index)

/-- This exact derivative view retains the same original prepared coefficient banks and curve-index cast. -/
theorem differential_eq (index : Occurrence) : differential index =
    (Integral.preparations.get (Occurrences.quadrant index)).differential.cast
      (Integral.boundaries.arc_curve (Occurrences.quadrant index)) :=
  circleDifferentials_eq (Occurrences.quadrant index)

/-- The actual supplied original occurrence retains its same original singleton stage cell. -/
theorem singleton (index : Occurrence) (stage : Nat) :
    ∃ cell, ((original index).model stage).cells = [cell] :=
  Occurrences.singleton Integral.seed Integral.circleSource Integral.circleSource_eq programs rfl programs_length
    index stage

/-- The original loop admission gives each same actual source occurrence its own quadrant and restoring interval. -/
theorem admitted (index : Occurrence) : Circle.Logarithm.RestoredAdmission (differential index) (original index)
    (Occurrences.window index).1 (Occurrences.window index).2 :=
  Occurrences.admission Integral.seed Integral.circleSource Integral.circleSource_eq programs rfl circleDifferentials
    programs_length index

/-- Read the physical original source point at the same actual quadrant and restoring-window parameter. -/
@[expose] def originalPoint (index : Occurrence) (parameter : Rational) : Point Rational :=
  Source.point (Sector.base (Occurrences.quadrant index)) (Occurrences.window index).1
    (parameter * (Occurrences.window index).2)

/-- The actual restored source point retains its original stored sphere-sector boundary curve. -/
theorem point_original (index : Occurrence) (parameter : Rational) : originalPoint index parameter =
    Integral.boundaries.point (Occurrences.quadrant index) 1
      (((Occurrences.window index).1 + parameter * (Occurrences.window index).2) /
        (1 - (Occurrences.window index).1 * (parameter * (Occurrences.window index).2))) :=
  (Integral.boundaries.arc_point (Occurrences.quadrant index) _).symm

/-- Each original source base is the same actual unit axis of its original quadrant. -/
theorem base_unit (index : Occurrence) : Canonical.normSq (Sector.base (Occurrences.quadrant index)) = 1 :=
  Quadrant.axis_radius (Occurrences.quadrant index)

/-- The same original restored point has its actual unit-circle denominator and domain. -/
theorem point_unit (index : Occurrence) (parameter : Rational) :
    radiusSquared.eval (Point.environment (originalPoint index parameter)) = 1 :=
  Source.point_unit (base_unit index) _ _

/-- The original restored point lies in the same actual positive stereographic overlap. -/
theorem overlap (index : Occurrence) (parameter : Rational) : Transition.Overlap (originalPoint index parameter) := by
  change 0 < radiusSquared.eval (Point.environment (originalPoint index parameter))
  rewrite [point_unit]
  decide

/-- Retain the original overlap image, Jacobian, inverse and partial caches at each actual source occurrence. -/
def mapData (index : Occurrence) (parameter : Rational) :=
  Transition.differential (originalPoint index parameter) (overlap index parameter)

/-- Retain the original source metric differential with the same actual atlas expression bank. -/
def sourceData (index : Occurrence) (parameter : Rational) :=
  Field.Differential.ofPoint metricPartials (originalPoint index parameter) (metric_admitted _)

/-- The same retained source differential adopts the original atlas metric partial bank. -/
theorem sourceData_retained (index : Occurrence) (parameter : Rational) :
    (sourceData index parameter).expressions = metricPartials := by
  exact Eq.trans (show (sourceData index parameter).expressions = metricPartials from rfl) (Eq.refl _)

/-- The original source cache constructs its actual retained Levi–Civita connection. -/
def sourceConnection (index : Occurrence) (parameter : Rational) :=
  Connection.ofDifferential (sourceData index parameter)

/-- Retain the differentiated original source connection on its same actual expression and inverse caches. -/
def sourceDerivative (index : Occurrence) (parameter : Rational) :=
  Connection.Differential.ofConnection connectionExpressions (sourceData index parameter)
    (sourceData_retained index parameter) (sourceConnection index parameter)

/-- Retain the opposite-chart metric differential at the actual original cached map image. -/
def targetData (index : Occurrence) (parameter : Rational) :=
  Field.Differential.ofPoint metricPartials (mapData index parameter).image (metric_admitted _)

/-- The same original target differential retains that original atlas metric partial bank. -/
theorem targetData_retained (index : Occurrence) (parameter : Rational) :
    (targetData index parameter).expressions = metricPartials := by
  exact Eq.trans (show (targetData index parameter).expressions = metricPartials from rfl) (Eq.refl _)

/-- The opposite-chart connection consumes its same retained original target metric cache. -/
def targetConnection (index : Occurrence) (parameter : Rational) :=
  Connection.ofDifferential (targetData index parameter)

/-- Retain the actual differentiated target connection at the same original cached image. -/
def targetDerivative (index : Occurrence) (parameter : Rational) :=
  Connection.Differential.ofConnection connectionExpressions (targetData index parameter)
    (targetData_retained index parameter) (targetConnection index parameter)

/-- Retain the original target frame with its same supplied metric and determinant factor. -/
def frames (index : Occurrence) (parameter : Rational) := densityFactor.frame (targetData index parameter)

/-- Materialize the same ordered twenty-four signed source occurrences once from their original cached banks. -/
def sourceWord := RefinementProgram.Bank.word Occurrences.indices source opposite

/-- The retained original signed word keeps both source occurrences at all twelve original positions. -/
theorem sourceWord_length : sourceWord.length = 24 := by
  rewrite [sourceWord, RefinementProgram.Bank.word_length]
  rfl

/-- Original two-chart coefficient admissions sew the actual twenty-four-source word to the same retained frame bank.

Every local comparison comes from genuine original connection/frame source
admission on its own original quadrant and restoring interval. The original
finite source-pair assembly preserves the word's ordering and multiplicity.
No independent period, winding or Euler equality constructs this result.
-/
def output_eq_frame : Equivalence.NamedEquivalent (RefinementProgram.outputSum sourceWord).name frameOutput.name := by
  rewrite [frameOutput_eq]
  exact Bank.output_sewn (fun index => Sector.base (Occurrences.quadrant index))
    (fun index => (Occurrences.window index).1) (fun index => (Occurrences.window index).2) differential
    (fun index parameter => Transition.admitted (originalPoint index parameter) (overlap index parameter)) mapData
    scaled (fun index parameter => metric_admitted (mapData index parameter).image) targetData targetData_retained
    targetConnection targetDerivative frames scaled
    (fun index parameter => metric_admitted (originalPoint index parameter))
    sourceData sourceData_retained sourceConnection sourceDerivative frameChange Occurrences.indices base_unit
    original source target correction opposite source_eq target_eq correction_eq opposite_eq singleton admitted
    sourceWord framePrograms rfl (Occurrences.programs_readback framePrograms framePrograms_length).symm

/-- The genuinely sewn original connection word has the original independently scanned frame's signed source multiplier.

The physical source relation is established before the original frame scan
is used. This adopts the existing actual frame-program/period comparison;
the scanner's raw normalization, cuts and endpoints remain unchanged.
-/
def scanned_period : Equivalence.NamedEquivalent (RefinementProgram.outputSum sourceWord).name
    (intMultiple frameWinding circleOutput).name := output_eq_frame.trans scanned_frame_period

end Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Seam
