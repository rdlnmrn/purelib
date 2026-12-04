module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Comparison
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation

import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Coframe

/-!
# Transport word angular readings

Construct original angular and coordinate readings from their retained banks.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bank.AngularSources

open Purelib.Geometry.Plane.Metric.Connection.Transport
open Word
open Word.Bank
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Data.List
open Purelib.Riemann.Periods
open Entry.AngularSource
open Entry.AngularSource.Traversal

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {differential : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Word.Bank scalar path differential coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter) normalizerFamily}

variable (positive : 0 < parameter) (reading : Word.Path bank)
  (sources : AngularSources bank
    ⟨Step.Angular.Quadratic.expression parameter, Step.Angular.Quadratic.ofExpression parameter positive⟩)
  (units : DependentVector (fun index : Word.Path.Index bank => Traversal.Preparation (sources.get index)))
  (based : DependentVector (fun index : Word.Path.Index bank => Based.Scan (reading := reading) (index := index)
    (source := sources.get index) (unit := units.get index) positive))

variable
  (localExpressions : DependentVector (fun index : Word.Path.Index bank =>
    RationalMap.Expressions (Based.localMap (based.get index).preparation)))
  (basedExpressions : DependentVector (fun index : Word.Path.Index bank =>
    RationalMap.Expressions (Based.rationalMap (based.get index).preparation)))
  (circle : (Circle.quadratic parameter).Differential)
  (sourceObservations : DependentVector (fun index : Word.Path.Index bank => (sources.get index).program.Observation))
  (sourceWhole : Sum.ObservedFold (fun index => (sourceObservations.get index).output)
    (fun index => (sourceObservations.get index).geometric) (List.ofFn fun index : Word.Path.Index bank => index))
  (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
  (headsOriginal : ∀ quarter, heads quarter = (canonical.programs quarter).output)
  (period : CoherentNamed × GeometricApproximation)
  (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
  (state : canonical.periodProgram.State)
  (periodCached : Option (canonical.PeriodInputs heads period))
  (preparationCached : Option (Chords.WordInputs.Preparation
    (fun index => Based.prepared (based.get index).preparation)
    (fun index => Based.comparison (based.get index)) canonical period))
  (first last : Word.Path.Index bank) (firstOriginal : first.val = 0)
  (lastOriginal : last.val + 1 = bank.entries.length)

set_option genInjectivity false in
/-- The existing cache containers retain the genuinely built canonical family and its derived signed reading. -/
structure Reading where
  /-- The retained original period comparison and denominator preparation. -/
  periodInputs : canonical.PeriodInputs heads period
  /-- The same canonical geometry, programmes and observations constructed from the retained scans. -/
  preparation : Chords.WordInputs.Preparation (fun index => Based.prepared (based.get index).preparation)
    (fun index => Based.comparison (based.get index)) canonical period
  /-- The paid per-occurrence endpoint readings retained by the complete angular reading. -/
  rows : preparation.input.Readings
  /-- The signed endpoint meaning of the same supplied whole source fold. -/
  meaning : Endpoint.Reading sourceWhole.1 (CoherentNamed.neg (preparation.input.initials first).fold.1)
    (CoherentNamed.neg (preparation.input.terminals last).fold.1) period.1
    (-((List.ofFn fun index => (Based.comparison (based.get index)).traversal.crossings).foldr
      Int.add 0))

/-- Construct the signed angular reading from the original retained based scans and complete source observations.

The original period and canonical preparations adopt their supplied caches
first. True based-curve jets and prefix incidence derive the signed reading
of the same supplied whole source fold.
-/
@[noinline] def Reading.ofScans :
    Reading (positive := positive) (reading := reading) (sources := sources)
      (units := units) (based := based) (sourceObservations := sourceObservations) (sourceWhole := sourceWhole)
      (canonical := canonical) (heads := heads) (period := period) (first := first) (last := last) := by
  let periodInput := canonical.preparePeriodInputs heads period headsOriginal periodOriginal periodGeometric
    state periodCached
  let completed := Chords.WordInputs.prepare
    (roots := fun index => Based.prepared (based.get index).preparation)
    (scans := fun index => Based.comparison (based.get index))
    (positive := positive) (defined := fun index time _ => Based.defined (based.get index).preparation positive time)
    (proper := fun _ => by decide) (canonical := canonical) (heads := heads) (headsOriginal := headsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric) preparationCached
  let input := completed.input
  let rows := input.readings
  refine ⟨periodInput, completed, rows, ?_⟩
  let negative (index : Word.Path.Index bank) := by
    have sourceAdmitted := Based.admitted (based.get index).preparation positive (localExpressions.get index)
      (basedExpressions.get index) circle (sources.get index).expression_eq (sources.get index).program_eq
    have result : (sources.get index).program.Admits (fun time =>
        (-1 : Canonical) * (Based.prepared (based.get index).preparation).turningCoefficient parameter time) :=
      sourceAdmitted.congr (fun time _ _ => by ring1)
    exact result
  have meetings (left right : Word.Path.Index bank) (adjacent : left.val + 1 = right.val) :
      (Based.comparison (based.get left)).traversal.terminal.direction =
        (Based.comparison (based.get right)).traversal.initial.direction :=
    Based.directions_meet reading left right (sources.get left) (sources.get right)
      (units.get left) (units.get right) positive (based.get left) (based.get right) adjacent
  exact input.negative_reading_from rows (fun index => (sources.get index).program)
    negative (fun index => sourceObservations.get index) sourceWhole first last firstOriginal lastOriginal meetings

/-- Adopt a complete angular reading before constructing any missing period or canonical cache. -/
@[noinline] def Reading.prepare
    (cached : Option (Reading (positive := positive) (reading := reading) (sources := sources)
      (units := units) (based := based) (sourceObservations := sourceObservations) (sourceWhole := sourceWhole)
      (canonical := canonical) (heads := heads) (period := period) (first := first) (last := last))) :
    Reading (positive := positive) (reading := reading) (sources := sources)
      (units := units) (based := based) (sourceObservations := sourceObservations) (sourceWhole := sourceWhole)
      (canonical := canonical) (heads := heads) (period := period) (first := first) (last := last) :=
  match cached with
  | some retained => retained
  | none => Reading.ofScans positive reading sources units based localExpressions basedExpressions
      circle sourceObservations sourceWhole
      canonical heads headsOriginal period periodOriginal periodGeometric state periodCached preparationCached
      first last firstOriginal lastOriginal

/-- A supplied complete angular reading is retained as the same whole value. -/
theorem Reading.prepare_saved (retained : Reading (positive := positive) (reading := reading) (sources := sources)
      (units := units) (based := based) (sourceObservations := sourceObservations) (sourceWhole := sourceWhole)
      (canonical := canonical) (heads := heads) (period := period) (first := first) (last := last)) :
    Reading.prepare positive reading sources units based localExpressions basedExpressions
      circle sourceObservations sourceWhole
      canonical heads headsOriginal period periodOriginal periodGeometric state periodCached preparationCached
      first last firstOriginal lastOriginal (some retained) = retained := by rfl

/-- The missing branch calls the original-scan construction once with the same input owners. -/
theorem Reading.prepare_new :
    Reading.prepare positive reading sources units based localExpressions basedExpressions
      circle sourceObservations sourceWhole
      canonical heads headsOriginal period periodOriginal periodGeometric state periodCached preparationCached
      first last firstOriginal lastOriginal none =
    Reading.ofScans positive reading sources units based localExpressions basedExpressions
      circle sourceObservations sourceWhole
      canonical heads headsOriginal period periodOriginal periodGeometric state periodCached preparationCached
      first last firstOriginal lastOriginal := by rfl

section CoordinateAdmissions

open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Word.Path
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- A positive original interval contains its actual signed affine unit coordinate. -/
private theorem affine_bounds {start finish unit : Rational} (proper : start < finish)
    (lower : 0 ≤ unit) (upper : unit ≤ 1) :
    start ≤ start + (finish - start) * unit ∧ start + (finish - start) * unit ≤ finish := by
  have positive := Arithmetic.sub_pos_direct proper
  have first := Arithmetic.mul_nonneg_direct positive.le lower
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct upper positive.le
  exact ⟨(show start = start + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl start) first),
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl start) last).trans_eq (by ring1)⟩

include circle in
/-- The retained angular programmes admit negative turning along the same actual coframe coordinates.

The original scalar domains and positive endpoint readings certify the
saved prefix and nonzero input. Actual coordinate jets and signed interval
widths identify the programme coefficient, preserving all original maps,
preparations and field caches.
-/
theorem admitted_coordinates {metric : Field} {density : RationalFunction 2}
    (normalizers : Normalizers reading) {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational)
    (initialNonzero : initial ≠ ⟨0, 0⟩)
    (fields : Fields reading metric density normalizers rotations initial)
    (coordinates : ∀ index : Index bank, RationalMap.Horizontal (fields.get index).coordinate.val 0)
    (images : ∀ index : Index bank, Prepared (coordinates index).curve
      (reading.entry index).interval.start (reading.entry index).interval.finish)
    (coordinateFirst : Index bank → RationalMap.FirstDerivatives)
    (coordinateEquations : ∀ index,
      RationalMap.FirstDerivatives.Equations (fields.get index).coordinate.val (coordinateFirst index))
    (endpointDefined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (endpointPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerDefined : ∀ index time, (reading.entry index).interval.start ≤ time →
      time ≤ (reading.entry index).interval.finish → (normalizers.get index).val.Defined
        (Point.environment (⟨time, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index time, (reading.entry index).interval.start ≤ time →
      time ≤ (reading.entry index).interval.finish → 0 < (normalizers.get index).val.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)))
    (proper : ∀ index : Index bank, (reading.entry index).interval.start < (reading.entry index).interval.finish)
    (index : Index bank) :
    (sources.get index).program.Admits
      (fun time => (-1 : Canonical) * (images index).turningCoefficient parameter time) := by
  let retained := sources.get index
  have inputNonzero : (⟨initial.x, initial.y⟩ : Pair Rational parameter) ≠ 0 := by
    intro zero
    apply initialNonzero
    exact Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero)
  have prefixPositive := normalizers.prefix_norm_positive reading positive
    endpointDefined endpointPositive index.val index.isLt.le
  have initialPositive := (Arithmetic.mul_pos_direct prefixPositive
    (Pair.norm_pos positive _ inputNonzero)).trans_eq
      (reading.coframeInitial_norm index initial).symm
  have coframeNonzero : (⟨(reading.coframeInitial index initial).x,
      (reading.coframeInitial index initial).y⟩ : Pair Rational parameter) ≠ 0 := by
    intro zero
    have normZero := congrArg Pair.norm zero
    exact initialPositive.ne' (normZero.trans (by change (0 : Rational) * 0 + parameter * 0 * 0 = 0; ring1))
  have rotationOriginal : (reading.entry index).values.rotation =
      Step.Gram.rotation parameter retained.frozen (reading.entry index).interval.start :=
    (reading.entry index).values.rotation_eq.trans
      (congrArg (fun value => Step.Gram.rotation parameter value (reading.entry index).interval.start)
        ((reading.entry index).values.quadratic_frozenCoefficient_eq.symm.trans retained.frozen_eq.symm))
  have admitted := Step.Angular.Quadratic.admits_coordinates retained.program parameter positive
    retained.frozen (reading.entry index).interval.start retained.width retained.expression
    retained.expression_eq retained.program_eq circle (normalizers.get index).val rotationOriginal
    (preparations.get index) (rotations.get index).val (rotations.get index).property
    (reading.coframeInitial index initial) (fields.get index).coordinate.val (fields.get index).coordinate.property
    (coordinates index) (images index).differential (coordinateFirst index) (coordinateEquations index)
    (fun unit lower upper => by
      rewrite [retained.width_eq]
      exact normalizerDefined index _ (affine_bounds (proper index) lower upper).1
        (affine_bounds (proper index) lower upper).2)
    (fun unit lower upper => by
      rewrite [retained.width_eq]
      exact (normalizerPositive index _ (affine_bounds (proper index) lower upper).1
        (affine_bounds (proper index) lower upper).2).ne') coframeNonzero
  have widthOriginal : retained.width =
      (reading.entry index).interval.finish - (reading.entry index).interval.start := retained.width_eq
  apply admitted.congr
  intro unit _ _
  rewrite [widthOriginal]
  dsimp only [Prepared.turningCoefficient, Prepared.position, Prepared.tangent]
  apply Canonical.ext <;>
    dsimp only [Basic.mul_re, Basic.mul_im] <;>
    simp only [Basic.neg_re, Basic.neg_im, Basic.one_re, Basic.one_im] <;>
    ring1

end CoordinateAdmissions

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bank.AngularSources

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bank.AngularSources

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Plane.Metric
open Connection.Transport
open Word.Path

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Word.Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter) normalizerFamily}
  {metric : Field} {density : RationalFunction 2}
  (factor : Field.DeterminantFactor.Factorization metric parameter density)
  (reading : Word.Path bank) (normalizers : Normalizers reading)
  {preparations : Preparations reading} (rotations : Rotations reading preparations)
  (initial : Point Rational) (initialNonzero : initial ≠ ⟨0, 0⟩)
  (fields : Fields reading metric density normalizers rotations initial)
  (coordinates : ∀ index : Index bank, RationalMap.Horizontal (fields.get index).coordinate.val 0)
  (images : ∀ index : Index bank, Prepared (coordinates index).curve
    (reading.entry index).interval.start (reading.entry index).interval.finish)
  (coordinateFirst : Index bank → RationalMap.FirstDerivatives)
  (coordinateEquations : ∀ index,
    RationalMap.FirstDerivatives.Equations (fields.get index).coordinate.val (coordinateFirst index))
  (circle : (Circle.quadratic parameter).Differential)
  (endpointDefined : ∀ index : Index bank, (normalizers.get index).val.Defined
    (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
  (endpointPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
    (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
  (normalizerDefined : ∀ index time, (reading.entry index).interval.start ≤ time →
    time ≤ (reading.entry index).interval.finish → (normalizers.get index).val.Defined
      (Point.environment (⟨time, 0⟩ : Point Rational)))
  (normalizerPositive : ∀ index time, (reading.entry index).interval.start ≤ time →
    time ≤ (reading.entry index).interval.finish → 0 < (normalizers.get index).val.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)))
  (proper : ∀ index : Index bank, (reading.entry index).interval.start < (reading.entry index).interval.finish)

variable
  {start finish : Rational}
  (chain : Partition.Interval.Chain start finish (bank.entries.map Word.Entry.interval))
  (baseStartDefined : ∀ index : Index bank, base.Defined ⟨(reading.entry index).interval.start, 0⟩)
  (startAdmitted : ∀ index : Index bank, metric.Admitted (base.eval ⟨(reading.entry index).interval.start, 0⟩))
  (startData : (index : Index bank) →
    Field.Differential metric (base.eval ⟨(reading.entry index).interval.start, 0⟩) (startAdmitted index))
  (startMaps : ∀ index, Pair.ParameterMap Rational (startData index).form.determinant parameter)
  (startFrames : ∀ index, Gram.Frame (startData index).form (startMaps index) (⟨1, 0⟩ : Point Rational))
  (startDensityOriginal : ∀ index, (startMaps index).factor =
    density.eval (Point.environment (base.eval ⟨(reading.entry index).interval.start, 0⟩)))
  (startDensityDefined : ∀ index, density.Defined
    (Point.environment (base.eval ⟨(reading.entry index).interval.start, 0⟩)))
  (targets : Index bank → RationalFunction 2)
  (targetOriginal : ∀ index, targets index =
    Step.Coframe.normalizerTarget metric base (startData index).form.matrix.a)
  (counts : Index bank → Nat)
  (normalizerOriginal : ∀ index, (normalizers.get index).val =
    RationalFunction.SquareRoot.refine (targets index) (counts index)
      (RationalFunction.SquareRoot.step (targets index) (RationalFunction.constant 1)))

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.List

variable
  (sources : Word.Bank.AngularSources bank
    ⟨Step.Angular.Quadratic.expression parameter,
      Step.Angular.Quadratic.ofExpression parameter factor.parameter_positive⟩)
  (scans : ∀ index : Index bank, Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
    (images index).edge parameter)
  (observations : ∀ index : Index bank, (sources.get index).program.Observation)
  (whole : Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) (List.ofFn fun index : Index bank => index))
  (canonical : Source parameter) (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
  (quarterHeadsOriginal : ∀ quarter, quarterHeads quarter = (canonical.programs quarter).output)
  (period : CoherentNamed × GeometricApproximation)
  (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
  (periodState : canonical.periodProgram.State)
  (periodCached : Option (canonical.PeriodInputs quarterHeads period))
  (targetCached : Option (Chords.WordInputs.Preparation images scans canonical period))
  (first last : Index bank) (firstOriginal : first.val = 0)
  (lastOriginal : last.val + 1 = bank.entries.length)

/-- The complete signed reading retains the actual field-coordinate roots and original source whole. -/
abbrev CoordinateReading :=
  Chords.WordInputs.NegativeReading (roots := images) (scans := scans) (canonical := canonical)
    (heads := quarterHeads) (period := period) (negativeWhole := whole) (first := first) (last := last)

/-- True retained field jets and Newton endpoint laws construct the signed coordinate-source reading.

The same original source programmes, complete observations and whole fold
are adopted. The coordinate roots retain their independent scans and both
actual signed outer endpoints; a closed physical base does not impose
closure of the transported vector directions.
-/
@[noinline] def CoordinateReading.ofFields :
    CoordinateReading (factor := factor) (images := images) (scans := scans) (whole := whole) (canonical := canonical)
      (quarterHeads := quarterHeads) (period := period) (first := first) (last := last) := by
  let admissions := admitted_coordinates (positive := factor.parameter_positive) (reading := reading)
    (sources := sources) (circle := circle) normalizers rotations initial initialNonzero fields coordinates images
    coordinateFirst coordinateEquations endpointDefined endpointPositive normalizerDefined normalizerPositive proper
  let domains := fun (index : Index bank) (time : Rational)
      (inside : (scans index).interval.Contains time) => by
    have start : (scans index).interval.lower = (reading.entry index).interval.start :=
      (scans index).start_eq.trans (images index).edge_start
    have finish : (scans index).interval.upper = (reading.entry index).interval.finish :=
      (scans index).stop_eq.trans (images index).edge_stop
    exact Fields.coordinate_domain factor reading normalizers rotations initial fields coordinates index time
      (normalizerDefined index time (start.symm.trans_le inside.1) (inside.2.trans_eq finish))
  let pointMeetings := Fields.coordinate_meetings factor reading normalizers rotations initial fields coordinates
    endpointDefined chain baseStartDefined startAdmitted startData startMaps startFrames
    startDensityOriginal startDensityDefined targets targetOriginal counts normalizerOriginal
  let scanMeetings := Fields.scan_meetings factor reading normalizers rotations initial fields coordinates
    images scans normalizerDefined proper pointMeetings
  exact Chords.WordInputs.NegativeReading.ofScans (roots := images) (scans := scans)
    (positive := factor.parameter_positive) (defined := domains) (proper := proper)
    (canonical := canonical) (heads := quarterHeads) (headsOriginal := quarterHeadsOriginal)
    (period := period) (periodOriginal := periodOriginal) (periodGeometric := periodGeometric)
    (fun index => (sources.get index).program) admissions observations whole first last firstOriginal lastOriginal
    scanMeetings periodState periodCached targetCached

/-- Adopt a complete coordinate-source reading before inspecting any missing geometry or canonical cache. -/
@[noinline] def CoordinateReading.prepare
    (cached : Option (CoordinateReading (factor := factor) (images := images) (scans := scans)
      (whole := whole) (canonical := canonical)
      (quarterHeads := quarterHeads) (period := period) (first := first) (last := last))) :
    CoordinateReading (factor := factor) (images := images) (scans := scans) (whole := whole) (canonical := canonical)
      (quarterHeads := quarterHeads) (period := period) (first := first) (last := last) :=
  match cached with
  | some retained => retained
  | none => CoordinateReading.ofFields (factor := factor) (reading := reading) (normalizers := normalizers)
      (rotations := rotations) (initial := initial) (initialNonzero := initialNonzero) (fields := fields)
      (coordinates := coordinates) (images := images) (coordinateFirst := coordinateFirst)
      (coordinateEquations := coordinateEquations) (circle := circle) (endpointDefined := endpointDefined)
      (endpointPositive := endpointPositive) (normalizerDefined := normalizerDefined)
      (normalizerPositive := normalizerPositive) (proper := proper) (chain := chain)
      (baseStartDefined := baseStartDefined) (startAdmitted := startAdmitted) (startData := startData)
      (startMaps := startMaps) (startFrames := startFrames) (startDensityOriginal := startDensityOriginal)
      (startDensityDefined := startDensityDefined) (targets := targets) (targetOriginal := targetOriginal)
      (counts := counts) (normalizerOriginal := normalizerOriginal) (sources := sources) (scans := scans)
      (observations := observations) (whole := whole) (canonical := canonical) (quarterHeads := quarterHeads)
      (quarterHeadsOriginal := quarterHeadsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) (periodState := periodState) (periodCached := periodCached)
      (targetCached := targetCached) (first := first) (last := last) (firstOriginal := firstOriginal)
      (lastOriginal := lastOriginal)

/-- The whole supplied coordinate reading is returned unchanged. -/
theorem CoordinateReading.prepare_saved (retained :
    CoordinateReading (factor := factor) (images := images) (scans := scans) (whole := whole) (canonical := canonical)
      (quarterHeads := quarterHeads) (period := period) (first := first) (last := last)) :
    CoordinateReading.prepare (factor := factor) (reading := reading) (normalizers := normalizers)
      (rotations := rotations) (initial := initial) (initialNonzero := initialNonzero) (fields := fields)
      (coordinates := coordinates) (images := images) (coordinateFirst := coordinateFirst)
      (coordinateEquations := coordinateEquations) (circle := circle) (endpointDefined := endpointDefined)
      (endpointPositive := endpointPositive) (normalizerDefined := normalizerDefined)
      (normalizerPositive := normalizerPositive) (proper := proper) (chain := chain)
      (baseStartDefined := baseStartDefined) (startAdmitted := startAdmitted) (startData := startData)
      (startMaps := startMaps) (startFrames := startFrames) (startDensityOriginal := startDensityOriginal)
      (startDensityDefined := startDensityDefined) (targets := targets) (targetOriginal := targetOriginal)
      (counts := counts) (normalizerOriginal := normalizerOriginal) (sources := sources) (scans := scans)
      (observations := observations) (whole := whole) (canonical := canonical) (quarterHeads := quarterHeads)
      (quarterHeadsOriginal := quarterHeadsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) (periodState := periodState) (periodCached := periodCached)
      (targetCached := targetCached) (first := first) (last := last) (firstOriginal := firstOriginal)
      (lastOriginal := lastOriginal) (some retained) = retained := by rfl

/-- The missing branch constructs the one actual retained-field reading. -/
theorem CoordinateReading.prepare_new :
    CoordinateReading.prepare (factor := factor) (reading := reading) (normalizers := normalizers)
      (rotations := rotations) (initial := initial) (initialNonzero := initialNonzero) (fields := fields)
      (coordinates := coordinates) (images := images) (coordinateFirst := coordinateFirst)
      (coordinateEquations := coordinateEquations) (circle := circle) (endpointDefined := endpointDefined)
      (endpointPositive := endpointPositive) (normalizerDefined := normalizerDefined)
      (normalizerPositive := normalizerPositive) (proper := proper) (chain := chain)
      (baseStartDefined := baseStartDefined) (startAdmitted := startAdmitted) (startData := startData)
      (startMaps := startMaps) (startFrames := startFrames) (startDensityOriginal := startDensityOriginal)
      (startDensityDefined := startDensityDefined) (targets := targets) (targetOriginal := targetOriginal)
      (counts := counts) (normalizerOriginal := normalizerOriginal) (sources := sources) (scans := scans)
      (observations := observations) (whole := whole) (canonical := canonical) (quarterHeads := quarterHeads)
      (quarterHeadsOriginal := quarterHeadsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) (periodState := periodState) (periodCached := periodCached)
      (targetCached := targetCached) (first := first) (last := last) (firstOriginal := firstOriginal)
      (lastOriginal := lastOriginal) none =
    CoordinateReading.ofFields (factor := factor) (reading := reading) (normalizers := normalizers)
      (rotations := rotations) (initial := initial) (initialNonzero := initialNonzero) (fields := fields)
      (coordinates := coordinates) (images := images) (coordinateFirst := coordinateFirst)
      (coordinateEquations := coordinateEquations) (circle := circle) (endpointDefined := endpointDefined)
      (endpointPositive := endpointPositive) (normalizerDefined := normalizerDefined)
      (normalizerPositive := normalizerPositive) (proper := proper) (chain := chain)
      (baseStartDefined := baseStartDefined) (startAdmitted := startAdmitted) (startData := startData)
      (startMaps := startMaps) (startFrames := startFrames) (startDensityOriginal := startDensityOriginal)
      (startDensityDefined := startDensityDefined) (targets := targets) (targetOriginal := targetOriginal)
      (counts := counts) (normalizerOriginal := normalizerOriginal) (sources := sources) (scans := scans)
      (observations := observations) (whole := whole) (canonical := canonical) (quarterHeads := quarterHeads)
      (quarterHeadsOriginal := quarterHeadsOriginal) (period := period) (periodOriginal := periodOriginal)
      (periodGeometric := periodGeometric) (periodState := periodState) (periodCached := periodCached)
      (targetCached := targetCached) (first := first) (last := last) (firstOriginal := firstOriginal)
      (lastOriginal := lastOriginal) := by rfl

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bank.AngularSources

end
