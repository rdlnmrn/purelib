module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Integration.Program.Gaussian.Basic
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Occurrences
public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Area
public import Purelib.Examples.Geometry.Sphere.FrameSources
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport
import Purelib.RationalFunctions.Curve.Scale
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.ChartArea.NativeSewing.ChartSources
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Boundary
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.RationalFunctions.Curve.Turning.Constant
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Signed observation of the parallel directions around the original spherical triangle

The two stationary radial directions and the original unit-circle direction retain
their independent scans, chronological endpoints and the original canonical period.
-/

namespace Purelib.Examples.Geometry.Sphere.ParallelHolonomy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
open Purelib.Examples.Geometry.Sphere.Reference.Seams
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial.Realized

/-- The original two-cell native signed curvature output for the first stereographic quadrant. -/
@[expose] public def nativeArea : CoherentNamed := (nativeTwoSums.get 0).area

/-- The canonical period state prepared at the fixed unit interval request. -/
private def periodState : Canonical.canonical.periodProgram.State :=
  (Canonical.canonical.periodProgram.prepare ⟨0, 1, by decide⟩).toState

/-- The canonical period inputs prepared once from the shared diamond period cache. -/
@[noinline] private def periodCache :
    Canonical.canonical.PeriodInputs Canonical.canonicalHeads Canonical.canonicalFolds :=
  Canonical.canonical.preparePeriodInputs Canonical.canonicalHeads Canonical.canonicalFolds
    (Purelib.Data.Vector.Basic.vectorOfFn_apply _) Canonical.canonicalOutput_original rfl periodState none

/-- The increasing radial, original equator and decreasing radial directions in traversal order. -/
@[expose] public def curve (side : Fin 3) : RationalCurve :=
  if side = 0 then Line.segment 1 1
  else if side = 1 then Circle.circle 1
  else Line.segment Constants.imaginaryUnit Constants.imaginaryUnit

/-- The arc of the original sphere's quadrant zero is the advancing unit direction curve. -/
private theorem equator_original : Sphere.boundaries.curve 0 1 = curve 1 :=
  (Sphere.boundaries.arc_curve 0).trans rfl

/-- The original arc preparation and the two stationary unit-domain direction preparations. -/
public def root (side : Fin 3) : Prepared (curve side) 0 1 :=
  if middle : side = 1 then by
    subst side
    exact (Sphere.preparations.get 0).cast equator_original
  else .ofCurve (curve side) 0 1

/-- The retained middle direction uses the cleared edge of the original sphere preparation. -/
public theorem arc_root_edge : (root 1).edge = (Sphere.preparations.get 0).edge := by
  unfold root
  dsimp only
  exact (Sphere.preparations.get 0).cast_edge equator_original

/-- The two radial direction edges remain genuinely constant at their nonzero original values. -/
private def constantScan (point : Canonical) (nonzero : point ≠ 0)
    (prepared : Prepared (Line.segment point point) 0 1) : Comparison prepared.edge 1 :=
  Comparison.ofConstant prepared.edge (by decide) point
    (fun time => (Line.segment_edge_real point point prepared time).trans (by ring1))
    (fun time => (Line.segment_edge_imaginary point point prepared time).trans (by ring1))
    prepared.edge_start prepared.edge_stop nonzero

/-- Each direction curve owns its independently constructed finite scan. -/
public def scan (side : Fin 3) : Comparison (root side).edge 1 :=
  if first : side = 0 then by
    subst side
    exact constantScan 1 (by decide) (root 0)
  else if middle : side = 1 then by
    subst side
    exact Circle.comparison 1 (by decide) (root 1) (by decide : (0 : Rational) < 1)
  else
    have last : side = 2 :=
      ((by decide : ∀ item : Fin 3, item ≠ 0 → item ≠ 1 → item = 2) side first middle)
    by
      subst side
      exact constantScan Constants.imaginaryUnit (by decide) (root 2)

/-- Each original direction quotient has its true nonvanishing denominator. -/
theorem defined (side : Fin 3) (time : Rational) : (curve side).denominatorAt time ≠ 0 := by
  rcases ((by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side) with rfl | rfl | rfl
  · change (Line.segment 1 1).denominatorAt time ≠ 0
    rw [Line.segment_denominator]
    decide
  · exact Circle.circle_denominator_ne 1 time
  · change (Line.segment Constants.imaginaryUnit Constants.imaginaryUnit).denominatorAt time ≠ 0
    rw [Line.segment_denominator]
    decide

/-- An original stationary affine direction reads its constant endpoint throughout. -/
private theorem constant_point (point : Canonical) (time : Rational) :
    (Line.segment point point).point time = point := by
  rw [Line.segment_point]
  apply Purelib.Data.Gaussian.Basic.ext <;> ring1

/-- The original directional quotient values agree at each chronological junction. -/
theorem point_meets (first last : Fin 3) (next : first.val + 1 = last.val) :
    (curve first).point 1 = (curve last).point 0 := by
  rcases ((by decide : ∀ left right : Fin 3, left.val + 1 = right.val →
      (left = 0 ∧ right = 1) ∨ (left = 1 ∧ right = 2)) first last next) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (Line.segment 1 1).point 1 = (Circle.circle 1).point 0
    exact (constant_point 1 1).trans (Circle.circle_point_zero 1).symm
  · change (Circle.circle 1).point 1 = (Line.segment Constants.imaginaryUnit Constants.imaginaryUnit).point 0
    rw [Circle.circle_point_one, constant_point]
    exact Purelib.Data.Gaussian.Basic.one_mul _

/-- The two saved samples at each chronological junction retain the same actual normalized direction. -/
public theorem scans_meet (first last : Fin 3) (next : first.val + 1 = last.val) :
    (scan first).traversal.terminal.direction = (scan last).traversal.initial.direction := by
  let finish := (scan first).interval.upper
  let start := (scan last).interval.lower
  have atFinish : finish = 1 := (scan first).stop_eq.trans (root first).edge_stop
  have atStart : start = 0 := (scan last).start_eq.trans (root last).edge_start
  exact (root first).sample_direction_eq_of_point_eq (root last) 1 finish start
    (scan first).traversal.terminal (scan last).traversal.initial (defined first finish) (defined last start)
    (by rw [atFinish, atStart]; exact point_meets first last next)

/-- The signed curvature word reuses the original arc programme and true zero programmes. -/
@[expose] public def program (side : Fin 3) : RefinementProgram :=
  if side = 1 then Signed.SideSources.arcProgram else Phases.Source.program

/-- The actual angular coefficient of a stationary direction vanishes on the whole original segment. -/
public theorem constant_angular (parameter : Rational) (point : Canonical)
    (prepared : Prepared (Line.segment point point) 0 1)
    (time : Rational) : prepared.turningCoefficient parameter time = 0 := by
  have fixed : prepared.differential.tangent time = 0 :=
    (Line.segment_tangent point point prepared.differential time).trans (sub_self point)
  rw [prepared.turningCoefficient_unit]
  have stopped : prepared.tangent parameter time = 0 :=
    Pair.ext (congrArg Purelib.Data.Gaussian.Basic.re fixed) (congrArg Purelib.Data.Gaussian.Basic.im fixed)
  rw [stopped]
  apply Purelib.Data.Gaussian.Basic.ext
  · unfold Differential.eta
    change (((prepared.position parameter time).re * 0 - (prepared.position parameter time).im * 0) /
      (prepared.position parameter time).norm = 0)
    have zero : (prepared.position parameter time).re * 0 - (prepared.position parameter time).im * 0 = 0 :=
      (congrArg₂ Sub.sub (mul_zero _) (mul_zero _)).trans (by decide)
    exact (congrArg (fun value : Rational => value / (prepared.position parameter time).norm) zero).trans
      (Purelib.Data.Rat.Fraction.Field.zero_div_direct _)
  · rfl

/-- The original signed side programmes admit the actual negative turning coefficients. -/
public theorem admitted (side : Fin 3) :
    (program side).Admits (fun time => (-1 : Canonical) * (root side).turningCoefficient 1 time) := by
  rcases ((by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side) with rfl | rfl | rfl
  · exact Phases.Source.zero_admitted.congr fun time _ _ => by
      have stationary : (root 0).turningCoefficient 1 time = 0 := constant_angular 1 1 (root 0) time
      exact (Basic.mul_zero (-1)).symm.trans
        (congrArg (fun value : Canonical => -1 * value) stationary.symm)
  · apply (Circle.Source.admitted.scale (-1)).congr
    intro time _ _
    have same : Circle.kernel.eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time) =
        (root 1).turningCoefficient 1 time := by
      rw [Circle.kernel_eval, (root 1).turningCoefficient_unit]
      exact (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
        (Circle.unit_turning_pullback (root 1).differential time)).symm
    exact congrArg (fun value : Canonical => -1 * value) same
  · exact Phases.Source.zero_admitted.congr fun time _ _ => by
      have stationary : (root 2).turningCoefficient 1 time = 0 :=
        constant_angular 1 Constants.imaginaryUnit (root 2) time
      exact (Basic.mul_zero (-1)).symm.trans
        (congrArg (fun value : Canonical => -1 * value) stationary.symm)

/-- The original radial zero observations and signed equator observations. -/
public def observe (side : Fin 3) : (program side).Observation :=
  if middle : side = 1 then by
    subst side
    have same : ((nativeTwoImagePrograms 0).get 1).get 1 = program 1 := by
      change (PhysicalSources.capRows.get 0).get 1 = _
      rw [PhysicalSources.cap_rows_original]
      rfl
    exact same ▸ nativeTwoImageObservations 0 1 1
  else by
    unfold program
    rw [ite_eq_right middle]
    exact PhysicalSources.Intrinsic.zeroObserved

/-- The actual negative angular observations folded in their original chronological order. -/
public def whole : Sum.ObservedFold (fun side => (observe side).output)
    (fun side => (observe side).geometric) (List.ofFn fun side : Fin 3 => side) :=
  Sum.observedFold (fun side => (observe side).output) (fun side => (observe side).geometric)
    (fun side => (observe side).comparison) (List.ofFn fun side : Fin 3 => side)

/-- The retained chronological signed word in the original fixed covered period. -/
public abbrev Reading :=
  Chords.WordInputs.NegativeReading (roots := root) (scans := scan)
    (canonical := Canonical.canonical) (heads := Canonical.canonicalHeads) (period := Canonical.canonicalFolds)
    (negativeWhole := whole) (first := 0) (last := 2)

/-- Observe both actual outer directions in the original covered parent's retained physical period. -/
@[noinline] public def signed : Reading :=
  Chords.WordInputs.NegativeReading.prepare (roots := root) (scans := scan)
    (positive := (by decide : (0 : Rational) < 1)) (defined := fun side time _ => defined side time)
    (proper := fun _ => by decide) (canonical := Canonical.canonical) (heads := Canonical.canonicalHeads)
    (headsOriginal := Purelib.Data.Vector.Basic.vectorOfFn_apply _) (period := Canonical.canonicalFolds)
    (periodOriginal := Canonical.canonicalOutput_original) (periodGeometric := rfl)
    program admitted observe whole 0 2 rfl rfl scans_meet periodState (some periodCache) none none

/-- The actual scan of a constant radial direction has zero included-cut crossings. -/
private theorem constant_crossings (point : Canonical) (prepared : Prepared (Line.segment point point) 0 1)
    (comparison : Comparison prepared.edge 1) : comparison.traversal.crossings = 0 := by
  have denominator (time : Rational) : (Line.segment point point).denominatorAt time ≠ 0 := by
    rw [Line.segment_denominator]
    decide
  apply prepared.constant_crossings comparison (fun time _ => denominator time) ⟨point.re, point.im⟩
  intro time _
  have original := constant_point point time
  exact Pair.ext (congrArg Basic.re original) (congrArg Basic.im original)

/-- The stored chronological scans compute zero complete cut crossings, including the initial positive axis. -/
public theorem scan_crossings (side : Fin 3) : (scan side).traversal.crossings = 0 := by
  rcases ((by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side) with rfl | rfl | rfl
  · exact constant_crossings 1 (root 0) (scan 0)
  · have original := Circle.parameter_crossings (root 1) (by decide : (0 : Rational) < 1) 1
      (fun time _ _ => defined 1 time)
      (fun time _ _ => congrArg (fun value : Rational => (Circle.circle 1).point value) (by ring1))
      (scan 1)
    exact original.trans (by decide)
  · exact constant_crossings Constants.imaginaryUnit (root 2) (scan 2)

/-- The whole negative observation retains the original arc with its two actual zero radial sources. -/
public def whole_arc : NamedEquivalent whole.value.name Signed.SideSources.arcHead.name := by
  let zero := CoherentNamed.Coherence.exact 0
  let before := (observe 0).output
  let arc := (observe 1).output
  let after := (observe 2).output
  have firstZero : NamedEquivalent before.name zero.name := zeroBoundaryMeaning
  have lastZero : NamedEquivalent after.name zero.name := zeroBoundaryMeaning
  have heads : whole.value = CoherentNamed.add before (CoherentNamed.add arc (CoherentNamed.add after zero)) :=
    whole.value_eq.trans (by rfl)
  have right := (Congruence.coherentAdd_respects after zero zero zero lastZero (NamedEquivalent.refl _)).trans
    (Add.coherentAdd_zero_right zero)
  have middle := (Congruence.coherentAdd_respects arc arc (CoherentNamed.add after zero) zero
    (NamedEquivalent.refl _) right).trans (Add.coherentAdd_zero_right arc)
  have meaning := (Congruence.coherentAdd_respects before zero
    (CoherentNamed.add arc (CoherentNamed.add after zero)) arc firstZero middle).trans
      (Add.coherentAdd_zero_left arc)
  have arcOriginal : arc = Signed.SideSources.arcHead := (observe 1).output_original
  rw [heads, ← arcOriginal]
  exact meaning

/-- The signed complete-turn coefficient of the actual ordered direction scans. -/
public def count : Int := -((List.ofFn fun side : Fin 3 => (scan side).traversal.crossings).foldr Int.add 0)

/-- The signed coefficient retains the independently derived zero complete crossings. -/
public theorem count_zero : count = 0 := by
  change -((scan 0).traversal.crossings + ((scan 1).traversal.crossings + ((scan 2).traversal.crossings + 0))) = 0
  rw [scan_crossings 0, scan_crossings 1, scan_crossings 2]
  rfl

/-- Read the two original scanned anchors with the supplied signed coefficient of their original period. -/
public def endpointWithCount (reading : Reading) (signedCount : Int) : CoherentNamed :=
  CoherentNamed.add
    (subtractName (CoherentNamed.neg (reading.preparation.input.segments 2).endpoints.terminal.fold.1)
      (CoherentNamed.neg (reading.preparation.input.segments 0).endpoints.initial.fold.1))
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (signedCount : Canonical)) Canonical.canonicalFolds.1)

/-- The signed endpoint expression uses the two actual scanned anchors and the original prepared period. -/
public def endpoint (reading : Reading) : CoherentNamed := endpointWithCount reading count

/-- The signed primary-chart comparison uses the complete count of its original scans. -/
public theorem endpoint_original (reading : Reading) : endpoint reading = endpointWithCount reading count := by
  unfold endpoint
  rfl

/-- Compare the original covered area and the signed endpoint expression at their selected indices.

The comparison uses the original native area's actual seam cancellation and
the independently scanned three-direction word. Both retained endpoint
anchors and the signed count use the same original prepared period.
-/
@[noinline] public def compare (epsilon : Rational) (positive : 0 < epsilon) (endpointStart : Nat) :
    (retained : Reading) × Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
      (Name.Sampling.approximation (endpoint retained).name) 0 endpointStart (4 * epsilon) := by
  let retained := signed
  have areaArc : NamedEquivalent nativeArea.name Signed.SideSources.arcHead.name :=
    (nativeArea_original 0).trans (areaWhole_arc 0)
  let areaWhole := areaArc.trans whole_arc.symm
  let first := areaWhole.compare 0 0 epsilon positive
  let last := retained.meaning.compare first.rightIndex endpointStart epsilon positive
  let combined := first.trans last
  exact ⟨retained, ⟨combined.leftIndex, combined.rightIndex, combined.left_ge, combined.right_ge,
    fun left right => (combined.close left right).trans_eq (by ring1)⟩⟩

/-- Compare the original covered area and signed endpoint expression directly within the requested target
(without the 4x tolerance inflation of `compare`). -/
@[noinline] public def compareExact (target : Rational) (positive : 0 < target) (endpointStart : Nat) :
    (retained : Reading) × Equivalence.Comparison (Name.Sampling.approximation nativeArea.name)
      (Name.Sampling.approximation (endpoint retained).name) 0 endpointStart target := by
  let compared := compare (target / 4) (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive) endpointStart
  have hFour : 4 * (target / 4) = target := by
    have hComm : 4 * (target / 4) = (target / 4) * 4 := by ring1
    rw [hComm]
    exact Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)
  exact ⟨compared.1, ⟨compared.2.leftIndex, compared.2.rightIndex, compared.2.left_ge, compared.2.right_ge,
    fun left right => (compared.2.close left right).trans_eq hFour⟩⟩

/-- Every scanned direction is the actual parallel field's ray at the same original side parameter. -/
theorem field_direction (fields : Sector.Transport.Fields Sphere.boundaries 0 1) (side : Fin 3) (time : Rational) :
    ∃ factor : Rational, 0 < factor ∧
      (fields.curves.get side).point time = Scale.scale factor ((curve side).point time) := by
  rcases ((by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side) with rfl | rfl | rfl
  · have original := fields.zero_outward time
    dsimp only at original
    refine ⟨_, original.1, original.2.trans ?_⟩
    rw [show (curve 0).point time = 1 from constant_point 1 time]
  · refine ⟨2, by decide, ?_⟩
    rw [fields.zero_arc, equator_original, RationalCurve.scale_point]
    have real : (2 : Canonical).re = 2 := by decide
    have imaginary : (2 : Canonical).im = 0 := by decide
    apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im, Scale.scale_re, Scale.scale_im, real, imaginary] <;>
      ring1
  · have original := fields.zero_returning time
    dsimp only at original
    refine ⟨_, original.1, original.2.trans ?_⟩
    rw [show (curve 2).point time = Constants.imaginaryUnit from constant_point Constants.imaginaryUnit time]
    have axis : Sector.base 1 = Constants.imaginaryUnit := by decide
    rw [axis]

/-- The exact original field and its independent signed direction comparison, retained together.

Every direction is read from the actual parallel field on the same original
spherical boundary occurrence. The area and signed endpoints keep their own
sampling owners and their original period.
-/
@[noinline] public def compareWithField (epsilon : Rational) (positive : 0 < epsilon) (endpointStart : Nat) :=
  let fields := Sector.Transport.prepare Sphere.boundaries 0 1
  let retained : {actual : Sector.Transport.Fields Sphere.boundaries 0 1 // ∀ side time,
      ∃ factor : Rational, 0 < factor ∧
        (actual.curves.get side).point time = Scale.scale factor ((curve side).point time)} :=
    ⟨fields, field_direction fields⟩
  (retained, compare epsilon positive endpointStart)

end Purelib.Examples.Geometry.Sphere.ParallelHolonomy
